# Map of `Trial/`

Written by `tools/map/map.py` from `tools/map/topics.toml`, the headers of the modules and the compiled files; not to be edited by hand.

The 949 modules stand under 47 topics. The mark in front of a module:

* **R**, 133 modules: it holds a definition that the statement of a main theorem uses (in brackets how many). These 672 definitions are the ones to review: if they say what they should, the main theorems say what they should.
* **P**, 158 modules: no such definition, but the proof of a main theorem uses it. Lean checks proofs; they need no review.
* The other 658 modules are needed by no main theorem. Instead of a mark they have their kind:
  * **version**, 149: another version side by side with others (another list of axioms, another order, rule or domain), with results of its own
  * **link**, 83: compares two metrics, two layers, or a notion of this project with one from the literature
  * **verdicts**, 121: which axioms a given metric or rule meets, without a characterisation
  * **needed**, 120: shows that an axiom cannot be left out or that a claim fails, or gives a counterexample
  * **example**, 57: worked numbers, or a test that a definition can be computed
  * **tools**, 125: lemmas and constructions that other files use
  * **covered**, 3: all that it proves of any interest is a special case of the theorem named

## Topics

| topic | question | modules | R | P |
|---|---|---|---|---|
| **The metric of the published note** | | | | |
| [One model out of a hierarchy, and its count](#one-model-out-of-a-hierarchy-and-its-count) | How is the metric computed from a hierarchy of models that refine each other? | 21 | 7 | 5 |
| [Axioms on the count of one person](#axioms-on-the-count-of-one-person) | Which axioms force the sum of `v^(1−ζ) q^ζ` over the waypoints? | 35 | 2 | 13 |
| [Axioms on the power of all and on long-term power](#axioms-on-the-power-of-all-and-on-long-term-power) | Which axioms force the aggregate over people with their numbers, and the discounted sum over time? | 27 | 6 | 8 |
| [One list of axioms for the whole metric](#one-list-of-axioms-for-the-whole-metric) | Do the axioms leave exactly the metric of the note, with exactly one choice of its six numbers? | 13 | 2 | 4 |
| [Plays that may never end](#plays-that-may-never-end) | What is the metric where situations can recur? | 10 | 5 | 3 |
| [Births, deaths, and which human lives which life](#births-deaths-and-which-human-lives-which-life) | Who is counted if people are born or die, and does it matter which human lives which life? | 11 |  |  |
| **Power without goals** | | | | |
| [One choice with finitely many outcomes](#one-choice-with-finitely-many-outcomes) | Which axioms that name no goal leave exactly the individual power of the note? | 18 | 3 | 12 |
| [Klyubin's empowerment and its regularised version](#klyubins-empowerment-and-its-regularised-version) | Which axioms hold exactly for a channel capacity, and how does it compare with individual power? | 28 | 6 | 16 |
| [The family between the two metrics](#the-family-between-the-two-metrics) | What lies between the regularised version and individual power, and which list of axioms holds for all of it? | 23 | 2 | 15 |
| [Several rounds, and how well a goal can be read from behaviour](#several-rounds-and-how-well-a-goal-can-be-read-from-behaviour) | How do the metrics of a whole play compare with the predictability of a goal? | 6 | 3 | 1 |
| [Random times, plans that may fail, any number of plans](#random-times-plans-that-may-fail-any-number-of-plans) | Do the characterisations hold where outcomes come at random times or not at all? | 29 | 4 | 7 |
| [Any set of outcomes](#any-set-of-outcomes) | What remains if the outcomes form any measurable space? | 14 |  |  |
| [Several persons, hierarchies, the complete metric](#several-persons-hierarchies-the-complete-metric) | Do axioms that name no goal leave exactly the complete metric of the note, on every hierarchy? | 12 | 4 | 2 |
| **A pool of candidate axioms** | | | | |
| [One choice: outcomes, volumes, channels, options](#one-choice-outcomes-volumes-channels-options) | Which axioms from the literature on choice and information hold for the metric of the note, and for which numbers? | 30 | 6 | 1 |
| [Several decisions in a row](#several-decisions-in-a-row) | The same for games of several rounds. | 16 | 1 |  |
| [Several people, time and chance](#several-people-time-and-chance) | Which axioms on equity, on time and on risk hold for which order of aggregation? | 30 |  |  |
| **Rules of the robot** | | | | |
| [Families of rules, from axioms](#families-of-rules-from-axioms) | Which axioms leave a soft rule with penalties for a decline of long-term power or of steerability? | 22 | 3 | 8 |
| [What long-term power is compared with](#what-long-term-power-is-compared-with) | A decline from which level: the present one, the one at the start, the greatest that some action leaves? | 53 | 2 | 5 |
| [The proposed rule, in rounds](#the-proposed-rule-in-rounds) | Help one principal softly, keep long-term power and steerability, avoid responsibility for certain harms: does exactly one behaviour do so, and what does it guarantee? | 34 | 7 | 5 |
| [Several harms, several principals, several overseers](#several-harms-several-principals-several-overseers) | What does the rule become with several harms, principals or overseers, and what does each way to combine them allow? | 14 |  |  |
| [The rules on hierarchies of models](#the-rules-on-hierarchies-of-models) | The note's rule and the proposed rule on a hierarchy of models: does exactly one policy fit its own consequences, and what does it guarantee? | 17 | 10 |  |
| [The note's rule where situations recur](#the-notes-rule-where-situations-recur) | Does some behaviour fit its own consequences where a play may never end, and is it the only one? | 12 | 1 | 2 |
| [Aspirations instead of maximisation](#aspirations-instead-of-maximisation) | Can a robot meet an aspiration, a set of acceptable values, without maximising anything? | 14 | 4 | 3 |
| [Decision rules, and policy models of AI players](#decision-rules-and-policy-models-of-ai-players) | Which axioms force the power law or the exponential rule, and which policy does the evaluation expect of an AI player? | 33 | 3 | 3 |
| **The axioms of the EMPO paper** | | | | |
| [The objects that the axioms speak of](#the-objects-that-the-axioms-speak-of) | Which data does a metric read, and on which domain? | 11 | 2 |  |
| [What holds, what fails, what repairs it](#what-holds-what-fails-what-repairs-it) | Do the paper's axioms leave its metrics, level by level? | 40 | 1 | 1 |
| [Moves that take time: the SemiMarkov and the Tick domain](#moves-that-take-time-the-semimarkov-and-the-tick-domain) | The same where moves have durations. | 35 |  |  |
| [Goals as trajectories: which count of possibilities](#goals-as-trajectories-which-count-of-possibilities) | If a goal is a course of events, which weighted count of courses do the axioms leave? | 45 | 3 | 1 |
| [Renaming, and the order of simultaneous events](#renaming-and-the-order-of-simultaneous-events) | Do the metrics ignore names, and the order in which simultaneous moves are written? | 22 |  |  |
| [Two plays side by side](#two-plays-side-by-side) | What is the product of two models, with rounds, clocks or ticks? | 11 |  |  |
| **Steerability** | | | | |
| [Prevention along a path](#prevention-along-a-path) | How well can an overseer prevent things step by step, against the best that is possible? | 24 | 4 | 4 |
| [One robot](#one-robot) | Which axioms leave the prevention steerability of one robot? | 15 | 2 | 2 |
| [A fleet of robots](#a-fleet-of-robots) | Which axioms leave the aggregate over several robots, with kinds and with weights? | 30 | 2 | 8 |
| **Responsibility, ambiguity, groups** | | | | |
| [Our models as trees of the responsibility library](#our-models-as-trees-of-the-responsibility-library) | Do the theorems of the responsibility library hold on our models? | 30 | 4 | 6 |
| [Moves without probabilities, and groups that act as one](#moves-without-probabilities-and-groups-that-act-as-one) | What is a value if the chances of a move are unknown, and what can a group do that shares its information? | 8 |  |  |
| **Beliefs and inference** | | | | |
| [What an AI player remembers and believes](#what-an-ai-player-remembers-and-believes) | When is the memory of an AI player a posterior, and when do two AI players agree? | 14 | 2 | 5 |
| [Models inside models](#models-inside-models) | Does a model code that may contain itself have exactly one value? | 8 | 3 | 1 |
| [Assistance games](#assistance-games) | Can an assistance game be solved with the belief as the robot's memory? | 8 | 4 | 4 |
| [Active inference, and how to be satisfied with enough](#active-inference-and-how-to-be-satisfied-with-enough) | How do the forms of the expected free energy compare, and what does a rule guarantee that stops at enough? | 17 | 2 | 4 |
| **Hierarchies of models** | | | | |
| [Two-level models and options](#two-level-models-and-options) | When is a coarse model exact for policies over options of the fine one? | 12 | 4 | 3 |
| [Bounds on coarse models, and updates](#bounds-on-coarse-models-and-updates) | Which bounds does a coarse model give, and what happens to them if a part is refined? | 7 | 3 | 1 |
| [Discretised time](#discretised-time) | How far is a model with time steps from one with waits of any law? | 6 | 2 |  |
| [Families of models of partial scope](#families-of-models-of-partial-scope) | What do models that each cover a part of the world say together? | 21 |  |  |
| [Players that stand for several humans](#players-that-stand-for-several-humans) | What is lost if one player stands for many humans or for a group? | 20 |  |  |
| **Other layers** | | | | |
| [Continuous states and times](#continuous-states-and-times) | Do the finite definitions agree with those by measures, and how far is a model that is cut? | 22 | 8 | 5 |
| [The model in the robot's head against reality](#the-model-in-the-robots-head-against-reality) | How wrong are the values if the robot's model is wrong? | 12 | 6 |  |
| [Worked examples with exact numbers](#worked-examples-with-exact-numbers) | Do the definitions compute what was worked out by hand? | 9 |  |  |

## The metric of the published note

### One model out of a hierarchy, and its count

How is the metric computed from a hierarchy of models that refine each other?

* `handoverNeutral_iff` (`Trial/Power/CompoundSplit.lean`): The split in proportion to the hand-over is the only neutral one: for `ζ > 1`, among the splits with positive parts that add up to the volume of the waypoint, the hand-over is neutral exactly for `S = R`.
* `axiomGR_iff` (`Trial/Power/CompoundGeneric.lean`): (GR) fixes the yardstick: the count with the yardstick `p₁` is the expected count of the refined model with the yardstick `p₀`, on every hierarchy, exactly if `p₁ = p₀ C^(1/(ζ−1))`, where `C` is the factor of the random split.
* **Read first**: `Compound` (the compound model and its count), `CompoundLevels` (scale factors), `CompoundLow` (long-term power), `CompoundMetric` (the metric in bits). `HierUnder` gives the hierarchy for a given policy of the robot.
* Notes: `notes/hierarchy-metric.md`, `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (20) | `Power/Compound` | The candidate metric on a hierarchy of models: the compound model and its count |
| R (1) | `Power/CompoundAct` | The value of the robot's actions on the compound model, at count level |
| R (4) | `Power/CompoundLevels` | The levels above the count, with their scale factors |
| R (6) | `Power/CompoundLow` | The powerlessness count of the compound model |
| R (11) | `Power/CompoundMetric` | The candidate metric on a hierarchy, in bits |
| R (3) | `Power/CompoundSound` | Sound data of a hierarchy, and counts that are at least 1 |
| R (4) | `Power/HierUnder` | A hierarchy of models for a given policy of the robot |
| P | `Power/CompoundAxioms` | The hierarchy axioms (H1) to (H3) of the candidate metric, as predicates |
| P | `Power/CompoundMerge` | The two readings of the waypoints of the compound model `M*` |
| P | `Power/CompoundRec` | The count of the compound model is well defined |
| P | `Power/CompoundSplit` | The split of a waypoint by a hand-over, and its neutrality |
| P | `Power/CompoundStretch` | The passage sums of a refined stretch against the coarse term |
| version | `Power/CompoundGeneric` | If a random split of waypoints must not change the count, the unit of volume is fixed (another axiom: a random split of waypoints must not change the expected count) |
| link | `Power/CompoundGoals` | Goals as itineraries, and the count of one model as a sum over goals (recursive count = sum over goals; three files use it) |
| link | `Power/CompoundSingle` | A hierarchy of one single model gives the weighted count of the round model (also: the only function that solves the equations of the count of one model) |
| link | `Power/CompoundSplitAct` | The split at a hand-over from the axiom on splitting an action (derives the neutrality of hand-overs from the axiom on splitting an action) |
| verdicts | `Power/CompoundCut` | The count of a model depends on the rest of the hierarchy only through its exit values |
| verdicts | `Power/CompoundVerdicts` | A consistent refinement never lowers the count; when it leaves the count unchanged |
| needed | `Power/CompoundH1Not` | Counterexample: a refinement with proportional capabilities can change the count (counterexample to a claim of the public note) |
| needed | `Power/CompoundSame` | All actions of one decision must be evaluated on the same hierarchy of models (without this condition two actions with the same consequence can get different values) |
| tools | `Power/CompoundRefine` | What refining one stretch of a model does to the count (for CompoundVerdicts) |

### Axioms on the count of one person

Which axioms force the sum of `v^(1−ζ) q^ζ` over the waypoints?

* `timeCount_iff` (`Trial/Power/RandCountIff.lean`): The axioms on the count characterise the count of the note, for any law of the time of arrival.
* `countAxioms_iff` (`Trial/Power/WholeCountIff.lean`): The axioms (V0) to (V6) characterise the note's count (main theorem of the count).
* **Read first**: `RandCount` and `RandCountIff` first: the time of arrival may have any law. The files `WholeCount…` treat sure durations, the special case; `WholeCountIndep`, `…Rivals`, `RandNeeded…` show which axioms are needed.
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (5) | `Power/RandCount` | The count where the time of arrival may have any law |
| R (10) | `Power/RandTime` | Random durations |
| P | `Power/RandCells` | A random time between two times with finitely many values |
| P | `Power/RandCountIff` | The axioms on the count characterise it for any law of the time of arrival |
| P | `Power/RandDisc` | Every discount of random durations is a Laplace transform |
| P | `Power/WholeCountAxioms` | The axioms (V0) to (V6) of a count on hierarchies |
| P | `Power/WholeCountCore` | The count of the weighted metric from its axioms, the core on functions |
| P | `Power/WholeCountData` | What a count reads of a hierarchy |
| P | `Power/WholeCountFamily` | A family of counts, and which axioms each member meets |
| P | `Power/WholeCountFan` | Every finite list of waypoints is shown by a small hierarchy |
| P | `Power/WholeCountForm` | The form that the axioms force on a function of the data |
| P | `Power/WholeCountIff` | The axioms (V0) to (V6) characterise the note's count |
| P | `Power/WholeCountLocal` | Counts that are a function of the data, and the axioms on that function |
| P | `Power/WholeCountSolve` | Every function of the data gives a count on hierarchies |
| P | `Power/WholeCountWait` | The capability of a random wait, from axioms |
| version | `Power/RandNeededCount` | The complete list for durations with any law, without the axioms that follow (25 conditions in place of 28; three of them follow from the others) |
| version | `Power/RandNeededCuts` | With random times one clause of the axiom on cuts follows from the others (the shortest list for one move: the clause on two chance moves and the steady state left out) |
| version | `Power/RandNeededSteady` | With random times the steady state axiom follows from the other axioms on a move (a shorter list for one move, with a characterisation) |
| version | `Power/WholeCountCap` | Four axioms on waits in the count replaced by one that names a capability (the twelve axioms with one axiom in place of four; same counts) |
| version | `Power/WholeCountCopies` | The rival count with another exponent for the weight of an action (one axiom replaced: how the split of an action in two copies counts) |
| version | `Power/WholeCountMean` | The rival count that averages over a random wait (one axiom replaced: how a random wait is read) |
| needed | `Power/RandNeeded` | Axioms on a move with random time: cutting a wait and monotony do not follow from others (also tools for the two files that follow it (RandNeededRules, RandNeededChance)) |
| needed | `Power/RandNeededChance` | Axioms on a move with random time: the clauses on chance around a wait are needed |
| needed | `Power/RandNeededCountHier` | Nothing can be left out of the shorter list for durations with any law (final theorem on the independence of the 25 conditions, for metrics on hierarchies) |
| needed | `Power/RandNeededCountList` | None of the 25 conditions for durations with any law follows from the others (the same on the level of functions of the data) |
| needed | `Power/RandNeededCountRivals` | For each axiom on the count and on one player's power, an example that meets the others (examples for 11 of the 25 conditions) |
| needed | `Power/RandNeededCountSure` | Which examples for sure waits do not carry over to waits with any law (two examples for sure waits fail for random ones; one axiom is needed only in some wordings) |
| needed | `Power/RandNeededRules` | Axioms on a move with random time: five more that do not follow from the others |
| needed | `Power/WholeCountExcept` | For each axiom of the count, a count that meets all the others (the examples for WholeCountIndep) |
| needed | `Power/WholeCountIndep` | The twelve axioms on the count of one person are independent (for random waits with finitely many values; any law: RandNeededCountList) |
| tools | `Power/RandNeededCountFam` | A family of counts for durations with any law, and which conditions each member meets (for the examples in RandNeededCountRivals) |
| tools | `Power/RandNeededCountFan` | Data with any laws occur on hierarchies with random durations (carries examples from data to hierarchies, for RandNeededCountHier) |
| tools | `Power/RandNeededCountRead` | Readings of the law of a time of arrival, for the examples (for the examples in RandNeededCountRivals) |
| tools | `Power/RandNeededMix` | Lots over random times, and the values that random waits can give (for RandNeededCuts) |
| tools | `Power/WholeCountShape` | The form of a count while nothing is said on random waits and on the weight of an action (first step of the characterisations in WholeCountMean and WholeCountCopies) |

### Axioms on the power of all and on long-term power

Which axioms force the aggregate over people with their numbers, and the discounted sum over time?

* `WholeAgg.aggHierAxioms_iff` (`Trial/Power/WholeAggHier.lean`): The axioms characterise the note's level P on hierarchies: an aggregate power meets the axioms if and only if there is one `ξ > 0` such that on every hierarchy with at least one player and positive numbers of humans, for every level I of at least 0, `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))`.
* `WholeLow.lowRand_iff` (`Trial/Power/RandLow.lean`): The characterisation, for one move with random times: a rule meets (L1) to (L4), (L5′), (L6) and (L7) if and only if, on every law of a move, it is `L = −(1/η) log₂ E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L′)]` for some `η, κ, ω > 0`, where the durations may have any law.
* **Read first**: `WholeAggRule` and `WholeLowRule` state the axioms; `RandLow` admits random durations. `WholeLowTop…` admits the value `∞` at the edge.
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (2) | `Power/RandLow` | Long-term power where a move may take a random time with any law |
| R (1) | `Power/WholeAggHier` | The axioms on aggregate power characterise the note's level P, on hierarchies |
| R (8) | `Power/WholeAggRule` | The axioms on aggregate power, on profiles |
| R (4) | `Power/WholeLowHier` | Long-term powers on hierarchies, and the rule for one move |
| R (13) | `Power/WholeLowRule` | The axioms on long-term power, for one move |
| R (2) | `Power/WholeLowUnit` | The axioms that the note's `metricL` meets without a constant |
| P | `Power/WholeAggCore` | Groups enter an aggregate power through their values alone |
| P | `Power/WholeAggForm` | The axioms on aggregate power characterise the note's level P, on profiles |
| P | `Power/WholeAggJoin` | Joining two groups of players, the real-number core of the aggregate power |
| P | `Power/WholeLowCore` | From the axioms on long-term power to the rule of the note |
| P | `Power/WholeLowCut` | The cut axiom on long-term power is the conjunction of four clauses |
| P | `Power/WholeLowMetric` | The axioms on long-term power characterise the note's level L |
| P | `Power/WholeLowReal` | All data of one move occur, already with one model and one move |
| P | `Power/WholeLowSat` | The axioms on long-term power hold exactly for the rules of the note |
| version | `Power/WholeLowTop` | Long-term power that may be infinite, for one move (later values may be infinite: definitions, for WholeLowTopForm and WholeLowTopSat) |
| version | `Power/WholeLowTopForm` | The axioms on long-term power fix its values at ∞ (later values may be infinite; the harder half of the characterisation in WholeLowTopSat) |
| version | `Power/WholeLowTopSat` | Long-term power that may be infinite, the characterisation for one move (later values may be infinite) |
| link | `Power/WholeLowGlobal` | Axioms on long-term power, read on whole hierarchies (two axioms on one move are equivalent to invariances on whole hierarchies) |
| verdicts | `Power/WholeLowForms` | Long-term power with durations: which forms need only the value at a cut, not the play (the library's three forms for durations, against the axiom on cuts) |
| needed | `Power/WholeAggRivals` | The axioms on aggregate power are independent |
| needed | `Power/WholeLowIndep` | The axioms on long-term power are independent of each other (final theorem for moves with sure waits; random times: RandNeeded, …Rules, …Chance) |
| needed | `Power/WholeLowRivals` | Five clauses on long-term power that do not follow from the others (examples for WholeLowIndep) |
| needed | `Power/WholeLowRivalsB` | Two more clauses on long-term power that do not follow from the others (examples for WholeLowIndep) |
| needed | `Power/WholeLowSum` | The steady state with a free unit does not follow from the other clauses (also for the list with a free unit in the steady state) |
| needed | `Power/WholeLowWorstRule` | Two more clauses on long-term power that do not follow: rules that weigh the worst branch (examples for WholeLowIndep) |
| tools | `Power/WholeLowGen` | The ten clauses of the axioms on long-term power, and rules that average a generator (for the independence proofs in WholeLowRivals, WholeLowIndep and WholeMetricClauses) |
| tools | `Power/WholeLowWorst` | A share of the expectation and a share of the largest value (for WholeLowWorstRule) |

### One list of axioms for the whole metric

Do the axioms leave exactly the metric of the note, with exactly one choice of its six numbers?

* **Main theorem** `timeMetricAxioms_iff_unique` (`Trial/Power/RandMetricSure.lean`): The characterisation with exactly one choice of the numbers: a power metric on hierarchies with random durations meets the axioms if and only if there is exactly one choice of the six numbers, with the signs of `Numbers.Ok`, for which it has the values of the note's metric.
* `WholeMetric.metricAxioms_iff` (`Trial/Power/WholeMetricIff.lean`): One list of axioms characterises the complete weighted metric (main theorem).
* `timeMetric_sure` (`Trial/Power/RandMetricSure.lean`): On sure durations the metric for random durations is the metric for numbers.
* **Read first**: `RandMetric` states the list for durations with any law, `RandMetricSure` has the theorem. `WholeMetric…` is the list for sure durations, a special case of the metric (`timeMetric_sure`); there each of the 31 axioms is shown to be needed (`WholeMetricIndep`).
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (9) | `Power/RandMetric` | The complete weighted metric where every duration may have any law |
| R (2) | `Power/WholeMetricNumbers` | The numbers of the complete weighted metric are determined by its values |
| P | `Power/RandMetricIff` | The axioms characterise the complete weighted metric for durations with any law |
| P | `Power/RandMetricSure` | Sure durations as a special case, and exactly one choice of the six numbers |
| P | `Power/WholeMetric` | One list of axioms for the complete weighted metric |
| P | `Power/WholeMetricIff` | The axioms characterise the complete weighted metric |
| version | `Power/WholeMetricTop` | The complete weighted metric with long-term power ∞ at the edge (long-term power may take the value infinity) |
| link | `Power/SemiMarkovMetric` | The complete weighted metric on the SemiMarkov domain (the characterisation for any law of durations, read on models of the SemiMarkov domain) |
| link | `Power/SemiMarkovWay` | Models of the SemiMarkov domain as hierarchies of one model (the reading of such a model as a hierarchy, used by SemiMarkovMetric) |
| link | `Power/WholeMetricRound` | The complete weighted metric on models of the Round domain (also compares the recursion of long-term power with that of the EMPO paper) |
| needed | `Power/WholeMetricIndep` | Each axiom on the complete weighted metric is independent of all the others (final theorem on the independence of the 31 axioms; waits with finitely many values) |
| needed | `Power/WholeMetricRival` | Power metrics that break exactly one axiom on the count (the examples on the count, for WholeMetricIndep) |
| tools | `Power/WholeMetricClauses` | The list of axioms on the complete weighted metric, clause by clause (gives a name to each of the 31 axioms, for the independence proofs) |

### Plays that may never end

What is the metric where situations can recur?

* **Main theorem** `endless_iff_unique` (`Trial/Power/EndlessRec.lean`): The characterisation with exactly one choice of the six numbers.
* **Read first**: `EndlessCut`, `EndlessLimit`, `EndlessMetric`, `EndlessAxioms`; the theorem is in `EndlessRec`.
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (10) | `Power/EndlessAxioms` | Axioms for the complete metric where plays may never end |
| R (7) | `Power/EndlessCut` | A hierarchy of models whose plays are cut after some steps |
| R (2) | `Power/EndlessLimit` | Values that may be infinite, and limits of a step that is repeated |
| R (1) | `Power/EndlessMetric` | The power of all where counts may be infinite, and the limit of long-term power |
| R (4) | `Power/EndlessValues` | The metric on cut plays, step by step |
| P | `Power/EndlessIff` | The axioms characterise the complete metric also where plays never end |
| P | `Power/EndlessKernels` | The steps of the two recursions on a hierarchy |
| P | `Power/EndlessRec` | One choice of the six numbers, and the note's recursion for the count |
| link | `Power/EndlessLow` | Endless plays: when long-term power is the only bounded solution of the note's recursion (where time runs on, the limit over cut plays is the only bounded solution) |
| example | `Power/EndlessExample` | An endless play in closed form: one of `m` things, again and again (count and long-term power in closed form; when the count is finite) |

### Births, deaths, and which human lives which life

Who is counted if people are born or die, and does it matter which human lives which life?

* `Births.RanksBy.noSadistic_iff` (`Trial/Power/BirthsMomentTable.lean`): No sadistic conclusion for `b > 0`: exactly for `k = 2^(−ξ b)`.
* `Lives.aggOf_swap_iff` (`Trial/Power/WeightedLives.lean`): When two players may exchange their powers in the weighted metric: if the powers differ, exactly when the players stand for the same number of humans.
* **Read first**: `BirthsMoment` (one moment), `BirthsTime` (over time), `BirthsTimeHier` (on hierarchies); `Newborn` and `GeneralBirths` state further axioms on who is counted; `WeightedLives` for players that stand for several humans.
* Notes: `notes/entities.md`, `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| version | `Power/BirthsMoment` | Births and deaths at one moment, who is counted (definitions of the versions and axioms; one impossibility theorem on the critical level) |
| version | `Power/BirthsTime` | Births and deaths over time, who is counted (definitions of the rules of counting and the axioms; first facts on all rules) |
| link | `Power/BirthsTimeHier` | Births and deaths over time, on hierarchies (every course of events occurs in a hierarchy, so the counterexamples hold there too) |
| link | `Power/WeightedLivesOrder` | Two orders of aggregation, with the numbers of humans (people first or moments first: the same for equal exponents; verdicts on anonymity) |
| verdicts | `AxiomPool/GeneralBirths` | The pool of axioms in general: births and deaths with time and chance (axioms of BirthsMoment, stated over time and with chance) |
| verdicts | `AxiomPool/Newborn` | The pool of axioms: births, deaths and trades with those who come later (who is counted: six axioms, four rules) |
| verdicts | `Power/BirthsMomentMean` | Births and deaths at one moment, the verdicts for the mean |
| verdicts | `Power/BirthsMomentTable` | Births and deaths at one moment, the verdicts for total, critical level and "all" (the lemmas behind the tables in BirthsMomentVerdicts) |
| verdicts | `Power/BirthsMomentVerdicts` | Births and deaths at one moment, the tables of the four versions |
| verdicts | `Power/BirthsTimeVerdicts` | Births and deaths over time, the verdict table |
| verdicts | `Power/WeightedLives` | Which human lives which life, for players that stand for several humans (two readings of the axiom; the one for humans is equivalent to the split of a player) |

## Power without goals

### One choice with finitely many outcomes

Which axioms that name no goal leave exactly the individual power of the note?

* **Main theorem** `GoalFree.goalFree_iff` (`Trial/GoalFree/Unique.lean`): the characterisation: the five axioms hold exactly for the metrics `power ζ r` with `ζ ≥ 1`, `r ≥ 0`.
* **Read first**: `Situations` states the five axioms, `Unique` has the theorem. `Needed` and `NeededPlans` show which axioms are needed; `Differences` has axioms on which this metric and Klyubin's empowerment part.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `GoalFree/Differences` | Power without goals: axioms on which the two metrics part |
| R (3) | `GoalFree/Options` | Numbers of options: what a choice and a lot do to them |
| R (22) | `GoalFree/Situations` | Power without goals: situations, and five axioms on them |
| P | `GoalFree/Complete` | The complete metric without goals |
| P | `GoalFree/OptionsMean` | Counting options in the arithmetic mean: the individual power |
| P | `GoalFree/Own` | Power without goals: the note's metric and the five axioms |
| P | `GoalFree/SituationsOk` | Power without goals: the constructions give situations |
| P | `GoalFree/Unique` | Power without goals: five axioms, and one family of metrics |
| P | `GoalFree/UniqueAbove` | Power without goals: no metric on the list counts more than the note |
| P | `GoalFree/UniqueBelow` | Power without goals: no metric on the list counts less than the note |
| P | `GoalFree/UniqueCount` | Power without goals: lots, choices and sure outcomes |
| P | `GoalFree/UniqueForm` | Power without goals: the count behind a metric |
| P | `GoalFree/UniqueScale` | Power without goals: the scale of a seen lot is linear or exponential |
| P | `GoalFree/UniqueSteps` | Power without goals: comparisons, sure outcomes, the scale |
| P | `GoalFree/UniqueTold` | Power without goals: to be told more adds at most a fixed amount |
| needed | `GoalFree/Needed` | Power without goals: which axioms cannot be left out (four of the five axioms) |
| needed | `GoalFree/NeededPlans` | Power without goals: that further plans do not lower power cannot be left out (the fifth axiom; the others are in GoalFree/Needed) |
| example | `GoalFree/OnePlan` | A single plan with an uncertain outcome, and two plans that end in even lots (negative values of both metrics for a single uncertain plan) |

### Klyubin's empowerment and its regularised version

Which axioms hold exactly for a channel capacity, and how does it compare with individual power?

* **Main theorem** `GoalFree.klyubin_iff` (`Trial/GoalFree/Bits.lean`): the six axioms hold exactly for Klyubin's empowerment.
* **Main theorem** `GoalFree.regAxioms_iff` (`Trial/GoalFree/RegUnique.lean`): the list holds exactly for the regularised versions with `ζ ≥ 1` and `r ≥ 0`.
* **Main theorem** `GoalFree.regKlyubin_le` (`Trial/GoalFree/Regularised.lean`): The entropy-regularised version of Klyubin's empowerment is at most `ζ` times the individual power, in every situation: with volumes, delays and any number of plans.
* **Read first**: `Information` (the capacity of a menu), `Capacity`, `BitsBasics` (six axioms) and `Bits` (they hold for Klyubin's empowerment only); `Regularised`, `RegularisedAxioms`, `RegUnique` for the regularised version.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| R (2) | `GoalFree/BitsBasics` | Power without goals, in bits: six axioms, and menus alone |
| R (1) | `GoalFree/Capacity` | Power without goals: Klyubin's empowerment and the five axioms |
| R (1) | `GoalFree/Floor` | How far `regKlyubin ζ r` and `ζ` times the individual power can be apart |
| R (4) | `GoalFree/Information` | Klyubin's empowerment of a menu |
| R (1) | `GoalFree/PlanCapacity` | The capacity of a menu whose plans have a worth of their own |
| R (2) | `GoalFree/Regularised` | The entropy-regularised version of Klyubin's empowerment |
| P | `GoalFree/Bits` | Power without goals, in bits: six axioms, and one metric |
| P | `GoalFree/BitsAbove` | Power without goals, in bits: at most Klyubin's empowerment |
| P | `GoalFree/BitsBelow` | Power without goals, in bits: at least Klyubin's empowerment |
| P | `GoalFree/BitsChoice` | Power without goals, in bits: free choices among sure outcomes |
| P | `GoalFree/BitsRatio` | Power without goals, in bits: means of powers of a ratio of laws |
| P | `GoalFree/BitsSpread` | Power without goals, in bits: a way to draw the plan so that it stands out |
| P | `GoalFree/RegAbove` | The regularised version: an upper bound of power |
| P | `GoalFree/RegBasics` | The list of the regularised version: sure outcomes and free choices |
| P | `GoalFree/RegBelow` | The regularised version: a lower bound of power |
| P | `GoalFree/RegCopies` | The regularised version: the same situation many times |
| P | `GoalFree/RegDraws` | The regularised version: a menu imitated by draws |
| P | `GoalFree/RegLots` | The regularised version: a seen lot between two situations |
| P | `GoalFree/RegUnique` | Power without goals: five axioms, and the regularised versions |
| P | `GoalFree/RegWords` | The regularised version: the power of a code |
| P | `GoalFree/RegularisedAxioms` | The entropy-regularised version of Klyubin's empowerment meets its list |
| P | `GoalFree/RegularisedLots` | The entropy-regularised version of Klyubin's empowerment: lots and choices |
| link | `GoalFree/CapacityOrders` | The capacities of the orders `α` of information theory (for ζ = 1 the metrics between empowerment and individual power are capacities of orders above 1) |
| verdicts | `GoalFree/RegularisedMore` | The entropy-regularised version of Klyubin's empowerment: further axioms |
| needed | `GoalFree/BitsNeeded` | Power without goals, in bits: which axioms cannot be left out (four of the six axioms) |
| needed | `GoalFree/BitsNeededNoise` | Power without goals, in bits: the axiom on changes that nobody steers is needed |
| needed | `GoalFree/BitsNeededPlans` | Power without goals, in bits: the axiom on further plans is needed, and so all six are (with the final theorem for all six) |
| tools | `GoalFree/Guess` | Lower bounds of mutual information from the chance to guess right (Fano, Gibbs) (for Floor, Revelation and others) |

### The family between the two metrics

What lies between the regularised version and individual power, and which list of axioms holds for all of it?

* **Main theorem** `GoalFree.family_iff` (`Trial/GoalFree/Family.lean`): The list holds exactly for the family.
* **Read first**: `Between` (the metrics), `Family` (one list for all orders `β`). `Mean…` and `Order…` are lemmas on means of an order.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| R (3) | `GoalFree/Between` | Metrics between Klyubin's empowerment and individual power |
| R (2) | `GoalFree/Family` | One list of axioms for the whole family |
| P | `GoalFree/BetweenEnds` | The two ends of the family between Klyubin's empowerment and power |
| P | `GoalFree/BetweenFirst` | The first-order condition for the family of metrics |
| P | `GoalFree/BetweenOrder` | The metrics between Klyubin's empowerment and power grow with their order |
| P | `GoalFree/MeanAbove` | The mean of order β: a bound from one comparison measure |
| P | `GoalFree/MeanBelow` | The mean of order β: at least the options of the metric between the two |
| P | `GoalFree/MeanCentre` | The mean of order β: no more options than the metric between the two |
| P | `GoalFree/MeanCover` | Disjoint sets of one size inside the sets of a family |
| P | `GoalFree/MeanLots` | Seen lots under a mean of order β |
| P | `GoalFree/MeanOrder` | Which orders the mean after a seen lot can have |
| P | `GoalFree/MeanTypes` | The mean of order β: outcomes of finitely many types |
| P | `GoalFree/MeanUnique` | The axioms with the mean of order β single out one family |
| P | `GoalFree/MeanWords` | The mean of order β: disjoint sets of outcomes as the words of a code |
| P | `GoalFree/OrderMeans` | Means of an order, and laws made from laws |
| P | `GoalFree/Orders` | Sums with a mean over the plans |
| P | `GoalFree/OrdersChoice` | Sums with a mean over the plans, over a choice |
| version | `GoalFree/LowPower` | Metrics that take a mean of an order below 0 (further metrics that meet the common axioms, orders below 0) |
| link | `GoalFree/Bent` | Individual power as Klyubin's empowerment with chances changed at a price (the case of order 1; BetweenBent has the whole family and uses this file) |
| link | `GoalFree/BetweenBent` | The whole family as Klyubin's empowerment with chances changed at a price (each metric of the family is the regularised empowerment with a price for luck) |
| verdicts | `GoalFree/LotStrict` | When a lot is drawn, power falls on average (strict version of a verdict in GoalFree/Family: when exactly the average falls) |
| verdicts | `GoalFree/OrderLoss` | Means of any order: which order, and what a lot costs (a metric takes the mean of one order only; for orders but 0 and 1 the cost of a lot varies) |
| tools | `GoalFree/OrdersBelow` | Sums with a mean of an order below 1 over the plans (for LowPower) |

### Several rounds, and how well a goal can be read from behaviour

How do the metrics of a whole play compare with the predictability of a goal?

* **Main theorem** `GoalFree.game_chain` (`Trial/GoalFree/RevealingGame.lean`): the chain of the paper, up to the individual power that counts courses.
* **Read first**: `Rounds`, `RoundsCapacity`, then `RevealingGame`.
* Notes: `notes/goal-free.md`, `notes/revealing-goals.md`.

| | module | what it holds |
|---|---|---|
| R (2) | `GoalFree/RevealingGame` | The capacity of the goal-revelation paper is the one of the whole play |
| R (1) | `GoalFree/Rounds` | Power without goals: several rounds |
| R (1) | `GoalFree/RoundsCapacity` | Klyubin's empowerment over several rounds, also entropy-regularised |
| P | `GoalFree/RevealingPlay` | Plays of the goal-revelation paper: the first round, and a formula for directed information |
| link | `GoalFree/RevealingPower` | The individual power of the goal-revelation paper is the metric with random times |
| link | `GoalFree/Revelation` | How well the outcome predicts the goal (bounds from the goal-revelation paper, for situations) |

### Random times, plans that may fail, any number of plans

Do the characterisations hold where outcomes come at random times or not at all?

* `GoalFree.prospectAxioms_existsUnique` (`Trial/GoalFree/ProspectsUnique.lean`): The characterisation, for exactly one pair of numbers.
* `GoalFree.prospectOptionAxioms_existsUnique` (`Trial/GoalFree/ProspectsFamilyIff.lean`): The characterisation, for exactly one triple of numbers.
* **Read first**: `Prospects` contains the situations with sure delays as a special case; `ProspectsUnique` has the characterisation, `ProspectsFamily…` the one of the whole family.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| R (19) | `GoalFree/Prospects` | Power without goals: random times, plans that may fail, any number of plans |
| R (1) | `GoalFree/ProspectsCount` | The count behind a metric on prospects: names, merging, seen lots |
| R (1) | `GoalFree/ProspectsPeople` | Several persons and the long run, with random times |
| R (1) | `GoalFree/ProspectsRounds` | Several rounds with random times |
| P | `GoalFree/ProspectsBounds` | Tools for bounds of the power of a prospect whose outcomes come within a given time |
| P | `GoalFree/ProspectsFixed` | Situations among the prospects |
| P | `GoalFree/ProspectsLoss` | What a plan that may come to nothing costs, and choices among such plans |
| P | `GoalFree/ProspectsOwn` | The note's metric meets the five axioms on prospects |
| P | `GoalFree/ProspectsRepeat` | A prospect again and again: factors that do not matter |
| P | `GoalFree/ProspectsSandwich` | The count of a prospect between two multiples of the note's count |
| P | `GoalFree/ProspectsUnique` | The five axioms on prospects force the note's metric, also for random times |
| version | `GoalFree/ProspectsFamily` | Metrics between Klyubin's empowerment and individual power, for random times (definitions; the characterisation is in ProspectsFamilyIff) |
| version | `GoalFree/ProspectsFamilyIff` | The characterisation of the family of metrics for random times (list of the whole family, on the larger domain with random times) |
| version | `GoalFree/ProspectsFamilyList` | The family of metrics for random times meets its list of axioms (the easier half of the characterisation in ProspectsFamilyIff) |
| version | `GoalFree/ProspectsFamilyPeople` | Several persons and the long run, with the family of metrics on prospects |
| link | `GoalFree/ProspectsFamilyOrder` | How the family of metrics on prospects depends on its order (the metrics grow with their order and tend to the individual power) |
| verdicts | `GoalFree/ProspectsFamilyLoss` | What failing and waiting cost in the family of metrics (consequences of the axioms: formulas for a chance to fail and a random wait) |
| needed | `GoalFree/ProspectsBits` | No metric meets the axioms of the regularised empowerment once plans may come to nothing (impossibility result; ProspectsFamily uses its lemmas) |
| needed | `GoalFree/ProspectsFamilyNeeded` | Which axioms of the family on prospects cannot be left out (five of the six axioms) |
| needed | `GoalFree/ProspectsNeeded` | Power without goals, with random times: three axioms that cannot be left out (three of the five axioms; the one on further plans: ProspectsNeededPlans) |
| needed | `GoalFree/ProspectsNeededList` | A list without redundant axioms, for groups with prospects and for moves with random times (also: three of the twenty conditions follow from the others) |
| needed | `GoalFree/ProspectsNeededPeople` | No axiom on several persons can be left out, for prospects (for every metric for one human under which unrelated outlooks add up) |
| needed | `GoalFree/ProspectsNeededPlans` | Power without goals, random times: that further plans do not lower power is needed |
| tools | `GoalFree/ProspectsAgree` | Metrics that agree on situations agree for random times (main step of the characterisation in ProspectsFamilyIff) |
| tools | `GoalFree/ProspectsFamilyAxioms` | The sums of the metrics between Klyubin's empowerment and individual power (for ProspectsFamilyList) |
| tools | `GoalFree/ProspectsFamilyLimits` | The family of metrics for random times, and times without a bound (for ProspectsFamilyIff) |
| tools | `GoalFree/ProspectsNet` | Prospects with fixed times are close to situations (for ProspectsAgree) |
| tools | `GoalFree/ProspectsRows` | Sums over rows of chances that need not add up to 1 (for ProspectsFamily) |
| tools | `GoalFree/ProspectsSlots` | Prospects whose outcomes are split by slots of time (for ProspectsAgree) |

### Any set of outcomes

What remains if the outcomes form any measurable space?

* `GoalFree.wideAxioms_existsUnique` (`Trial/GoalFree/WideForm.lean`): And for one pair of numbers only.
* `GoalFree.bounded_existsUnique` (`Trial/GoalFree/WideIff.lean`): … and for exactly one choice of the two numbers.
* **Read first**: `Wide`, `WideForm`, `WideFinite` (finitely many outcomes as a special case), `WideBeyond` (where the five axioms are not enough).
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| version | `GoalFree/Wide` | Power without goals for any set of outcomes: definitions, and a list of six axioms (outcomes in any measurable space: definitions and the list with six axioms) |
| version | `GoalFree/WideFive` | Power without goals for any set of outcomes: the note's metric meets the five axioms (the five axioms asked of any outcomes; the easier half of WideIff) |
| version | `GoalFree/WideForm` | Power without goals for any set of outcomes: six axioms single out the note's metric (characterisation with a sixth axiom, on all prospects with any outcomes) |
| version | `GoalFree/WideIff` | Any set of outcomes: five axioms suffice for finite volume and bounded densities (characterisation with five axioms, for finite volume and bounded densities) |
| needed | `GoalFree/WideBeyond` | Power without goals: where five axioms are not enough (both conditions of WideIff (finite volume, bounded densities) are needed) |
| example | `GoalFree/WideExample` | Power without goals: placing a marker on a line (the power is log₂(1/error) + (1/ζ) log₂(length)) |
| tools | `GoalFree/WideBounded` | Power without goals: wide prospects with a finite volume and bounded densities (the class of prospects on which WideIff holds) |
| tools | `GoalFree/WideCells` | Power without goals: finite descriptions of a space of outcomes (for Wide and WideForm) |
| tools | `GoalFree/WideFinite` | Power without goals: finite prospects among the wide ones (for WideIff: the theorem for finitely many outcomes applies there) |
| tools | `GoalFree/WideNoise` | Power without goals: a change of the outcome that nobody steers, for any number of outcomes (the first of the five axioms for the metric, used by WideFive) |
| tools | `GoalFree/WideNow` | Power without goals: prospects with one plan and without a wait (for WideUpper) |
| tools | `GoalFree/WideOps` | Power without goals: the constructions for any number of outcomes (definitions of the constructions that the axioms speak of) |
| tools | `GoalFree/WideUpper` | Power without goals: no more power than the metric (the harder half of the characterisation in WideIff) |
| tools | `GoalFree/WideWaits` | Power without goals: random times split off the outcome (for WideUpper) |

### Several persons, hierarchies, the complete metric

Do axioms that name no goal leave exactly the complete metric of the note, on every hierarchy?

* **Main theorem** `hier_iff_unique` (`Trial/GoalFree/HierComplete.lean`): The characterisation with exactly one choice of the numbers.
* **Read first**: `People` (several persons), `HierOutlook` (what a person has before them in a hierarchy), `HierComplete` (the theorem).
* Notes: `notes/goal-free.md`, `notes/hierarchy-metric.md`.

| | module | what it holds |
|---|---|---|
| R (7) | `GoalFree/HierComplete` | The complete metric on hierarchies of models, characterised without goals |
| R (6) | `GoalFree/HierOutlook` | The outlook of a player in a hierarchy of models |
| R (1) | `GoalFree/Outlook` | What one person has before them, in general |
| R (8) | `GoalFree/People` | Several persons, each with a situation of their own |
| P | `GoalFree/PeopleForm` | The power of all, characterised without goals |
| P | `GoalFree/PeopleMetrics` | The power of all for the three lists on one human |
| version | `GoalFree/HierEndless` | The axioms without goals where plays may never end (characterisation without goals for plays that may never end) |
| version | `GoalFree/HierEndlessUnique` | The axioms without goals where plays may never end: one choice of the six numbers (the same with exactly one choice of the numbers) |
| verdicts | `GoalFree/CommonLot` | A lot that everybody sees (what the draw of a public lot does to the power of all, for metrics of every order) |
| verdicts | `GoalFree/Veil` | Chance for one human and inequality between humans (the veil axiom holds exactly if the mean after a lot has the order −ξ) |
| needed | `GoalFree/HierNeeded` | Nothing can be left out of the shorter list for the characterisation on hierarchies (final theorem for the seventeen conditions) |
| needed | `GoalFree/PeopleNeededLists` | No axiom on several persons can be left out, for each of three lists for one human (people_needed: for every metric for one human under which unrelated outlooks add up) |

## A pool of candidate axioms

### One choice: outcomes, volumes, channels, options

Which axioms from the literature on choice and information hold for the metric of the note, and for which numbers?

* **Read first**: `Menus` first; each file starts with a table of its axioms and verdicts.
* Notes: `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `AxiomPool/Channels` | The pool of axioms without goals: outcomes seen through a channel |
| R (1) | `AxiomPool/ChannelsLoss` | The pool of axioms without goals: lost outcomes and noise |
| R (1) | `AxiomPool/ChannelsNumbers` | The pool of axioms without goals: numbers of outcomes and of options |
| R (8) | `AxiomPool/Menus` | The pool of axioms: what one person can bring about |
| R (1) | `AxiomPool/OthersGoals` | The pool of axioms: humans and goals without influence, links and delays |
| R (1) | `AxiomPool/Volumes` | The pool of axioms: volumes behind a channel |
| P | `AxiomPool/OthersGames` | The pool of axioms: examples with a second player, and the power of groups |
| version | `AxiomPool/ShortList` | A short list of axioms that singles out the formula for one round (characterisation of the note's formula for one round, by four axioms) |
| version | `AxiomPool/ShortListMenus` | A short list of axioms that names no goal (characterisation of the ranking of menus, by three axioms; also: each is needed) |
| verdicts | `AxiomPool/ChannelsCoordinates` | The pool of axioms without goals: a continuum of outcomes in other coordinates (for a continuum of outcomes; with an example where the volumes do not go along) |
| verdicts | `AxiomPool/ChannelsEnds` | The pool of axioms without goals: does only the end count? (the note's metric also counts what lies on the way) |
| verdicts | `AxiomPool/ChannelsMeaning` | The pool of axioms without goals: power read as information, guesses or goals attained (one round, information, guesses, goals attained; several rounds: GeneralRoundsNumbers) |
| verdicts | `AxiomPool/ChannelsMixtures` | The pool of axioms without goals: chance, seen and unseen (one round; one of its axioms for several rounds: GeneralRoundsChange) |
| verdicts | `AxiomPool/ChannelsSplit` | The pool of axioms without goals: outcomes split by lot, and names (one round; several rounds: GeneralRoundsSplit) |
| verdicts | `AxiomPool/Options` | The pool of axioms: freedom of choice, more options (one axiom gives seven others) |
| verdicts | `AxiomPool/OptionsActs` | The pool of axioms: whether the own act counts (two versions of the note's metric side by side) |
| verdicts | `AxiomPool/OptionsActsMore` | Goals that read the own act: prevention, a common chance of failure, joint waypoints |
| verdicts | `AxiomPool/OptionsApart` | The pool of axioms: options that are drawn apart |
| verdicts | `AxiomPool/OptionsChance` | The pool of axioms: no choice, luck, and chance before a choice |
| verdicts | `AxiomPool/OptionsDifference` | When the note's metric counts only what the choice changes (sharpens a verdict of OptionsWidths to an exact condition) |
| verdicts | `AxiomPool/OptionsGoals` | The pool of axioms: options and the goals behind them |
| verdicts | `AxiomPool/OptionsNamed` | The pool of axioms: options whose own act is a part of the waypoint (the default of the note; the other Options files treat goals on the landing only) |
| verdicts | `AxiomPool/OptionsNamedMore` | The pool of axioms: more on options whose own act is a part of the waypoint |
| verdicts | `AxiomPool/OptionsPrevent` | To attain and to prevent, with volumes and times (extends a verdict of OptionsWidths to outcomes with volumes and times) |
| verdicts | `AxiomPool/OptionsRedundant` | The pool of axioms: options that make each other redundant |
| verdicts | `AxiomPool/OptionsWidths` | The pool of axioms: prevention, best options, and what a choice changes (OptionsPrevent and OptionsDifference extend two of the verdicts) |
| verdicts | `AxiomPool/Others` | The pool of axioms: freedom of choice when others move too |
| verdicts | `AxiomPool/OthersJoined` | Players who join, with the humans they stand for (coalitions and annexations, seen from the power of all humans together) |
| needed | `AxiomPool/ShortListNeeded` | The short list of axioms for one round: each is needed, and a fifth one gives `ζ > 1` (also: a fifth axiom gives the range of the exponent above 1) |
| tools | `AxiomPool/OptionsLemmas` | The pool of axioms: freedom of choice, lemmas |

### Several decisions in a row

The same for games of several rounds.

* **Read first**: `Trees` and `Rounds` first. `GeneralRounds…` states the axioms of one round for games of several rounds; those for one round follow (`onOneRound`).
* Notes: `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `AxiomPool/Trees` | The pool of axioms: several decisions in a row |
| verdicts | `AxiomPool/GeneralRoundsChange` | The pool of axioms without goals: a small change of the chances of a game (states an axiom of ChannelsMixtures for several rounds) |
| verdicts | `AxiomPool/GeneralRoundsChannels` | The pool of axioms without goals: channels in a game of several rounds (states axioms of Channels and ChannelsLoss for several rounds) |
| verdicts | `AxiomPool/GeneralRoundsEnds` | The pool of axioms without goals: a metric that counts complete plays (compares this version with the note's metric on the axioms of GeneralRoundsNumbers) |
| verdicts | `AxiomPool/GeneralRoundsNumbers` | The pool of axioms without goals: numbers of ends and of ways in a game (states axioms of ChannelsNumbers and ChannelsMeaning for several rounds) |
| verdicts | `AxiomPool/GeneralRoundsSplit` | The pool of axioms without goals: split and separate landings in a game (states axioms of ChannelsSplit and ChannelsNumbers for several rounds) |
| verdicts | `AxiomPool/Rewriting` | The pool of axioms: rewriting a game, and symmetric positions |
| verdicts | `AxiomPool/Rounds` | The pool of axioms: several rounds, recursion and horizon |
| verdicts | `AxiomPool/RoundsAfter` | The pool of axioms: one game after another |
| verdicts | `AxiomPool/RoundsBehaviour` | The pool of axioms: how the person would act |
| verdicts | `AxiomPool/RoundsCopies` | The pool of axioms: copies of states, and records of choices |
| verdicts | `AxiomPool/RoundsSeeing` | The pool of axioms: seeing what chance did |
| verdicts | `AxiomPool/RoundsTime` | The pool of axioms: waiting |
| verdicts | `AxiomPool/RoundsTogether` | The pool of axioms: two games at the same time, over several rounds |
| tools | `AxiomPool/GeneralRounds` | The pool of axioms without goals: from one round to several (carries verdicts between one round and several) |
| tools | `AxiomPool/RoundsPlans` | The pool of axioms: plans for several rounds (defines metrics that read goals and options only) |

### Several people, time and chance

Which axioms on equity, on time and on risk hold for which order of aggregation?

* **Read first**: `Orders` states the three orders of aggregation. `GeneralLives`, `GeneralTimes`, `GeneralStretches` and `GeneralStretchLaws` state axioms for every prospect with chance; the ones for sure courses (`Transfers`, `Trades`, `Stretches`, `OverTime`, …) follow. The axioms on births stand under “Births, deaths, and which human lives which life”.
* Notes: `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| version | `AxiomPool/Orders` | The pool of axioms: humans, time and chance, in three orders (definitions: three orders side by side, the note's metric is one of them) |
| link | `AxiomPool/Agree` | When the three orders agree, and two inequalities (two orders agree if their two exponents are equal) |
| link | `AxiomPool/OrdersCompared` | The three orders of adding up, compared (which order gives more power, by the exponents) |
| verdicts | `AxiomPool/AcrossHumans` | Own long-term power, humans who are not concerned, and numbers |
| verdicts | `AxiomPool/AddBits` | A metric that adds up bits (another metric, which fails axioms that hold for all three orders) |
| verdicts | `AxiomPool/Chance` | The pool of axioms: lotteries, fair coins, and first verdicts for the three orders |
| verdicts | `AxiomPool/ChanceFates` | The pool of axioms: common fates, equal worlds, groups side by side |
| verdicts | `AxiomPool/ChanceHumans` | The pool of axioms: chance and several humans |
| verdicts | `AxiomPool/FutureLives` | The pool of axioms: equity for the future, for the orders that begin with lives |
| verdicts | `AxiomPool/FutureRates` | The pool of axioms: the future and own rates of discounting (sure courses of events; with chance: GeneralStretches) |
| verdicts | `AxiomPool/GeneralLives` | The pool of axioms in general: whole lives with chance (four earlier axioms with chance; the earlier ones follow) |
| verdicts | `AxiomPool/GeneralStretchLaws` | The pool of axioms in general: stretches of time by chance (axioms of Stretches and GeneralStretches for random stretches) |
| verdicts | `AxiomPool/GeneralStretches` | The pool of axioms in general: stretches of time and the future, with chance (axioms of Stretches and FutureRates with chance; the earlier ones follow) |
| verdicts | `AxiomPool/GeneralTimes` | The pool of axioms in general: time, with chance (axioms of OverTime and Recursion with chance; the earlier ones follow) |
| verdicts | `AxiomPool/KeepOpen` | The pool of axioms: keeping options open (compares two actions of the robot, for several humans) |
| verdicts | `AxiomPool/LaterLives` | Power now and later, and lives that begin later |
| verdicts | `AxiomPool/OverTime` | The pool of axioms: a common past, and times at which two worlds agree (sure courses of events; with chance: GeneralTimes, GeneralLives) |
| verdicts | `AxiomPool/OwnTrade` | Moving power within one's own life |
| verdicts | `AxiomPool/Recursion` | Axioms on recursion and on a stable ranking over time, for courses of events with chance (states the axioms; the table is proved in RecursionVerdicts) |
| verdicts | `AxiomPool/RecursionVerdicts` | The pool of axioms: courses of events with chance, verdicts (proves the table in Recursion) |
| verdicts | `AxiomPool/Stretches` | The pool of axioms: stretches of time (sure courses of events; with chance: GeneralStretches) |
| verdicts | `AxiomPool/Trades` | Trades: who pays with later power for present power |
| verdicts | `AxiomPool/TradesChance` | Trades where only chance makes a difference (the case that TradesLives leaves open) |
| verdicts | `AxiomPool/TradesLives` | Trades, for the orders that go through the lives |
| verdicts | `AxiomPool/Transfers` | Transfers of power between humans |
| verdicts | `AxiomPool/TransfersLives` | Transfers of own long-term power |
| tools | `AxiomPool/ChanceLemmas` | The pool of axioms: tools for the axioms on chance and time |
| tools | `AxiomPool/Compare` | Tools on the three orders: one human alone, and more power in one situation |
| tools | `AxiomPool/RecursionLemmas` | The pool of axioms: tools for the axioms on courses of events with chance (for Recursion) |
| tools | `AxiomPool/TwoWorlds` | Two small worlds in which the orders can be told apart (the counterexamples of Trades and KeepOpen) |

## Rules of the robot

### Families of rules, from axioms

Which axioms leave a soft rule with penalties for a decline of long-term power or of steerability?

* **Main theorem** `Constrained.severalForm_iff_unique` (`Trial/Rules/SeveralFormIff.lean`): The axioms hold exactly for the rules of the form, each with exactly one choice of its numbers.
* **Read first**: `ConstrainedFamily` (what is read at one state), `SeveralForm` (several constraints at once), `SeveralFormIff` (the theorem); `PlayBounds` goes from one choice to a whole play.
* Notes: `notes/constrained-rules.md`.

| | module | what it holds |
|---|---|---|
| R (3) | `Rules/ConstrainedFamily` | Rules constrained by long-term power: the family, and what is read at one state |
| R (2) | `Rules/PlayBounds` | From one choice to a whole play |
| R (6) | `Rules/SeveralForm` | Several constraints at once: the form of the rule |
| P | `Rules/ConstrainedAxioms` | Candidate axioms on rules constrained by long-term power |
| P | `Rules/ConstrainedFacts` | Facts about the family of rules constrained by long-term power |
| P | `Rules/ConstrainedForm` | The exponential form with a separate shortfall term, at a given reference |
| P | `Rules/ConstrainedFormNames` | That names do not matter follows from the other axioms of the form |
| P | `Rules/ConstrainedGuarantee` | What the constrained rule guarantees for long-term power, at one state |
| P | `Rules/LinearOn` | Linear systems on a finite set of situations |
| P | `Rules/SeveralFormIff` | Several constraints at once: converse, unique numbers, independence |
| P | `Rules/SeveralGuarantee` | Several constraints: how much the rule can lose at one choice |
| version | `Rules/SeveralOrderForm` | The rule whose penalty stays finite near the critical level, characterised (also: none of the three axioms follows from the others) |
| version | `Rules/SeveralPlay` | Several constraints over a whole play (what the rule with several constraints guarantees over a play) |
| version | `Rules/SeveralVersions` | Several constraints near the critical level: what excludes what, and two versions (also: three axioms exclude each other, any two are possible) |
| verdicts | `Rules/SeveralMargin` | Several constraints: how their weights may depend on the margin above the critical level (for each axiom the exact condition on the weights) |
| verdicts | `Rules/SeveralOrder` | Rules for which only the share of the margin that an action leaves counts (for each axiom the exact condition; the characterisation is in SeveralOrderForm) |
| needed | `Rules/ConstrainedFormIndep` | The characterisation of the form as an equivalence, and which axioms it needs (also the characterisation as an equivalence; one constraint, several: SeveralFormIff) |
| needed | `Rules/ConstrainedPriority` | Strict priority of long-term power, continuity, and assistance (priority in three strengths, and which of them exclude continuity) |
| needed | `Rules/ConstrainedShape` | Fourteen axioms on rules constrained by long-term power do not force the exponential form (a claim fails: a rule with d + d² in place of the shortfall d meets the axioms too) |
| needed | `Rules/SeveralPriority` | Several constraints: one strictly before another (strict priority, continuity and an effect of the second constraint exclude each other) |
| needed | `Rules/SeveralRepeat` | No protection for ever without a memory (the condition in SeveralPlay for protection for ever cannot simply be dropped) |
| tools | `Rules/ConstrainedNumbers` | Weight, penalty and net score at high and at low references |

### What long-term power is compared with

A decline from which level: the present one, the one at the start, the greatest that some action leaves?

* `Constrained.step_iff` (`Trial/Rules/RefAxiomsTime.lean`): Theorem (carried references without a unit).
* `Constrained.present_iff` (`Trial/Rules/RefAxiomsTime.lean`): The present level: a carried reference is never below and never above the present level exactly if it is, after any steps, the last level.
* **Read first**: `ReferenceVersions` and `RefAxioms` state versions and axioms; `ReferenceRound` and `ReferenceWhole` use them in one round and in a whole model. `ConstrainedVerdicts…` say which axioms each version of the reference meets; `ConstrainedExist`, `ConstrainedDoor`, `ConstrainedExclusion` and `ConstrainedContinuity` treat the robot’s own long-term power as the reference.
* Notes: `notes/constrained-rules.md`.

| | module | what it holds |
|---|---|---|
| R (3) | `Rules/ReferenceRound` | The choice at a state of a Round model |
| R (1) | `Rules/ReferenceWhole` | Rules at one state, followed in a whole model |
| P | `Rules/ReferenceDecline` | The expected decline of long-term power over a whole play |
| P | `Rules/ReferenceRoundLocal` | The metric at later states does not read the choice at a state |
| P | `Rules/ReferenceVersions` | Versions of the reference of a rule constrained by long-term power |
| P | `Rules/ReferenceWholeInduction` | Backward induction for a rule at one state |
| P | `Rules/ReferenceWholeLP` | The paper's metric in whole models |
| version | `Rules/ConstrainedExist` | The rule whose reference is its own long-term power: a solution exists (also: with a hard constraint there may be no solution) |
| version | `Rules/RefAxiomsDecline` | The total decline with any reference (for every reference; ReferenceDecline has the own version and the soft maximum) |
| version | `Rules/RefAxiomsGroups` | The soft mean as a reference, characterised by groups that keep their size |
| version | `Rules/RefAxiomsImagined` | The present level under a choice for long-term power alone, characterised as a reference |
| version | `Rules/RefAxiomsLevel` | The level that was set earlier, characterised as a reference |
| version | `Rules/RefAxiomsOwn` | The own versions of the reference, characterised (the greatest and the least solution of "reference = present level that results") |
| version | `Rules/RefAxiomsTime` | References that are carried over time, and the start value (also characterises the present level, the highest and the lowest level so far) |
| version | `Rules/RefAxiomsTwoSteps` | The soft maximum as a reference, characterised by a choice in two steps |
| version | `Rules/ReferenceStart` | Versions of the reference that read the long-term power at the start state (two versions: the start value as the reference, or as the scale of the penalty) |
| version | `Rules/ReferenceStartExist` | The versions that read the start state have a solution: one equation for one number (for both versions of ReferenceStart) |
| version | `Rules/ReferenceWholeVersions` | The versions of the reference in whole models (existence for all versions, uniqueness for six) |
| verdicts | `Rules/ConstrainedDecline` | Two more axioms on the constrained rule: lost levels and expected declines |
| verdicts | `Rules/ConstrainedVerdictsFamily` | Verdicts that hold for every version of the reference |
| verdicts | `Rules/ConstrainedVerdictsNo` | Which axioms each version of the reference fails |
| verdicts | `Rules/ConstrainedVerdictsNoFun` | Which axioms the references that are given by a function fail |
| verdicts | `Rules/ConstrainedVerdictsYes` | Which axioms each version of the reference meets (its header has the table of all verdicts) |
| verdicts | `Rules/RefAxiomsFollow` | Axioms that fail for every reference that is the present level under some choice (for a whole class: power only and every true reference belong to it) |
| verdicts | `Rules/RefAxiomsSeparate` | References for two separate choices made at once: which ones add up (states a further axiom, (R26), and says which references meet it) |
| verdicts | `Rules/RefAxiomsVerdicts` | Verdicts on references: soft maximum, soft mean, the level set earlier |
| verdicts | `Rules/RefAxiomsVerdictsOwn` | Verdicts on references: the own versions and power only |
| verdicts | `Rules/ReferenceStartVerdicts` | Verdicts on the start version of the reference in whole models ((K2) to (K5) fail on whole models) |
| needed | `Rules/ConstrainedContinuity` | If the reference is people's true long-term power, the rule cannot be continuous (two axioms exclude each other) |
| needed | `Rules/ConstrainedExclusion` | No reference is both the true long-term power and independent of the robot's choice (axioms that exclude each other) |
| needed | `Rules/RefAxiomsExclusion` | Which axioms on a reference exclude each other |
| needed | `Rules/RefAxiomsGateStays` | The bound on the total decline needs a term for how low the reference lies: an example (a term in the bound of RefAxiomsDecline cannot be left out) |
| needed | `Rules/RefAxiomsGroupsIndep` | The axioms of the soft mean are independent of each other |
| needed | `Rules/RefAxiomsIndep` | The axioms for the own versions and for power only: which are needed |
| needed | `Rules/RefAxiomsSeparateMore` | More references for which separate choices add up ((R26) with (R1) to (R5′) does not single out the soft means) |
| needed | `Rules/RefAxiomsTwoStepsIndep` | The two-step axioms are independent of each other: four examples (RefAxiomsWild joins these four examples with two more) |
| needed | `Rules/RefAxiomsWild` | The axioms that characterise the soft maximum as a reference are independent of each other (for the soft maximum as a reference (RefAxiomsTwoSteps)) |
| needed | `Rules/ReferenceRoundDoorThree` | A reference that is the level that results can have three values, in a model in rounds (the version `own` does not determine the behaviour, in a model with the paper's metric) |
| needed | `Rules/ReferenceStartDoor` | The versions in the whole model of the door (the start version does not determine the behaviour: at least three solutions) |
| example | `Rules/ConstrainedDoor` | An example at a door: the rule that refers to its own long-term power has three solutions (worked numbers: three solutions, so this rule is not determined there) |
| example | `Rules/RefAxiomsGate` | Example model: the robot leaves 1, 3 or 4 places open, with the paper's metric (the model that RefAxiomsGateStays uses) |
| example | `Rules/ReferenceRoundDoor` | The door as a model of the Round domain (the model that ReferenceRoundDoorThree uses) |
| tools | `Rules/ConstrainedCounter` | Counterexamples for rules constrained by long-term power, on two and three actions (the choice points behind the verdicts in ConstrainedVerdictsNo) |
| tools | `Rules/RefAxioms` | Axioms on the reference of a rule constrained by long-term power (states the axioms (R1) to (R20) on references; the files RefAxioms… build on them) |
| tools | `Rules/RefAxiomsForm` | Means of several levels that shift with them: the form (real numbers only; used for the soft mean as a reference) |
| tools | `Rules/RefAxiomsJoin` | Joining two levels: soft maximum, maximum, and their mirror images (the real-number core of the proof in RefAxiomsTwoSteps) |
| tools | `Rules/RefAxiomsMap` | References that read levels only, as functions of the menu and the levels |
| tools | `Rules/RefAxiomsOneMenu` | Groups that keep their size: the reference on one menu (second part of the proof in RefAxiomsGroups) |
| tools | `Rules/RefAxiomsSoftMax` | The soft maximum, the best and the worst action meet the two-step axioms (first part of the proof in RefAxiomsTwoSteps) |
| tools | `Rules/RefAxiomsSoftMean` | The soft mean and the plain mean as references (first part of the proof in RefAxiomsGroups; defines the soft mean for every sharpness) |
| tools | `Rules/ReferenceFacts` | Lemmas on the versions of the reference: names, common shifts, continuity |
| tools | `Rules/ReferenceIdle` | States at which the robot's action has no effect |
| tools | `Rules/ReferenceWholeCont` | Long-term power depends continuously on the whole behaviour |

### The proposed rule, in rounds

Help one principal softly, keep long-term power and steerability, avoid responsibility for certain harms: does exactly one behaviour do so, and what does it guarantee?

* **Main theorem** `Constrained.obeys_exactly_one` (`Trial/Rules/ProposalExists.lean`): Exactly one behaviour follows the proposed rule, if the reference and the level read later choices only.
* **Main theorem** `Constrained.Proposal.Held.play_all` (`Trial/Rules/ProposalBounds.lean`): Everything at once.
* **Read first**: `Proposal` (the rule), `ProposalExists`, `ProposalBounds`. `ProposalHarm`, `ProposalKnown`, `ProposalWorst` and `Proposal…Degree` treat the six readings of the contribution to harm; `ProposalExample…` is one worked example.
* Notes: `notes/proposed-rule.md`.

| | module | what it holds |
|---|---|---|
| R (15) | `Rules/Proposal` | The proposed rule in one finite model |
| R (2) | `Rules/ProposalBounds` | What the proposed rule guarantees: one budget for a whole play |
| R (1) | `Rules/ProposalDegreeAux` | Least likelihoods in the tree of a play |
| R (2) | `Rules/ProposalLocal` | What the quantities of the proposed rule read |
| R (1) | `Rules/ProposalTree` | The play of the proposed rule as a decision tree |
| R (2) | `Rules/ProposalWorstDegree` | The third reading of the contribution to harm is a degree of responsibility |
| R (4) | `Rules/ProposalWorstTree` | The tree of a play in which the humans decide |
| P | `Rules/ProposalBrouwer` | The proposed rule has a solution for every continuous version |
| P | `Rules/ProposalDegreeNodes` | The nodes of the tree of a play |
| P | `Rules/ProposalExists` | A behaviour that follows the proposed rule exists |
| P | `Rules/ProposalHarm` | The contributions to harm, summed over a play |
| P | `Rules/ProposalWorst` | Contributions to harm for the worst that people may do |
| version | `Rules/ProposalBoundsParts` | What each restraint of the proposed rule guarantees (reads the bound of ProposalBounds for each restraint alone) |
| version | `Rules/ProposalKnown` | Contributions to harm by what people may do: with help, by risk, by negligence |
| version | `Rules/ProposalKnownRule` | The proposed rule with any contribution to harm that does not read the policy (holds for five readings of the contribution to harm) |
| version | `Rules/ProposalPick` | The proposed rule with own levels: one more sentence leaves exactly one behaviour |
| link | `Rules/ProposalDegree` | The sum of the contributions to harm is a degree of responsibility (with the library `Responsibility/`, variants 1 to 4) |
| link | `Rules/ProposalKnownDegree` | The contributions with help, by risk and by negligence are degrees of responsibility (with the library `Responsibility/`, variants 1, 3 and 4) |
| link | `Rules/ProposalOneChoice` | A contribution to harm, given the later choices, is the degree of a single decision (with the library `Responsibility/`, variants 1 to 4) |
| link | `Rules/ProposalStrict` | Strict causation and the contributions to harm (with variant 0 of the library `Responsibility/`) |
| link | `Rules/ProposalTreeWF` | The tree of a play is well formed (so the theorems of `Responsibility/` on well-formed trees apply; no file uses it) |
| needed | `Rules/ProposalExampleStrict` | Tea or salad: a risk is not strict causation (the converse of `Proposal.sum_pos_of_strict` (ProposalStrict) fails) |
| needed | `Rules/ProposalExampleTwo` | Tea or salad: the user's formula has two solutions (with the robot's own levels as references the behaviour is not determined) |
| needed | `Rules/ProposalHarmLate` | Contributions to harm, given the robot's later choices: two claims on their sum fail (refutes two claims; both hold for the first reading (`Proposal.harmChance_eq_sum`)) |
| example | `Rules/ProposalExample` | An example for the proposed rule: tea or salad (the model that the files ProposalExample… use) |
| example | `Rules/ProposalExampleChoice` | Tea or salad: the choice probabilities |
| example | `Rules/ProposalExampleColumns` | Tea or salad: the columns for utility, prevention and harm |
| example | `Rules/ProposalExampleKept` | Tea or salad: the bounds of a whole play in numbers (a changed example in which the assumption of ProposalBounds holds) |
| example | `Rules/ProposalExampleOwn` | Tea or salad: the robot's own levels at the start |
| example | `Rules/ProposalExamplePick` | Tea or salad: which of the two solutions is picked |
| example | `Rules/ProposalExampleTable` | Tea or salad: the table of the example |
| tools | `Rules/ProposalCont` | The quantities of the proposed rule depend continuously on the behaviour |
| tools | `Rules/ProposalRange` | The ranges of the quantities of the proposed rule |
| tools | `Rules/ProposalRefs` | Versions of the two references in the proposed rule (defines the versions; ProposalExists and others use them) |

### Several harms, several principals, several overseers

What does the rule become with several harms, principals or overseers, and what does each way to combine them allow?

* `Constrained.sum_iff` (`Trial/Rules/Principals.lean`): The sum rules, by axioms.
* `Constrained.lottery_iff` (`Trial/Rules/Principals.lean`): A rule that reads the probabilities of the single persons' rules only, is a lottery.
* `Constrained.worst_iff` (`Trial/Rules/PrincipalsWorst.lean`): The rules that put the worse off (or the better off) first, by axioms.
* `Constrained.Proposal.conflict_iff` (`Trial/Rules/DamageSeveral.lean`): There is no conflict if and only if one policy avoids as much of every harm as possible: at every state it reaches the least probability of each harm that has a positive strength.
* **Read first**: `ProposalPlus` (further parts of the rule), `Damage`, `Overseers`, `Principals`; the hierarchy versions are in the next topic (`HierPlus`, `HierDamage`, `HierPrincipals`).
* Notes: `notes/proposed-rule.md`.

| | module | what it holds |
|---|---|---|
| version | `Rules/Damage` | What the robot is charged with for a harm: axioms that single out one measure (the charge is the rise of the least expected damage; other axioms give other charges) |
| version | `Rules/DamageRule` | The proposed rule with several harms (bounds and exactly one behaviour, for both ways of charging in DamageSeveral) |
| version | `Rules/DamageSeveral` | Several harms: charged one by one, or together |
| version | `Rules/Losses` | How the losses of several people are charged together (three charges side by side, each characterised by axioms) |
| version | `Rules/Overseers` | The proposed rule with several overseers |
| version | `Rules/OverseersGroup` | Several overseers: one is enough, or together |
| version | `Rules/Principals` | Several principals at one choice: one sum, or a lottery between their own rules (a characterisation of the lottery (`lottery_iff`)) |
| version | `Rules/PrincipalsRule` | The proposed rule with several principals |
| version | `Rules/PrincipalsWorst` | Several principals at one choice: the worst off first |
| verdicts | `Rules/PrincipalsSay` | Several principals at one choice: what exaggerating gains, and what everybody is assured of (for the two rules of Principals) |
| example | `Rules/DamageExample` | A dilemma: two harms, and at one state one of them must happen (shows that the two ways of charging in DamageSeveral can lead to different behaviour) |
| example | `Rules/OverseersExample` | Two overseers and a switch: what each version of the rule notices |
| tools | `Rules/ProposalPlus` | The proposed rule with further parts (one further cost in the score; used for several overseers and several principals) |
| tools | `Rules/Solo` | Small plays in which the robot alone decides (used by DamageExample) |

### The rules on hierarchies of models

The note's rule and the proposed rule on a hierarchy of models: does exactly one policy fit its own consequences, and what does it guarantee?

* **Main theorem** `OpenHier.consistent_exactly_one` (`Trial/Rules/HierRule.lean`): Exactly one policy is consistent with the note's rule on a hierarchy of models.
* **Main theorem** `HierProposal.obeys_exactly_one` (`Trial/Rules/HierProposal.lean`): Exactly one policy obeys the proposed rule on a hierarchy of models, if the reference and the cap read later choices only.
* **Main theorem** `HierProposal.play_all` (`Trial/Rules/HierPlay.lean`): One budget for a whole play on a hierarchy of models.
* **Main theorem** `OpenHier.worst_degree` (`Trial/Rules/HierDegree.lean`): Variant 2, minimax likelihood: at every node of the tree the sum of the contributions by what the robot can still promise, over its choices on the way, is the backward degree of responsibility of the robot for the harm in variant 2 of the library.
* **Read first**: `HierBack` (values computed backwards), `HierRule` (the note's rule), `HierProposal` (the proposed rule), `HierPlay` (a whole play), `HierDegree` (degrees of responsibility). `HierRounds` reads a hierarchy as a model in rounds, so results on rounds can be used.
* Notes: `notes/proposed-rule.md`, `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (3) | `Rules/HierBack` | Values that are computed backwards on a hierarchy of models |
| R (2) | `Rules/HierDegree` | Contributions to harm on a hierarchy of models are degrees of responsibility |
| R (5) | `Rules/HierOwn` | Limits set by the robot's own present level, on a hierarchy of models |
| R (3) | `Rules/HierPeople` | Plays on a hierarchy of models in which the humans may do several things |
| R (5) | `Rules/HierPlay` | What the proposed rule guarantees over a whole play on a hierarchy of models |
| R (18) | `Rules/HierProposal` | The proposed rule of the robot on a hierarchy of models |
| R (9) | `Rules/HierRounds` | A hierarchy of models as a model in rounds |
| R (7) | `Rules/HierRule` | The robot's rule on a hierarchy of models: exactly one policy fits its own consequences |
| R (3) | `Rules/HierWorst` | What a robot can guarantee on a hierarchy of models, whatever the humans do |
| R (3) | `Rules/StepRule` | Soft rules that are computed state by state, on any set of states |
| version | `Rules/HierDamage` | Several harms, on a hierarchy of models (in rounds: DamageSeveral and DamageRule) |
| version | `Rules/HierPlus` | The proposed rule with further parts, on a hierarchy of models (in rounds: ProposalPlus and Overseers) |
| version | `Rules/HierPrincipals` | The proposed rule with several principals, on a hierarchy of models (in rounds: PrincipalsRule) |
| version | `Rules/HierSum` | The avoidable part of the chance of harm, on a hierarchy of models (in rounds: `Proposal.harmChance_eq_sum`) |
| version | `Rules/HierWorstRule` | The proposed rule on hierarchies of models, with contributions to harm by what people may do (in rounds: ProposalWorst, ProposalKnown and ProposalKnownRule) |
| needed | `Rules/HierExample` | The robot's rules on a hierarchy of models: an example with two models (a variant of the note's rule has exactly three solutions here; also: the hypotheses can be met) |
| example | `Rules/HierPlayExample` | The bound over a whole play: the hypotheses can be met (the hypotheses of `HierProposal.play_all` can be met) |

### The note's rule where situations recur

Does some behaviour fit its own consequences where a play may never end, and is it the only one?

* **Main theorem** `OpenHier.steady_exists` (`Trial/Rules/EndlessRuleExists.lean`): Where situations recur, some policy is consistent with the note's rule.
* **Read first**: `EndlessRule`, `EndlessRuleExists`, `EndlessRuleOne` (when there is exactly one), `EndlessRuleThree` (when there may be three).
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (10) | `Rules/EndlessRule` | The note's rule where situations recur |
| P | `Rules/EndlessRuleCont` | The numbers of the metric depend continuously on the robot's policy, where situations recur |
| P | `Rules/EndlessRuleExists` | Where situations recur, some policy is consistent with the note's rule |
| version | `Rules/EndlessRuleCut` | The note's rule for plays that are cut off later and later |
| version | `Rules/EndlessRuleOne` | Where situations recur: exactly one consistent policy if `β ≤ η` and the robot has no hand in power |
| link | `Rules/EndlessRuleEnds` | Where plays end, the rule for recurring situations is the rule that is known already |
| needed | `Rules/EndlessRuleExample` | Where situations recur, three policies may be consistent with the note's rule (exactly three; EndlessRuleThree has three for every `β > η`, not that there are no more) |
| needed | `Rules/EndlessRuleHelp` | Where situations recur: power that feeds on itself, three consistent policies with `β = η` (a condition of EndlessRuleOne cannot be left out) |
| needed | `Rules/EndlessRuleSwing` | Plays that are cut off later and later need not have a limit (although exactly one policy is consistent in the example) |
| needed | `Rules/EndlessRuleThree` | Where situations recur: for every `β > η` there may be three consistent policies (the condition `β ≤ η` of EndlessRuleOne cannot be weakened) |
| example | `Rules/EndlessRuleExampleCut` | Which consistent policy the plays that are cut off lead to |
| tools | `Rules/EndlessRoom` | A room that the robot may leave: the smallest play in which a situation recurs (the smallest play in which a situation recurs; four examples use it) |

### Aspirations instead of maximisation

Can a robot meet an aspiration, a set of acceptable values, without maximising anything?

* **Main theorem** `Aspiration.guarantee` (`Trial/Aspiration/RuleGuarantee.lean`): the guarantee (plan Section 5.11, test case 2): if the aspiration meets the feasibility set at `x₀`, some history-dependent policy on the menu of the free movers has its value at `x₀` in the aspiration.
* **Main theorem** `Aspiration.exists_rule_of_sourceDetermined` (`Trial/Aspiration/RuleRepair.lean`): the repair of the intended claim (`ExistsPropagatingRule` with `SourceDetermined G`): if the pre-event state of a move determines its source, there is one rule on the menus, with aspiration sets as labels, that propagates every non-empty aspiration inside a self-supporting family of convex sets, ….
* **Read first**: `Rule`, `RuleGuarantee`; `SetValued` for several goals at once.
* Notes: `notes/aspiration.md`.

| | module | what it holds |
|---|---|---|
| R (10) | `Aspiration/Rule` | The aspiration rule as a decision rule with memory |
| R (3) | `Aspiration/RulePropagates` | A rule that propagates its aspirations inside a family |
| R (9) | `Aspiration/SetValued` | The set-valued recursion with explicit stages |
| R (1) | `Aspiration/Sets` | Sums of sets, and a set-valued staged operator |
| P | `Aspiration/RuleGuarantee` | The guarantee of the aspiration rule |
| P | `Aspiration/RuleRepair` | Repairs of the claim that a propagating rule exists |
| P | `Aspiration/SetValuedSplit` | The splits of an aspiration exist |
| version | `Aspiration/RuleExists` | A rule whose labels code the history reaches every aspiration that can be reached (says less than was intended; RuleRepair has the intended claim, with one more hypothesis) |
| version | `Aspiration/SetValuedLemma1` | Lemma 1 of the aspiration paper: feasible values are mixtures of those of pure policies |
| link | `Mind/SatisficeMacro` | When an aspiration that is feasible in a coarse model is feasible in the fine one (about aspirations (namespace Aspiration), not about active inference) |
| needed | `Aspiration/RuleCounter` | The claim that a propagating aspiration rule exists fails: a coin whose toss is hidden (refutes the claim `ExistsPropagatingRule` of RulePropagates; RuleRepair repairs it) |
| needed | `Aspiration/SetValuedCounter` | The two hypotheses of Lemma 1 of the aspiration paper are needed |
| tools | `Aspiration/SetValuedJoint` | One state policy for a joint feasible point (second part of the proof in SetValuedLemma1) |
| tools | `Aspiration/SetValuedMarkov` | The value of a state policy, and pure state policies (first part of the proof in SetValuedLemma1) |

### Decision rules, and policy models of AI players

Which axioms force the power law or the exponential rule, and which policy does the evaluation expect of an AI player?

* `luceForm_iff` (`Trial/Power/DecisionForms.lean`): (T1): with at least three actions, the rules that meet (D2), (D3) and (D4) on admissible data are exactly the Luce rules with positive weights.
* `certEquiv_metric_iff` (`Trial/Power/CertEquivConsistent.lean`): The metric at a random successor: on the rescaled scale the long-term power is itself a certainty equivalent, `L(s) = −(1/κ) log₂ E 2^(−κ T)` with `κ = ηρ` and `T` the power of the trajectory from `s` on, for every `ρ` (`notes/normalisation.md`, Section 2.2).
* **Read first**: `DecisionAxioms`, `DecisionForms`, `PolicyModel`; `CertEquiv` for rules that read laws of long-term power.
* Notes: `notes/phase-b-decision-rules.md`, `notes/phase-b-policy-model.md`, `notes/phase-b-certainty-equivalents.md`, `notes/robot-policy-bases.md`.

| | module | what it holds |
|---|---|---|
| R (8) | `Power/DecisionAxioms` | Candidate axioms on decision rules |
| R (1) | `Power/DecisionForms` | The Luce forms of a decision rule, and Luce's theorem |
| R (2) | `Power/PolicyModel` | Decision rules, tie rules and policy models of the AI players |
| P | `Power/CertEquiv` | Certainty equivalents of laws of `L` |
| P | `Power/DecisionFormsCost` | Which axioms force the power law and the exponential rule |
| P | `Power/DecisionVerdictsLaw` | The forms (a), (b), (c) of question B2 against the axioms |
| version | `Power/AdversaryPlayers` | The worst case over whom? Two versions of the adversarial basis (over all players, or over the AI players only; an example shows that they differ) |
| version | `Power/CertEquivConsistent` | Which certainty equivalent agrees with the long-term power metric |
| version | `Power/CertEquivRule` | Decision rules that read laws of `L` through a certainty equivalent |
| version | `Power/DecisionFormsClosed` | Decision rules that may give an action the probability 0 (the characterisations of DecisionFormsCost without positive probabilities) |
| version | `Power/DecisionFormsLaw` | Three forms of the robot's policy, as rules that read laws of long-term power |
| version | `Power/PolicyModelBinding` | Binding later choices gains nothing (if power is evaluated under models that read capability only) |
| version | `Power/PolicyModelChange` | The change to a harmful policy, with a probability per unit of time (the change is an index of the capability; in PolicyModelSwitch the state shows it) |
| version | `Power/PolicyModelChangeBinding` | Binding gains nothing if the policy may turn harmful; the adversary is the worst change (the theorem of PolicyModelBinding with a change at a rate per unit of time) |
| version | `Power/PolicyModelCommitForm` | Commitments as a component of the state |
| version | `Power/PolicyModelRoundSwitchEvil` | The change to an adversary on the Round domain |
| version | `Power/PolicyModelSwitch` | The policy model that might turn harmful: the switching basis (defines the switching policy and the adversary of an aim) |
| version | `Power/PolicyModelVolume` | The tie rule by action volume, and the limit of soft rules |
| link | `Power/PolicyModelFlagForm` | A possible change to a harmful policy: two ways to write it down agree (the change as an index of the capability, or as a component of the state) |
| link | `Power/PolicyModelRoundSwitch` | The switch flag of the Round domain and of event game forms (agrees if the change is drawn once per round, not if at every move) |
| link | `Power/PolicyModelRoundSwitchLevels` | The EMPO paper's metric if the policy may turn harmful: two ways to compute it agree |
| link | `Power/PolicyModelRoundSwitchValues` | The values of the switching basis on the Round domain (between the joint backward induction and the Round domain) |
| verdicts | `Power/DecisionVerdicts` | Which decision rule meets which axioms |
| needed | `Power/DecisionVerdictsTwo` | The characterisations fail for two actions (DecisionForms and DecisionFormsCost need at least three actions) |
| needed | `Power/PolicyModelRoundSwitchPath` | Long-term power if the policy may turn harmful: the change is not on the path (refutes three claims) |
| needed | `Power/PolicyModelTree1` | Binding later choices can gain if power is evaluated under the actual policy: an example (a condition of `bindingGainsNothing` (PolicyModelBinding) cannot be left out) |
| needed | `Power/PolicyModelTree1Change` | Binding later choices can gain if the policy may turn harmful: an example (a condition of `bindingGainsNothing_change` cannot be left out) |
| needed | `Power/PolicyModelTree1Commit` | A commitment can gain if power is evaluated against an adversary: an example |
| tools | `Power/PolicyModelChangeLaws` | Capability before and after a change to a harmful policy: two first facts |
| tools | `Power/PolicyModelJoint` | The joint backward induction under two policy models |
| tools | `Power/PolicyModelRoundSwitchData` | The data of the switching basis on the Round domain |
| tools | `Power/PolicyModelRoundSwitchRounds` | The switching basis on the Round domain, round by round |
| covered | `Power/PolicyModelCommit` | Commitments: restricted availability gains nothing (contained in `SafeAgents.bindingGainsNothing`; PolicyModelCommit; PolicyModelBinding; two files use its definition `ofRuleOn`) |

## The axioms of the EMPO paper

### The objects that the axioms speak of

Which data does a metric read, and on which domain?

* **Read first**: Most of these definitions are in the library now; what is left here are tests of their shape and helpers.
* Notes: `notes/model-design.md`, `notes/what-belongs-where.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Basics` | Definitions that several topics share |
| R (7) | `Models/Inputs` | What an evaluation takes beside the model |
| link | `GameTheoryBridge` | An event game form as a stochastic game of the library GameTheory |
| needed | `Power/Bases` | The least capability state by state is not a lower bound for every policy: an example (the definitions are in `SafeAgents/Power/Axioms/Bases.lean`, the repair in BasesMin.lean) |
| needed | `Power/Operations` | Operations on models: two claims on the product of two models that fail (the definitions are in `SafeAgents/Models/Domains/Operations.lean`) |
| needed | `Power/OperationsProdCounter` | Two models side by side are not independent over a semiring that is not commutative (the example behind `IsRound.not_prodNextWaypointAt` in Operations) |
| example | `Models/Discount` | Examples for the weight that a metric gives to a waiting time (the definitions are in `SafeAgents/Models/Discount.lean`) |
| example | `Models/GoalExamples` | A goal about goals, and the special goal types |
| example | `Power/Round` | Examples for models in rounds: their moves one by one give the same law of the next state (the definitions are in `SafeAgents/Models/Round.lean`) |
| example | `Power/Shape` | Tests that metrics can be written as recursions on event game forms (tests, not metrics; Examples/Design uses its joint recursion) |
| tools | `Power/Data` | Helpers on distributions and policies, and the record of the toy model (Levels/Entity uses its helpers on policies) |

### What holds, what fails, what repairs it

Do the paper's axioms leave its metrics, level by level?

* **Main theorem** `firstTheoremGAC_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level C, Round domain: `firstTheoremGAC` without a named hypothesis.
* **Main theorem** `firstTheoremIPRound_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level I, Round domain: `firstTheoremIPRound` without a named hypothesis.
* **Main theorem** `firstTheoremPRoundSum_uncond` (`SafeAgents/Power/Axioms/UncondQ3.lean`): `firstTheoremPRoundSum` (Round domain, many humans) without Q3.
* **Main theorem** `firstTheoremTRoundSC` (`SafeAgents/Power/Axioms/FirstTSC.lean`): `FirstTheoremTRoundSC` holds (proved in Lean): `firstTheoremIPRound` gives `IPLogForm`, `firstTheoremPRoundSum` gives `PPLogSumForm`, and `firstTSC_forms` gives the forms.
* **Main theorem** `firstTheoremLRoundSC` (`SafeAgents/Power/Axioms/FirstLRound.lean`): `FirstTheoremLRoundSC`, proved: `firstTheoremLRoundSC_of_TRoundSC` applied to `firstTheoremTRoundSC`.
* **Read first**: The first theorems are proved in the library. Here are the claims that turned out false, with their counter-models, and the paper's own formulas (`Axioms/Paper`).
* Notes: `notes/power-axiomatics.md`, `notes/phase-a-gac-ip.md`, `notes/phase-a-ip-findings.md`, `notes/phase-a-ptl-findings.md`, `notes/phase-b-embedding.md`, `notes/phase-b-ip-lp.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Power/Axioms/Paper` | The formulas of the EMPO paper as abstract objects, and two counter-models |
| P | `Power/Axioms/PaperC` | The EMPO paper's capability satisfies (C1a) to (C6a) on the Round domain |
| version | `Power/Axioms/FirstIP34E` | The EMPO paper's formula (2) for individual power follows from corrected axioms (for the paper's capability; proves the last claim of FirstTheorems) |
| version | `Power/Axioms/FirstIPVerdictZFaithful` | Individual power on general models, composed only where the product is faithful: claims (states the axioms and the claim; the proof is in FirstIPVerdictZMain) |
| version | `Power/Axioms/FirstIPVerdictZMain` | The EMPO paper's formula (2) for individual power on general models, from axioms |
| version | `Power/IPPointwiseGen` | Individual power, pointwise, for any goal set |
| version | `Power/IPPointwiseRound` | Individual power on models in rounds is not negative where every state lies in a goal (pointwise, used by no file; `SafeAgents.firstP_ip_nonneg` has it from the capability axioms) |
| version | `Power/PaperResultsCor1` | A loss of one person's power is not made up by gains of a few others, at any initial level |
| link | `Power/Embedding` | The EMPO paper's acyclic models are the models in rounds, and its capability is ours there |
| link | `Power/EmbeddingOcc` | Long-term power as a sum over time and as a sum over events differ only by a factor (over any ordered field; SafeAgents/Power/EmbeddingOcc.lean has the real numbers) |
| verdicts | `Power/Axioms/Findings` | Which axioms the EMPO paper's metrics meet and which they fail, level by level |
| verdicts | `Power/Axioms/FirstIPVerdictZSat` | Formula (2) for individual power meets the axioms that single it out on general models (so the theorem of FirstIPVerdictZMain is not empty) |
| verdicts | `Power/Axioms/FirstLNecPaper` | The EMPO paper's metrics meet the axioms that leave the form of long-term power open (so `firstL_forms_not_selected` is not empty) |
| verdicts | `Power/Axioms/PaperP` | Which axioms present power of the form −log₂ ∑ f(individual power) meets |
| verdicts | `Power/Axioms/PaperT8b` | At the end of two games of equal length the EMPO paper's long-term power adds (a corollary of `PaperTLTerminal` in Findings) |
| verdicts | `Power/Axioms/SumForm` | Which axioms individual power of the form log₂ ∑ φ(capability) meets |
| verdicts | `Power/LimitI` | How far the EMPO paper's individual power misses the composition axiom |
| verdicts | `Power/LimitPTL` | How far the EMPO paper's present and long-term power miss the composition axioms |
| verdicts | `Power/RoundCopy` | The EMPO paper's formulas do not change if the state also counts the rounds (the axiom is `AxiomRoundCopy` in `SafeAgents/Power/Axioms/RoundCopy.lean`) |
| verdicts | `Power/Z2MatchGenMore` | On general models, formula (2) meets the weaker composition axiom of present power |
| needed | `Power/Axioms/Counters` | Three counterexamples to claims on the form of individual power |
| needed | `Power/Axioms/FirstIPVerdict` | The EMPO paper's Proposition 2 on individual power fails as stated: the counterexamples (under hypotheses that are theorems now; FirstIPVerdictUncond drops them and uses this file) |
| needed | `Power/Axioms/FirstIPVerdictUncond` | The EMPO paper's Proposition 2 on individual power fails as stated, and so does one repair (the final form of the verdicts of FirstIPVerdict) |
| needed | `Power/Axioms/FirstIPVerdictZCap` | Without laws for the policies assumed of the humans a capability can be any number |
| needed | `Power/Axioms/FirstIPVerdictZEmpty` | Two claims on individual power on general models are empty: nothing meets their axioms (`FirstTheoremIPZFaithful` is the repair with content) |
| needed | `Power/Axioms/FirstIPVerdictZSub` | Two conditions on faithful pairs of models cannot be left out |
| needed | `Power/Axioms/FirstIPVerdictZWait` | The delay axiom for individual power may be asked only for relevant humans |
| needed | `Power/Axioms/FirstPRound` | A claim that singles out the mean form of present power on models in rounds is false (the repair is `FirstTheoremPRoundMeanNonneg` in SafeAgents/Power/Axioms/FirstPRoundMean.lean) |
| needed | `Power/Axioms/FirstPRoundPaper` | The false claim on the mean form of present power, refuted with the EMPO paper's metrics (its two hypotheses are theorems now, so the claim is false outright; uses FirstPRound) |
| needed | `Power/Axioms/FirstTRound` | A claim that singles out the form of trajectory power on models in rounds is false (the repair is `FirstTheoremTRoundSC` in SafeAgents/Power/Axioms/FirstTSC.lean) |
| needed | `Power/PaperResultsMenuNearest` | The optimal size of a menu is not always the nearest integer to the peak |
| needed | `Power/Z2MatchGen` | On general models, formula (2) fails the composition axioms asked for all pairs (also defines the weaker axiom that Z2MatchGenMore studies) |
| tools | `Power/Axioms/FirstIPVerdictZGadget` | The model used in the proof of formula (2) for individual power on general models (used in FirstIPVerdictZProof) |
| tools | `Power/Axioms/FirstIPVerdictZProof` | First part of the proof of formula (2) for individual power on general models (used in FirstIPVerdictZMain) |
| tools | `Power/Axioms/FirstIPVerdictZRec` | General models in which the records of the humans obey their laws, and an empty claim (its domain is used further; its claim is empty, the later form is `FirstTheoremIPZFaithful`) |
| tools | `Power/Axioms/FirstTheorems` | Three statements of the EMPO paper's Proposition 2 on individual power (states three claims: two refuted in FirstIPVerdictUncond, one proved in FirstIP34E) |
| tools | `Power/Axioms/Parallel` | Composition axioms on general models, and two claims on individual power that are empty (its two claims hold emptily; the later form is `FirstTheoremIPZFaithful`) |
| tools | `Power/IPPointwise` | Individual power at a state as a function of the goal-attainment capabilities there |
| tools | `Power/IPPointwiseLog` | Individual power of a goal set over the reals, as a relation (used by TrajCountPower) |
| covered | `Power/LPBellman` | The EMPO paper's equation (7), a Bellman equation, for its own long-term power (contained in `SafeAgents.RoundModel.lpBellman_paper_signed`; its last theorem is the one named; its definitions `longCost` and `actionCost` are used further) |

### Moves that take time: the SemiMarkov and the Tick domain

The same where moves have durations.

* **Main theorem** `smFirstTheoremGACEnd_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level C, SemiMarkov domain: `smFirstTheoremGACEnd` without a named hypothesis.
* **Main theorem** `smFirstTheoremIPC01` (`SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`): The first theorem of the level I with (C01) [proved]: `smFirstTheoremIPC01Static` with the static multiples `smStaticMultiples` of the level C.
* **Main theorem** `smFirstTheoremPSum_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level P, SemiMarkov domain: `smFirstTheoremPSum` without a named hypothesis.
* **Main theorem** `smFirstTheoremTEv_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level T, SemiMarkov domain: `smFirstTheoremTEv` without a named hypothesis.
* **Main theorem** `smFirstTheoremLEv_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level L, SemiMarkov domain: `smFirstTheoremLEv` without a named hypothesis.
* **Read first**: The two domains are in the library (`SafeAgents/Models/Domains/SemiMarkovModel.lean`, `TickModel.lean`). Here: `SMLevels`; `SMSplit…` and `SMInst…` treat ways to split a wait.
* Notes: `notes/semi-markov-domain.md`, `notes/tick-domain.md`, `notes/phase-a-g-semimarkov.md`.

| | module | what it holds |
|---|---|---|
| version | `Power/LevelCEnd` | Claims on models with durations, with each step read at the end of the event (states the empty claims of LevelCSelection, TickReadings, SemiMarkovReadings anew) |
| version | `Power/P5aExpClaims` | If scaling all capabilities keeps the order of present power, its sum is of exponentials |
| version | `Power/SMSplitGoalVerdict` | Splitting a wait with the goals kept: the repaired claims hold (proves the claims of SMSplitGoalUnit) |
| version | `Power/Z2Match` | Composition axioms asked only where the capabilities multiply: statements (states the claims; Z2MatchProof decides them) |
| version | `Power/Z2MatchEnd` | Individual and present power from axioms, composed only where capabilities multiply (eight claims, six proved here; the others in Z2MatchEndMean and Z2MatchEndNot) |
| version | `Power/Z2MatchEndMean` | With whole time steps, formula (2) for individual power forces the capability's power form |
| version | `Power/Z2MatchEndRescale` | With whole time steps, formula (2) holds for a rescaled capability |
| version | `Power/Z2MatchProof` | Individual and present power composed only where capabilities multiply: the proofs (proves the claims of Z2Match; two of them fail without a sign condition) |
| verdicts | `Power/LevelCSelection` | Candidate axioms for the form of a capability on models with durations, with verdicts (its 25 claims on the form hold emptily; LevelCEnd states them anew, steps read at the event's end) |
| needed | `Power/I6nI2aNot` | Two claims that a pair of axioms of individual power exclude each other are false |
| needed | `Power/SMCounter` | On models with durations a claim on weighted present power fails: the counterexample (SMCounterP4 completes the disproof) |
| needed | `Power/SMCounterP4` | A claim on the form of weighted present power on models with durations is false (the final form of the verdict of SMCounter; its hypotheses are theorems now) |
| needed | `Power/SMCounterWF` | A stronger variant of the false claim on weighted present power is false too (also follows from SMCounterP4: this variant implies the claim that is false there) |
| needed | `Power/SMFirstIP` | Two claims on the form of individual power on models with durations are false (the repairs `SMFirstTheoremIPSepC01`, `SMFirstTheoremIPC01` are proved in the core library) |
| needed | `Power/SMFirstTEv` | A claim on which sequences of present power a model with durations can realise is false (the first two of its three theorems are proved without the hypothesis in SMFirstTEvClaim) |
| needed | `Power/SMInstClaims` | Two claims on trajectory power read at every instant are false |
| needed | `Power/SMInstTCoupledEx` | Splitting a wait: one coupling of the goals leaves no path of power, another gives one |
| needed | `Power/SMSplitGoal` | Splitting a wait with the humans' goals kept: definitions, and two claims that are false (defines the splits that the other SMSplitGoal files use; SMSplitGoalVerdict has the repairs) |
| needed | `Power/Z2Empty` | Four claims on a component that is decided at once are empty: nothing meets their axioms |
| needed | `Power/Z2EmptyEnd` | Eight more claims on a component that is decided at once are empty |
| needed | `Power/Z2MatchEndNot` | With whole time steps one claim on formula (2) fails: a capability without the power form |
| needed | `Power/Z2MatchEndStrict` | The composition axiom asked only where capabilities multiply is strictly weaker |
| example | `Power/SemiMarkovExamples` | Examples of the SemiMarkov domain |
| example | `Power/TickExamples` | Examples of the Tick domain |
| example | `Power/Z2MatchEndModel` | The axioms of the claims in Z2MatchEnd can be met together (so the claims of Z2MatchEnd are not empty) |
| example | `Power/Z2MatchModel` | The axioms of the claims in Z2Match can be met together (so the claims of Z2Match are not empty) |
| tools | `Power/SMInstTCoupled` | Splitting a wait while the humans' goals stay coupled: the possible definitions compared (SMInstTCoupledEx has the results on them) |
| tools | `Power/SMLevels` | Three claims on the forms of individual and present power on models with durations (states three claims, all false (SMFirstIP, SMCounterP4); their repairs are in the core library) |
| tools | `Power/SMSplitGoalCover` | Splitting a wait with the goals kept: the repaired claims follow from weak coverage (used in SMSplitGoalVerdict) |
| tools | `Power/SMSplitGoalGac` | Splitting a wait with the goals kept: capabilities stay the same, so weak coverage holds (used in SMSplitGoalVerdict) |
| tools | `Power/SMSplitGoalSit` | Splitting a wait with the goals kept: the split model and its laws |
| tools | `Power/SMSplitGoalUnit` | Splitting a wait with the goals kept: the repaired claims side by side (states the repaired claims; the proofs are in SMSplitGoalVerdict) |
| tools | `Power/SemiMarkovReadings` | The EMPO paper's formulas and five claims on axioms of power, on models with durations (its five claims are decided in LevelCEnd, I6nI2aNot, P5aExpClaims and Z2Empty) |
| tools | `Power/TickReadings` | Five claims on axioms of capability, individual and present power, with whole time steps (its five claims are decided in LevelCEnd, I6nI2aNot, P5aExpClaims and Z2Empty) |
| tools | `Power/Z2MatchEndMap` | A capability changed by a function: what carries over |

### Goals as trajectories: which count of possibilities

If a goal is a course of events, which weighted count of courses do the axioms leave?

* **Main theorem** `firstTheoremCountTree` (`SafeAgents/Power/Axioms/CountTreeFirst.lean`): `FirstTheoremCountTree` holds: with `countG_form` the realised rule (`countRecAt_rule`) is the local rule of `V_θ` (`n2CountTheta_localRule`), and the two counts agree by induction on the rank.
* **Main theorem** `firstTheoremCountGraph` (`SafeAgents/Power/Axioms/CountGraph.lean`): `FirstTheoremCountGraph` holds: on 𝒟₀ the count is `V_θ` (`firstTheoremCountTree`); at a state of a graph, by induction on the rank, the pairs are those of `V_θ`, every such multiset is realised on 𝒟₀ (`countReal_gen`; a lone successor has the aim probability 1, `RoundModel.aimProb_only`), and ….
* **Main theorem** `firstTheoremCountKinds` (`Trial/Power/CountKindThm.lean`): `FirstTheoremCountKinds` holds: `firstTheoremCountKindRule` gives a discount and an exponent for each kind, and `kind_one_exponent` makes the exponents agree.
* **Read first**: `TrajCount` (the count), `TrajCountAxioms`, `CountKind…` (events of several kinds), `CountInfo…` (partial observability).
* Notes: `notes/phase-b-trajectory-count.md`, `notes/goals.md`.

| | module | what it holds |
|---|---|---|
| R (6) | `Power/CountKind` | Events of different kinds, 2: a rule for each kind of event |
| R (2) | `Power/CountKindExp` | Events of different kinds, 3: (C1) forces one exponent for all kinds |
| R (1) | `Power/CountKindThm` | Events of different kinds, 4: the characterisation |
| P | `Power/CountInfoB4` | Question B4: REC leaves no choice of the events of a trajectory goal |
| version | `Power/CountAct` | Which weight of an action does its split into copies force? |
| version | `Power/CountActModel` | The count with weights on actions at one state, and aims when several robots act (trees are in CountActTree; the aim probability with several robots stands only here) |
| version | `Power/CountActTree` | The count with weights on actions, on trees |
| version | `Power/CountInfo` | The count under partial observation, with world states as the events of a goal (beside the reading with observed states in CountInfoObs) |
| version | `Power/CountInfoBlind` | Observed states as events: the recursion axiom alone gives the paths of world states (gives the recursion; the count that solves it is in CountInfoCell) |
| version | `Power/CountInfoC1` | Observed states as events: which count depends on their probabilities alone? |
| version | `Power/CountInfoCell` | Observed states as events: the one count that the recursion axiom selects |
| version | `Power/CountInfoObs` | The count under partial observation, with observed states as the events of a goal (beside the reading with world states in CountInfo) |
| version | `Power/CountKindRobots` | Several robots that act at once count as one robot with joint actions (count theorem = firstTheoremCountGraphN2 with joint actions; only lemma isPolicy_robots is new) |
| version | `Power/CountRand` | The count where a move takes a random time: two rules, each from its own axiom (two rules side by side: chance over the wait, or the capability of the wait) |
| version | `Power/CountRandCap` | A move of random time: the axiom read through the mean discount of the count (gives the same rule as the axiom on chance in CountRand) |
| version | `Power/CountSMFirst` | The count on models with durations: the split of a wait forces the discount (gives the two functions of the wait; CountSMUnique adds that the count is the only one) |
| version | `Power/CountSMUnique` | The count on models with durations: the axioms leave one count |
| link | `Power/CountActLink` | Splitting an action anywhere in a tree keeps the count; the link to models in rounds (the split at any depth of a tree; unit weights give the count of the Round domain) |
| link | `Power/TrajCountAgree` | The weighted count of trajectories is the sum over the goals, for a natural exponent (recursion against integral over goals; natural exponent, any contribution function) |
| link | `Power/TrajCountListed` | Three definitions of the count over a list of goals agree |
| link | `Power/TrajCountPower` | The weighted trajectory count and individual power, `2^(I_h) = V_h` |
| link | `Power/TrajCountReal` | The weighted count of trajectories is the sum over the goals, for any real exponent (from TrajCountAgree, for the contribution with a real exponent) |
| link | `Power/TrajCountRound` | The weighted trajectory count is the weighted count of the Round domain |
| link | `Power/TrajCountRoundPower` | The count of the Round domain realises the weighted trajectory count |
| link | `Power/TrajCountTree` | The weighted trajectory count on a tree is the count of the state goals |
| verdicts | `Power/CountInfoBelief` | Observed states as events: the recursion of the count on beliefs about the hidden state |
| verdicts | `Power/CountInfoLinear` | Observed states as events: for exponent 1 the count meets the recursion axiom (together with CountInfoRec: exactly for exponent 1) |
| verdicts | `Power/CountKindSplitCount` | When the count with durations does not see that a round has two sub-rounds |
| verdicts | `Power/CountRandSplit` | A move of random time: both rules let a wait be split into two waits (so this axiom does not decide between the two rules) |
| verdicts | `Power/CountSMReadings` | The count on models with durations: which of two counts meets the axioms |
| verdicts | `Power/TrajCountAxioms` | The axioms of the EMPO paper for the weighted trajectory count (mostly TrajCountGoalAxioms applied to trajectory goals; the scaling of capabilities stands only here) |
| verdicts | `Power/TrajCountGoalAxioms` | The axioms of the EMPO paper for a goal set with volumes |
| needed | `Power/CountInfoRec` | Observed states as events: two axioms on the count agree only for exponent 1 (no count meets both axioms for another exponent) |
| needed | `Power/TrajCountAxiomsNot` | Axioms of the EMPO paper that the weighted trajectory count does not satisfy |
| example | `Power/TrajCountTreeModel` | The hypotheses of the tree theorems hold on the trees of the Round domain (a check that the hypotheses of the tree theorems can hold together) |
| tools | `Power/CountInfoChain` | Chain models with a map from states to observations |
| tools | `Power/CountInfoFork` | Two ways to observe the same fork, the models of a counterexample (the models of the proof in CountInfoRec) |
| tools | `Power/CountInfoPaths` | Sequences of goals as paths of the graph (for CountInfoC1) |
| tools | `Power/CountInfoTree` | The tree of all sequences of labels (for CountInfoC1) |
| tools | `Power/CountKindSplit` | A round played in two sub-rounds, such as two agents who move one after the other (the counts of such a round are in CountKindSplitCount) |
| tools | `Power/CountSM` | The count on models with durations: the axioms (definitions only; the theorem is in CountSMUnique) |
| tools | `Power/CountSMCounts` | The count on models with durations: the counts that are compared (definitions of the counts, with their recursions) |
| tools | `Power/TrajCount` | The weighted count of trajectories on a finite model (definitions; its powContribution is goalContribution of IPPointwiseGen, another name) |
| tools | `Power/TrajCountGraph` | The graph of the waypoints of a game form |
| tools | `Power/TrajCountSmallTrees` | The weighted trajectory count on two small trees (for the counterexamples in TrajCountAxiomsNot) |

### Renaming, and the order of simultaneous events

Do the metrics ignore names, and the order in which simultaneous moves are written?

* **Read first**: `Relabel`, `RelabelModels`; `Models/Reorder`.
* Notes: `notes/power-axiomatics.md`.

| | module | what it holds |
|---|---|---|
| version | `Power/RelabelCountW` | Relabelling on the Round domain, counts on graphs and counts with masses |
| version | `Power/RelabelRound` | Relabelling on models in rounds: capability, individual power, present power (invariance at each level follows from what the level depends on) |
| version | `Power/RelabelRoundTL` | Relabelling on models in rounds: power along a trajectory and long-term power |
| version | `Power/RelabelSM` | Relabelling on the SemiMarkov domain |
| version | `Power/RelabelTick` | Invariance under relabelling on the Tick domain |
| verdicts | `Models/ReorderGoals` | The capability of a goal under reorderings of hidden sub-moves |
| verdicts | `Models/ReorderMetrics` | Linear metrics under reorderings of hidden sub-moves (false for all linear metrics (counterexample), true for goal-attainment capability) |
| verdicts | `Models/ReorderPerm` | Every order of a simultaneous event is a reordering (any number of players in one event) |
| verdicts | `Power/RelabelLevels` | Relabelling changes no level of power above the capability, on the general layer (the forms of the paper meet the axioms of invariance) |
| verdicts | `Power/RelabelModelsClosure` | The relations of relabelling are reflexive, symmetric and transitive (a check of the definition: "relabelled" is an equivalence relation; no file uses it) |
| verdicts | `Power/RelabelTraj` | The weighted trajectory count is invariant under relabelling |
| verdicts | `Power/RelabelUnique` | A model has exactly one relabelled model along given bijections (a check of the definition: there is exactly one relabelled model; no file uses it) |
| needed | `Power/RelabelReader` | A capability object that is not invariant under relabelling |
| tools | `Models/Reorder` | Two players who move at once: the order of one pair of hidden moves does not matter (one pair, movers independent; a case of IsHiddenSwapAt in ReorderSwap (isHiddenSwapAt)) |
| tools | `Models/ReorderChain` | The law of the n-th waypoint depends only on the law of the next waypoint |
| tools | `Models/ReorderClosure` | The reordering of hidden sub-moves as a relation (any number of swaps; what the metrics do is in ReorderMetrics) |
| tools | `Models/ReorderSwap` | Models that differ by swapped pairs, and their waypoint chains (the general relation between two such models) |
| tools | `Power/Relabel` | Relabelling of models, signatures and game forms (defines the relation; every linear metric is invariant) |
| tools | `Power/RelabelModels` | Relabelling of profiles, joint policies, goal sets, records and world models (defines the relation for whole models; goal-attainment capability is invariant) |
| tools | `Power/RelabelPath` | Relabelling of moves, histories and path laws |
| tools | `Power/RelabelRoundClosure` | Relabelling on models in rounds is an equivalence relation |
| tools | `Power/RelabelRoundCount` | Relabelling on models in rounds: the count on trees (its theorem is the case of trees of roundAxiomRelabelCount_of_axiomCN1_dag) |

### Two plays side by side

What is the product of two models, with rounds, clocks or ticks?

* **Read first**: `Relations`, `Clocks`, `Product`, `SemiMarkovProduct`, `TickProduct`; the others are counter-models.
* Notes: `notes/parallel-evolution.md`.

| | module | what it holds |
|---|---|---|
| needed | `Parallel/Clocks` | Two plays with clocks side by side: two claims that fail, with counterexamples (what holds is in SafeAgents/Models/Domains/Parallel/Clocks) |
| needed | `Parallel/OffMenu` | Two plays side by side: claims that fail if a believed policy leaves the menu (refutes three claims each of TickProduct and SemiMarkovProduct) |
| needed | `Parallel/OriginalCap` | Two plays side by side: a claim on the capability for a pair of goals that fails (if no wait has a discount above 1 the claim holds: SafeAgents/Power/Axioms/ParUnitCap) |
| needed | `Parallel/Product` | Two plays side by side: the product may end inside an event, a counterexample (what holds is in SafeAgents/Models/Domains/Parallel/Product) |
| needed | `Parallel/Relations` | Two plays side by side: what holds between the product and its parts, and what fails (refutes four claims; its positive theorems wrap those of ParSyncRoundMain and ParPathTimeSampling) |
| needed | `Parallel/SemiMarkovProduct` | Two plays side by side on the SemiMarkov domain: claims that fail, with counterexamples (the claims of TickProduct, for real times) |
| needed | `Parallel/StuckEvent` | A component that stops in the middle of an event: the counter-model of the race product (used by Relations) |
| needed | `Parallel/SubMoveWait` | Two plays side by side: with a wait inside an event the capabilities do not multiply (refutes the repaired claim ParAGacDecidedOfWaypointEnd of Relations) |
| needed | `Parallel/TickProduct` | Two plays side by side on the Tick domain: claims that fail, with counterexamples (what holds is in SafeAgents/Models/Domains/Parallel/TickProduct) |
| example | `Parallel/Examples` | Examples of the parallel product over ℚ |
| covered | `Parallel/UnitDiscount` | Two plays side by side: the claim on pairs of goals holds if no discount is above 1 (contained in `SafeAgents.parA_gac_pair_ge_of_waypointEnd_of_subUnit`; the theorem named asks for less; here also the check that the counterexample to the original claim is outside) |

## Steerability

### Prevention along a path

How well can an overseer prevent things step by step, against the best that is possible?

* **Main theorem** `Steerability.eventProp3a` (`Trial/Steer/EventProp3.lean`): Proposition 3 (a) for goals read event by event: the capability of a greedy overseer is at most the optimal one.
* **Read first**: `Sequential` (goals of prevention for whole paths), `EventCells`, `EventCap`, `EventGreedy` (read event by event).
* Notes: `notes/steerability.md`.

| | module | what it holds |
|---|---|---|
| R (2) | `Steer/EventCap` | The capability of a prevention goal read event by event |
| R (5) | `Steer/EventCells` | Trajectory prevention goals event by event, the definitions |
| R (2) | `Steer/EventGreedy` | The greedy overseer for goals read event by event |
| R (3) | `Steer/Sequential` | Steerability over trajectory prevention goals |
| P | `Steer/EventMove` | One move with an optimising mover, technical lemmas |
| P | `Steer/EventProp3` | Proposition 3 of the steerability note for goals read event by event |
| P | `Steer/SequentialAux` | Steerability over trajectory prevention goals, auxiliary lemmas |
| P | `Steer/SequentialImage` | The values of the image of the note's model as an event game form |
| version | `Steer/EventObserve` | What the overseer has to observe for goals read event by event (counterpart of SequentialAttain, with a counterexample if only the state is observed) |
| version | `Steer/EventSteer` | Steerability with goals read event by event (beside the steerability with goals read move by move; equal under EventAgree) |
| version | `Steer/SequentialCount` | The note's sequential model: the greedy recursion against the sum over the goals (integer exponents; EventChainPow has this for any chain of steps, with lemmas from here) |
| version | `Steer/SequentialProp3` | The note's sequential model: bounds by a greedy overseer and by the worst path (parts (a) and (e) of Proposition 3 of the steerability note) |
| version | `Steer/SequentialReal` | The note's sequential model: the same comparison for real exponents, and steerability (EventChainPow has this for any chain of steps, with lemmas from here) |
| link | `Steer/EventAgree` | Goals read event by event and goals read move by move (under the condition of one robot move per event) |
| link | `Steer/EventImage` | The note's sequential model with goals read event by event |
| link | `Steer/SequentialExact` | The exact capability satisfies the note's recursions (if the robot does not react within the step, or is deterministic) |
| link | `Steer/SequentialWorst` | The worst-path product on the image of the note's model |
| needed | `Steer/EventLiteral` | A greedy recursion that promises more than the overseer can do, with a counterexample (the statement that holds is eventProp3a in EventProp3) |
| example | `Steer/EventEx` | Exact examples of goals read event by event (also shows where the two readings of a goal in EventAgree differ) |
| tools | `Steer/EventChain` | A greedy overseer over a chain of steps: the recursion against the sum over the goals (for goals read event by event; any power with Jensen's inequality) |
| tools | `Steer/EventChainPow` | A greedy overseer over a chain of steps: the comparison for integer and real exponents (for goals read event by event) |
| tools | `Steer/EventLaw` | The law of one event and the recursion from event to event |
| tools | `Steer/SequentialAttain` | The optimum over trajectory prevention goals is attained (an overseer who reads only its information reaches the optimum, goals move by move) |
| tools | `Steer/SequentialBounds` | Laws and bounds of the note's sequential model |

### One robot

Which axioms leave the prevention steerability of one robot?

* **Main theorem** `Steerability.prop1b` (`Trial/Steer/StrategicForm.lean`): Proposition 1(b) of the note, in bits, in both directions: with the unit `S [1/2] = −1` the factor is 1.
* **Read first**: `Strategic` (definitions), `StrategicProps`, `StrategicForm`; `StrategicNull…` add the axiom that all robots that ignore the overseer count alike.
* Notes: `notes/steerability.md`.

| | module | what it holds |
|---|---|---|
| R (4) | `Steer/Strategic` | Steerability in the strategic setting |
| R (1) | `Steer/StrategicForm` | The form of one robot's prevention steerability |
| P | `Steer/StrategicLists` | List lemmas for steerability in the strategic setting |
| P | `Steer/StrategicProps` | Propositions 2, 7(c), 9(a) and equation (16) of the steerability note |
| version | `Steer/StrategicFormAtt` | The form of one robot's attainment steerability (goals that the robot reaches something, beside StrategicForm on goals of prevention) |
| version | `Steer/StrategicFormAttCont` | Continuity is not needed for the attainment form (the list of StrategicFormAtt without continuity, which follows) |
| version | `Steer/StrategicFormPref` | Which exponents the axioms on preference between goals leave |
| version | `Steer/StrategicNull` | The null axiom (robots that ignore the overseer count alike), for attainment goals (the axiom leaves only the exponent 1) |
| version | `Steer/StrategicNullPrev` | The null axiom (robots that ignore the overseer count alike), for prevention goals |
| version | `Steer/StrategicNullPrevAdd` | The null axiom with single-goal additivity, prevention goals (the value is then a logarithm of the share that the overseer can move) |
| link | `Steer/StrategicNullEx` | The attainment steerability with and without the null axiom (also: at exponent 1 the value is at least the Shannon capacity) |
| link | `Steer/StrategicObsModel` | The overseer as the player of a power model (the overseer's power is the robot's attainment steerability) |
| verdicts | `Steer/StrategicDiscount` | Discounting the attainment steerability |
| tools | `Steer/StrategicRange` | Which capabilities and which values a robot can have (the domain of the axioms: which lists of capabilities occur) |
| tools | `Steer/StrategicSupp` | The laws of a strategic setting at the outcomes that occur |

### A fleet of robots

Which axioms leave the aggregate over several robots, with kinds and with weights?

* **Main theorem** `Steerability.fleet_iff` (`Trial/Steer/StrategicFleetSuff.lean`): The characterisation of F with the unit fixed: if in addition a single robot of steerability 1 has the aggregate 1, the functional is `fleet ξ` itself.
* **Main theorem** `Steerability.kindForm_iff` (`Trial/Steer/StrategicKinds.lean`): The characterisation for robots of several kinds: a functional on fleets of robots with a kind and a steerability has the form with one requirement for each kind iff it satisfies the axioms and is, for a single robot of a fixed kind, additive up to a constant.
* **Main theorem** `Steerability.kind_sP8_iff` (`Trial/Steer/StrategicKinds.lean`): (sP8) for a robot of every kind leaves no weights (finding on Proposition 14 of the note): if the aggregate of a single robot of any fixed kind is additive in its steerability, then the aggregate is the anonymous F, up to a positive factor.
* **Main theorem** `Steerability.powerWeight_iff` (`Trial/Steer/StrategicPower.lean`): Proposition 15 from axioms, in both directions: a functional on fleets of robots with a power in `P` and a real steerability is `−(κ/ξ) log₂ ∑_r 2^(−ξ (S_r − κ′ I_r))` with `κ, ξ > 0` and `κ′ ≥ 0` iff it satisfies the fleet axioms with the power as the kind (`KindAxioms`), a single robot of more ….
* **Read first**: `StrategicFleetAxioms`, `StrategicFleetSuff`, `StrategicKinds`, `StrategicPower`. `StrategicProp…`, `StrategicProd…`, `StrategicJoint…` and `StrategicUncomp` follow the propositions of the steerability note on several robots.
* Notes: `notes/steerability.md`.

| | module | what it holds |
|---|---|---|
| R (9) | `Steer/StrategicFleetAxioms` | The axioms for the fleet aggregate F |
| R (4) | `Steer/StrategicKinds` | The fleet axioms for robots of several kinds |
| P | `Steer/StrategicFleetNec` | The axioms imply the form of the fleet aggregate |
| P | `Steer/StrategicFleetSep` | Fleet functionals of separable form and the fleet axioms |
| P | `Steer/StrategicFleetShift` | The shift law of a fleet functional |
| P | `Steer/StrategicFleetSuff` | The characterisation of the fleet aggregate F |
| P | `Steer/StrategicFleetZero` | The fleet axioms for values at most 0 |
| P | `Steer/StrategicFleetZeroNec` | The characterisation of F⁰ on values at most 0 |
| P | `Steer/StrategicPower` | Weights by power |
| P | `Steer/StrategicWeight` | Fleet aggregation without anonymity: the weighted aggregate |
| version | `Steer/StrategicFleetZeroCont` | Fleet aggregate for values at most 0: continuity follows from the other axioms (the lists of StrategicFleetZeroNec and StrategicForm without continuity, which follows) |
| version | `Steer/StrategicProp7b` | The one fleet value that extends one robot's and does not change when robots merge (Proposition 7(b) of the steerability note) |
| version | `Steer/StrategicWeightNec` | The fleet axioms without anonymity give the weighted aggregate (anonymity left out, so each robot has a weight; also: anonymity follows from (sP6)) |
| link | `Steer/StrategicJoint` | Attainment steerability of a fleet as a whole, against that of its robots (Proposition 8(b), (c) of the steerability note, any fleet) |
| link | `Steer/StrategicJointPrev` | Prevention steerability of a fleet as a whole, against that of its robots (its prop9b is weaker than prop9b_all in StrategicJointPrevMono) |
| link | `Steer/StrategicJointPrevMono` | Joint-cell prevention is never harder than a robot's own prevention (stronger than Proposition 9(b) of the note, for every exponent) |
| link | `Steer/StrategicJointPrevProd` | Prevention capabilities of a fleet of independent robots, from those of each robot (Proposition 9(b), (c) of the steerability note) |
| link | `Steer/StrategicJointPrevSim` | To prevent something in every robot at once: the value for a fleet of independent robots (Proposition 9(c) of the steerability note) |
| link | `Steer/StrategicProp8` | In a fleet of independent robots the joint attainment steerability is the sum (Proposition 8(a) of the steerability note) |
| verdicts | `Steer/StrategicUncomp` | Can other robots make up for one robot's loss of steerability? (Proposition 6 of the steerability note; about the aggregate over a fleet) |
| needed | `Steer/StrategicFleetIndep` | The six axioms of the fleet aggregate F are independent |
| needed | `Steer/StrategicJointEx` | Two robots under one command, and two robots with a shared coin (the bounds of StrategicJoint are sharp, and fail if the robots are not independent) |
| needed | `Steer/StrategicJointNoise` | Noise in another robot: for which exponents a fleet is as steerable as each robot (the robots' values do not determine the fleet's; exact range of the exponent) |
| needed | `Steer/StrategicObs` | Which lists of steerabilities a fleet can have (for prevention the values are the numbers at most 0, so a claim of the note fails) |
| example | `Steer/StrategicFreeRobot` | A robot whose behaviour the overseer selects freely: its values, alone and in a fleet |
| example | `Steer/StrategicJointPrevEx` | Prevention values of two robots under one command, and of two with a shared coin (also refutes a sentence of the note on the shared coin) |
| tools | `Steer/StrategicIndep` | Independent behaviours on the strategic setting |
| tools | `Steer/StrategicProdCoord` | The robots of a product fleet keep their capabilities |
| tools | `Steer/StrategicProdLaw` | The product law of a product fleet (for StrategicProp8 and StrategicProdCoord) |
| tools | `Steer/StrategicWeightSize` | The weighted aggregate for fleets of one size (main step for StrategicWeightNec) |

## Responsibility, ambiguity, groups

### Our models as trees of the responsibility library

Do the theorems of the responsibility library hold on our models?

* **Main theorem** `Resp.treeView_wf` (`Trial/Resp/Unfold.lean`): the view of a well-formed model under a profile that is a policy is a well-formed tree, if no label recurs along a history among the decision moves of the opened players (question D8).
* **Main theorem** `Resp.viewRb_lbods_allAgents` (`Trial/Resp/ApplyVoid.lean`): variant 1: all deciding movers together bear exactly 1 on a model without uncertainty, for every play in an outcome set that they can avoid.
* **Main theorem** `Resp.noVoid_clbodm` (`Trial/Resp/ApplyVoid.lean`): variant 0 has no voids on a model without uncertainty.
* **Read first**: `Unfold` (the view as a tree), `UnfoldClosed`, `Apply` and `ApplyVoid` (the theorems).
* Notes: `notes/responsibility-bridge.md`, `notes/responsibility_theory.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Resp/Apply` | Theorems of the responsibility library on unfolded models |
| R (1) | `Resp/ApplyVoid` | No responsibility voids on models without uncertainty |
| R (8) | `Resp/Unfold` | The unfolding into the responsibility library's own trees |
| R (5) | `Resp/UnfoldClosed` | The closed model of the unfolding, with ambiguity resolved per history |
| P | `Resp/ApplyPlay` | Plays and leaves of the tree view; no responsibility without an own decision |
| P | `Resp/UnfoldAttain` | Every resolution of the unfolded tree belongs to a resolution per history |
| P | `Resp/UnfoldLike` | The likelihoods of the unfolded tree are those of the closed model |
| P | `Resp/UnfoldMark` | The probability of reaching a node of a tree, and events that mark a node |
| P | `Resp/UnfoldParts` | Partial histories and the parts of one move of the unfolding |
| P | `Resp/UnfoldRes` | The resolution of the unfolded tree that belongs to a resolution per history |
| link | `Resp/ApplyReading` | Two measures of responsibility read as conditional probabilities of the model (variants 1 and 3) |
| link | `Resp/Embed` | The embedding of a tree of the responsibility library into an event game form (the other direction, from models to trees, is in Unfold) |
| link | `Resp/EmbedRoundTrip` | A tree turned into a model and back is the same tree up to renaming |
| link | `Resp/UnfoldCore` | When the likelihoods in a model's tree are the probabilities of the model (they agree if ambiguity is resolved per draw, or on tree-shaped models) |
| link | `Resp/UnfoldProfile` | The unfolded tree and the path law of a profile |
| verdicts | `Resp/ApplyDominant` | No responsibility along a dominant plan, on unfolded models (holds for two of the five measures (variants 3 and 4)) |
| verdicts | `Resp/ApplyGroups` | The responsibility of two groups together on unfolded models |
| verdicts | `Resp/ApplySafe` | Responsibility that a group can avoid, on unfolded models (holds for the variants 2 and 4) |
| verdicts | `Resp/ApplyVariants` | Which axioms the five measures of responsibility meet on our models |
| needed | `Resp/UnfoldPerState` | Resolution of ambiguity per history and per draw differ |
| example | `Resp/ApplyCheck` | One choice between a good and a bad end: the degrees of responsibility, computed (also shows that the hypotheses of the theorems can hold together) |
| example | `Resp/Examples` | Embedded library examples and evaluated degrees |
| example | `Resp/RecallCheck` | A check of perfect group recall and the toy as a separating example |
| tools | `Resp/ApplyNode` | Every possible decision draw is a node of the tree view (for ApplyReading) |
| tools | `Resp/ApplyReach` | Every node of the tree view can be reached without changing the play after it (for ApplyReading) |
| tools | `Resp/ApplyRecall` | Complete information of a group, in the model and in the tree view (also a counterexample: to know the history alone is not enough) |
| tools | `Resp/EmbedRenaming` | Tools to compare a tree with the tree that its image gives back (for EmbedRoundTrip) |
| tools | `Resp/Recall` | The recall predicates of an event game form (definitions of recall for single players and groups, and which implies which) |
| tools | `Resp/UnfoldAt` | The likelihood from a node is a conditional probability in the closed model |
| tools | `Resp/UnfoldReach` | The probabilities of reaching the nodes of the unfolded tree |

### Moves without probabilities, and groups that act as one

What is a value if the chances of a move are unknown, and what can a group do that shares its information?

* `Groups.pooling_adds_nothing_iff` (`Trial/Groups/Pooling.lean`): When pooling adds nothing: a characterisation.
* **Read first**: `Ambiguity/WorstCase`, `Ambiguity/Hidden`, `Groups/Pooling`.
* Notes: `notes/ambiguity.md`, `notes/groups.md`.

| | module | what it holds |
|---|---|---|
| version | `Ambiguity/Hidden` | Ambiguity about whole trajectories: one hidden choice at the start (which of several models is right is not known; WorstCase treats each move separately) |
| version | `Ambiguity/WorstCase` | Ambiguity: the worst case is computed state by state (each move resolved separately; Hidden treats one choice for the whole play) |
| version | `Groups/Pooling` | Groups of agents: own information and pooled information |
| needed | `Ambiguity/ForwardEx` | Responsibility and the place of an ambiguity: two examples (the reduction of Hidden does not carry over to responsibility) |
| needed | `Ambiguity/RobustEx` | A policy that is best against ambiguity now need not be best later (no policy is best from both states; the minimum at each state gives other numbers) |
| example | `Ambiguity/PowerEx` | Power under ambiguity: three versions that differ |
| example | `Groups/GroupInfoEx` | Groups of agents: what a group cannot tell apart, an example |
| example | `Groups/PoolingEx` | Two members and one coin: what pooled information adds, with exact numbers |

## Beliefs and inference

### What an AI player remembers and believes

When is the memory of an AI player a posterior, and when do two AI players agree?

* **Main theorem** `Mind.agree_iff_propOn` (`Trial/Mind/ShareAgree.lean`): agreement, characterised (first reading): two AI players with one likelihood hold the same posterior after every shared record of positive probability under *both* priors iff the priors are proportional, without division, on each set of hypotheses that some record leaves possible.
* **Read first**: `Belief`, `BeliefExact`, `ShareAgree`.
* Notes: `notes/mind.md`, `notes/updating-axioms.md`.

| | module | what it holds |
|---|---|---|
| R (13) | `Mind/Belief` | The AI player's memory and its updating rules |
| R (4) | `Mind/ShareAgree` | Two AI players that share all data: when their posteriors agree |
| P | `Mind/BeliefExact` | A Bayes filter is a belief given the memory |
| P | `Mind/BeliefFactor` | The own policy factors out of the filter |
| P | `Mind/BeliefMarkov` | The state with the memory is Markov |
| P | `Mind/BeliefOcc` | The fibres of the occupation measure are the filter |
| P | `Mind/BeliefPath` | The occupation measure and the filter in the law of the paths |
| version | `Mind/Embedded` | An embedded AI player (the memory as a part of the state of the world, with a small exact example) |
| version | `Mind/ShareEvent` | Sharing between two AI players, stated with the filter (ShareAgree with the likelihood that the filter gives, and two ways of sharing) |
| link | `Mind/HypothesesMean` | Power if the model is uncertain: hypothesis known to the humans, or hidden from them |
| link | `Mind/HypothesesReal` | Model uncertainty in the aggregate: the count with a real exponent (the inequality of HypothesesMean (natural exponents) for real exponents at least 1) |
| verdicts | `Mind/BeliefRecall` | An AI player whose memory is all that it has seen has perfect recall |
| example | `Mind/HypothesesEx` | Hidden hypotheses: exact examples over ℚ (shows that the inequality of HypothesesMean can be strict) |
| example | `Mind/ShareEventEx` | Sharing between two AI players: one small model, exact over ℚ |

### Models inside models

Does a model code that may contain itself have exactly one value?

* **Main theorem** `Mind.fixedPoint_model_existsUnique` (`Trial/Mind/CodeFixedPointModel.lean`): (fixed-point construction) codes that may contain themselves have exactly one value, if inner values are discounted: if in the meaning of every code the expected total weight on inner values is at most `q < 1`.
* **Read first**: `Code`, `CodeInner`, `CodeFixedPointModel`.
* Notes: `notes/mind.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Mind/Code` | Model codes |
| R (2) | `Mind/CodeFixedPointModel` | MARKED fixed-point construction, for codes with a meaning |
| R (2) | `Mind/CodeInner` | Linear values that read the values of inner models |
| P | `Mind/CodeFixedPoint` | MARKED fixed-point construction for models that contain themselves |
| version | `Mind/CodeDepth` | How deep models are nested inside models, and when cutting the nesting off is exact |
| version | `Mind/CodeOrder` | Which references between codes allow inner models to be evaluated (also: the hypothesis RefersBelow of Code holds only if there is no code at all) |
| example | `Mind/CodeFixedPointEx` | Examples for codes that refer to codes, and to themselves |
| tools | `Mind/CodeFinite` | Finitely many reachable beliefs, memories and codes |

### Assistance games

Can an assistance game be solved with the belief as the robot's memory?

* **Main theorem** `CIRL.cirlStep_exact_rule` (`Trial/CIRL/BeliefPost.lean`): the posterior rule is exact in the assistance game: under every rule of the AI player on its memory, the memory written by `cirlStep` from the prior is a posterior of the label.
* **Main theorem** `CIRL.Kitchen.reduction_rounds` (`Trial/CIRL/KitchenBelief.lean`): the reduction at the start, for every number of rounds: with the history (C0) and with the tilted belief (C1a) as the robot's memory, the value of the belief form at the start of `n` rounds is the mean over the prior of the values of the two labels.
* **Read first**: `Utility`, `Belief`; `Kitchen` is the worked example.
* Notes: `notes/assistance-games.md`.

| | module | what it holds |
|---|---|---|
| R (18) | `CIRL/Belief` | The AI player's belief about the label, the belief form and route A |
| R (1) | `CIRL/BeliefPost` | The posterior rule is exact |
| R (44) | `CIRL/Kitchen` | The kitchen, an assistance game with four movers |
| R (8) | `CIRL/Utility` | Utility goals, the label, the prior and the values of an assistance game |
| P | `CIRL/BeliefAlg` | Weighted lists behind the reduction of the belief value |
| P | `CIRL/BeliefDefect` | The defect of a memory as a posterior |
| P | `CIRL/BeliefMean` | The value of the belief form is the mean of the values of the labels |
| P | `CIRL/KitchenBelief` | The kitchen as a decision process on beliefs, for any number of rounds |

### Active inference, and how to be satisfied with enough

How do the forms of the expected free energy compare, and what does a rule guarantee that stops at enough?

* **Main theorem** `Mind.bayes_believesSuccessors` (`Trial/Mind/Inference.lean`): `bayes` believes only successors.
* **Main theorem** `Mind.classicalEFE_le_sum_cost` (`Trial/Mind/InferenceRealJensen.lean`): classical at most sophisticated (Jensen): for one fixed behaviour with exact beliefs the classical expected free energy is at most the mean of the costs at the beliefs.
* **Read first**: `Inference`, `InferenceReal…`, `Satisfice`.
* Notes: `notes/active-inference.md`, `notes/aspiration.md`.

| | module | what it holds |
|---|---|---|
| R (11) | `Mind/Inference` | Active inference for any updating rule |
| R (3) | `Mind/InferenceRealJensen` | The expected free energy with the real logarithm, 4: classical against sophisticated, for one fixed behaviour |
| P | `Mind/InferenceOcc` | The occupation measure and linear metrics |
| P | `Mind/InferenceReal` | The expected free energy with the real logarithm, 1: the risk term |
| P | `Mind/InferenceRealInfo` | The expected free energy with the real logarithm, 2: the reading by information |
| P | `Mind/SatisficeTotals` | Satisficing active inference, 1: the classical expected free energy through totals of linear metrics |
| version | `Mind/InferenceRealHuman` | Expected free energy of a person with a goal: when it ranks one action before another (with an example of looking against going) |
| version | `Mind/Satisfice` | Active inference that stops at enough: between two attained values each value is attained (main result of three files; applies the guarantee for aspirations in Aspiration/RuleGuarantee) |
| link | `Mind/InferenceBayes` | A Bayesian player that reads its own action: recursive and linear value of a plan agree (shows that this player meets the hypotheses of InferenceFixed) |
| link | `Mind/InferenceFixed` | When the recursive (sophisticated) value of a fixed plan is its linear value (a general form and three sets of hypotheses side by side) |
| link | `Mind/InferenceRule` | The value that a decision rule reads is the linear value of its own play (for a rule that reads its values, where InferenceFixed treats a fixed plan) |
| link | `Mind/InferenceSelf` | A Bayesian player with a model of its own behaviour: recursive and linear value agree (beside InferenceBayes; also: it fails if the self-model excludes the action played) |
| needed | `Mind/InferenceCounter` | A fixed procedure whose sophisticated value is not its linear value (the claims that hold are in InferenceFixed) |
| example | `Mind/SatisficeEx` | Active inference that stops at enough: a level that only randomised behaviour meets |
| tools | `Mind/InferenceFuel` | A horizon beyond the longest play does not change the recursive value (for InferenceFixed) |
| tools | `Mind/InferenceTower` | The tower law for posteriors, and small facts on the form with a mind |
| tools | `Mind/SatisficeLength` | Active inference that stops at enough: episodes with a fixed number of moves (for Satisfice) |

## Hierarchies of models

### Two-level models and options

When is a coarse model exact for policies over options of the fine one?

* **Main theorem** `BldgExample.mixed_exact` (`Trial/Levels/HierarchyOptionsEx.lean`): the exactness theorem on the example: with the inputs computed from the fine form, the coarse value of the reward minus the effort under `mixed` at two rounds left in room 0 is the value of the induced behaviour, from both positions.
* **Main theorem** `linValueRepl_macro_mean` (`Trial/Levels/HierarchyOptionsMean.lean`): the macro model is exact on average for policies over its options (plan task 6.2, the form under unresolvability): when the options keep the cell weights, the coarse value with the inputs `macroInputs` under the policy over options `σc` is, at every coarse state `xc`, the mean over its cell weight ….
* **Read first**: `Hierarchy`, `HierarchyOptions`, `HierarchyOptionsMean`.
* Notes: `notes/two-level-models.md`.

| | module | what it holds |
|---|---|---|
| R (42) | `Levels/Hierarchy` | Two-level models, the hierarchy |
| R (6) | `Levels/HierarchyOptions` | Policies over options and the behaviour that they induce |
| R (3) | `Levels/HierarchyOptionsEx` | A policy over options on the building example |
| R (1) | `Levels/HierarchyOptionsMean` | The macro model is exact on average for policies over its options |
| P | `Levels/HierarchyOptionsCells` | When the inputs of a macro model are the fine data |
| P | `Levels/HierarchyOptionsExact` | The macro model is exact for policies over its options |
| P | `Levels/HierarchyOptionsValue` | The value of a policy over options |
| version | `Levels/HierarchyOptionsMem` | The running option as a memory of the fine form (another reading of the behaviour that a policy over options induces, without an added move) |
| verdicts | `Levels/HierarchyOptionsWF` | The fine form with options is an admissible model (checks of the definitions in HierarchyOptions; no file uses it) |
| verdicts | `Levels/HierarchyWF` | A coarse model that is built from a fine one meets the laws of a model (check of the definition in Hierarchy; no file uses it) |
| example | `Levels/HierarchyOptionsExMean` | Exact on average, not at each state: the discounted building example |
| tools | `Levels/HierarchyWeight` | The discounted steps of a coarse model are mixtures of those of the fine one |

### Bounds on coarse models, and updates

Which bounds does a coarse model give, and what happens to them if a part is refined?

* **Main theorem** `isLeast_coarseGamma` (`Trial/Levels/BracketLike.lean`): `γ` is the least likelihood over the policies of the open movers, where every draw is made from one state.
* **Read first**: `BracketRead`, `BracketLike`; `UpdateStep`, `UpdateAccum`.
* Notes: `notes/error-bounds.md`, `notes/model-revision.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Levels/BracketLike` | Brackets for the guaranteed and the minimax likelihood of an outcome set |
| R (6) | `Levels/BracketRead` | A coarse model whose steps are read by functions, with state-wise optima |
| R (2) | `Levels/Revision` | Model revision at one blind spot |
| P | `Levels/BracketSaddle` | The state-wise optimum as the value of a game of state policies |
| version | `Levels/UpdateAccum` | Replacing and accumulating the inputs of refined steps (to keep the old bound beside the new one always narrows; to replace it need not (UpdateDrop)) |
| version | `Levels/UpdateStep` | One refinement inside a whole coarse model (one refined step; UpdateAccum treats several) |
| needed | `Levels/UpdateDrop` | A replaced input can lower the computed lower bound |

### Discretised time

How far is a model with time steps from one with waits of any law?

* **Main theorem** `Discretise.waitValue_roundUp_mem` (`Trial/Levels/DiscreteModel.lean`): A whole model in discretised time, for every law of the waits: every wait is rounded up to the grid with the step `δ`.
* **Read first**: `DiscreteWait`, `DiscreteModel`; `DiscreteClocks` for several clocks.
* Notes: `notes/error-bounds.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Levels/DiscreteModel` | A whole acyclic model in discretised time |
| R (1) | `Levels/DiscreteWait` | A wait in discretised time |
| link | `Levels/DiscreteClocks` | Several clocks, and events that coincide in one step (error bounds between moves one at a time and moves in one step) |
| needed | `Levels/DiscreteCount` | If time is cut into steps, the empty steps change the power count (refutes that the error of the count goes to 0 with the length of the steps) |
| example | `Levels/DiscreteClocksEx` | Examples for several clocks (the bound of DiscreteClocks has the right order; also refutes a claim on its constant) |
| tools | `Levels/DiscreteTV` | Two Markov models with finitely many states, compared step by step |

### Families of models of partial scope

What do models that each cover a part of the world say together?

* `countFamily_wellPosed_iff` (`Trial/Levels/FamilyCountValue.lean`): When the count in a finite family is well posed, where in every model the terms of the waypoints of a state add up to at most 1: exactly if from every place play can reach an exit at which no link is used, or a state at which they add up to less than 1.
* **Read first**: `Family`, `FamilyConsistent`, `FamilyContained`; `FamilyCompound` reads a hierarchy of refinements as a family.
* Notes: `notes/model-families.md`.

| | module | what it holds |
|---|---|---|
| version | `Levels/FamilyConsistent` | A consistent family of models: its values are those of reality (every real state is described rightly; FamilyMean asks this only in the mean) |
| version | `Levels/FamilyContained` | A family of models that only contains reality: what it gives are bounds (bounds with finite play; for counts whose links lead back see FamilyCountBounds) |
| version | `Levels/FamilyCountBounds` | Bounds of the count of a family (no finite play is asked for, so links may lead back) |
| version | `Levels/FamilyCountSum` | When the count of a family is a sum over sequences |
| version | `Levels/FamilyDataRows` | A coarse model is consistent with reality, one datum at a time (also: landing and waiting time apart are not enough) |
| version | `Levels/FamilyMean` | A family that is consistent in the mean (also: right landing laws alone are not enough) |
| version | `Levels/FamilyPosed` | When the joined system of a family is well posed (exact conditions for exactly one value; used by most files of the topic) |
| version | `Levels/FamilySide` | Two models side by side: when the part that both describe has one value |
| link | `Levels/FamilyCompound` | A hierarchy of refinements as a family of models |
| link | `Levels/FamilyCompoundCount` | The metric on a hierarchy of refinements as values of families (the metric of Power/CompoundMetric) |
| link | `Levels/FamilyCount` | Two ways to count at the passage from one model to another (they agree for all rows exactly if the entry state is certain) |
| link | `Levels/FamilyCountGoals` | Which goals the two ways of counting at a hand-over count |
| link | `Levels/FamilyCountRead` | What the human knows in the two ways of counting at a hand-over (also refutes a reading of the first way of counting) |
| link | `Levels/FamilyCountValue` | The count of trajectory goals as a value of a family |
| link | `Levels/FamilyStep` | How a game form gives a model of a family, and hand-overs at single steps (how a game form gives a model of a family; hand-overs at a step instead of a state) |
| needed | `Levels/FamilyCountLoops` | A well posed family whose value is no count |
| example | `Levels/FamilyCycle` | Families of models whose links lead back: examples |
| example | `Levels/FamilyExamples` | A fine short-term model inside one coarse state |
| example | `Levels/FamilyExamplesStep` | A fine model beneath one coarse step (also general: replacing the step and handing over give the same value) |
| tools | `Levels/Family` | Families of models of partial scope: the definitions (all files of the topic use it; also: two ways to join the models give one value) |
| tools | `Levels/FamilyData` | The data of a coarse model and of reality, one by one (for FamilyDataRows) |

### Players that stand for several humans

What is lost if one player stands for many humans or for a group?

* `Entity.note_standsFor_iff` (`Trial/Levels/EntityValue.lean`): The metric of the published note.
* **Read first**: `EntityValue` (many humans), `EntityTeam` (a group that acts as one), `EntityRelay` and `EntityResp` (degrees of responsibility), `EntityBirths`.
* Notes: `notes/entities.md`.

| | module | what it holds |
|---|---|---|
| version | `Levels/EntityBirths` | One player for a group whose members are born and die (EntityValue treats one moment, this file lives over time) |
| version | `Levels/EntityStream` | A player that stands for many humans: when one stream of values suffices (for the two orders that begin with the time of each life; other orders in EntityValue) |
| version | `Levels/EntityValue` | A player that stands for many humans: which one value of power it gets |
| link | `Levels/Entity` | Two-level models, an entity as a player (definitions of what it means that an entity acts for its members, and brackets) |
| link | `Levels/EntityBounds` | A player that stands for many humans: the mean power in place of the right value |
| link | `Levels/EntityCount` | A player that acts for a group as one: the count of goals and realisability |
| link | `Levels/EntityLeast` | A player that stands for many humans: the smallest power, and errors over whole lives |
| link | `Levels/EntityRelayOne` | When members cover the plans of their player; one move in place of two |
| link | `Levels/EntityRelayRaise` | A player for a group: responsibility measured by the raise of the guaranteed likelihood (the variant 1 of the responsibility library) |
| link | `Levels/EntityRelayRisk` | A player that acts for a group as one: the risk taken (the variant 3 of the responsibility library) |
| link | `Levels/EntityRelaySure` | A player for a group: responsibility by strict causation is that of its members (whatever the members know; the variant 0 of the responsibility library) |
| link | `Levels/EntityResp` | A player that acts for a group as one: degrees of responsibility (one move in place of two; EntityRelay treats any number of moves) |
| link | `Levels/EntityRoundsUse` | An entity and its members in a two-level model with rounds: their degrees |
| link | `Levels/EntityTeam` | A player that acts for a group as one: the group's power against the right value |
| needed | `Levels/EntityTeamEx` | A player that acts for a group as one: how far its power can be from the right value (no bound on the difference in EntityTeam) |
| example | `Levels/EntityRelayEx` | Two examples on players and members that know different things (shows that the inequality of EntityRelayRisk can be strict) |
| tools | `Levels/EntityRelay` | A player that acts for a group as one: its tree and the tree of its members (any number of moves of members in place of one move of the player) |
| tools | `Levels/EntityRisk` | A degree of responsibility as the sum of the risks that the group's acts take (the variant 3 of the responsibility library; for EntityRelayRisk) |
| tools | `Levels/EntityRounds` | From two-level models to the library's trees: rounds with finitely many options (the conclusions are in EntityRoundsUse) |
| tools | `Levels/EntityRoundsTree` | The two trees of a two-level model with rounds (the conclusions are in EntityRoundsUse) |

## Other layers

### Continuous states and times

Do the finite definitions agree with those by measures, and how far is a model that is cut?

* **Main theorem** `agreement` (`Trial/Measurable/Agree.lean`): The theorem of agreement (plan task 7.2): a well-formed finite form over ℝ on countably many states agrees with its image `G.toKernelForm`, for every specification of the power quantities.
* **Main theorem** `agreement_laws` (`Trial/Measurable/Agree.lean`): The theorem of agreement for the core's laws of waits: a well-formed finite form over ℝ whose waits are laws of the finite family, discounted by their standard weights at the rates `ωH` (the capabilities) and `ωR` (long-term power), agrees with the measurable form in which every wait is a ….
* **Main theorem** `Truncate.cut_error_horizon` (`Trial/Measurable/TruncateHorizon.lean`): The error of a cut under a time horizon.
* **Read first**: `Form`, `Embed`, `Agree`; `Truncate…` for errors; `FlowModel` and `Walk…` are an example.
* Notes: `notes/measurable-layer.md`, `notes/error-bounds.md`.

| | module | what it holds |
|---|---|---|
| R (14) | `Measurable/Agree` | Agreement of the finite and the measurable layer for the power quantities |
| R (1) | `Measurable/Clock` | The exponential clock on the measurable layer |
| R (2) | `Measurable/Embed` | The finite layer embeds in the measurable layer |
| R (23) | `Measurable/Form` | The measurable layer: the event game form with Mathlib's kernels |
| R (3) | `Measurable/Stated` | The finite family as measures |
| R (1) | `Measurable/TruncateCut` | A model cut after `n` events, and waits at a bounded rate |
| R (1) | `Measurable/TruncateHorizon` | A model cut after `n` events, with a time horizon |
| R (1) | `Measurable/TruncatePoisson` | The tail of the Poisson law |
| P | `Measurable/ProofsClock` | The race of the measurable layer: memorylessness and the race of the rests |
| P | `Measurable/ProofsCons` | Histories of the measurable layer: adding a move is measurable |
| P | `Measurable/ProofsFamily` | The finite family as measures: a well-formed law is a probability |
| P | `Measurable/ProofsLaplace` | The finite family as measures: the Laplace weight is the standard weight |
| P | `Measurable/ProofsPath` | E6: the path law of the embedded form |
| version | `Measurable/TruncateHazard` | A model cut after `n` events, if the world ends at a random time (TruncateHorizon has a fixed time horizon instead) |
| link | `Measurable/LongTerm` | Long-term power over real time, for `ρ = 1` (the integral over time equals the discounted sum over the stays between events) |
| verdicts | `Measurable/FlowModel` | Motion along a flow with random events at a bounded rate has all four named properties (the four properties are defined in Occupation; no file uses it) |
| verdicts | `Measurable/ProofsLaws` | In a continuous model the laws of one move and of whole paths are probabilities (proofs of three statements of Stated; no file uses it) |
| needed | `Measurable/OccupationNot` | Two motions that lack a named property (the properties are defined in Occupation) |
| example | `Measurable/WalkForm` | A continuous example: a person rides on a line; the model |
| example | `Measurable/WalkPower` | A continuous example: a person rides on a line; power in closed form |
| tools | `Measurable/Occupation` | The two kernels of a model of motion and their four named properties (also: a bounded rate of events excludes infinitely many events in finite time) |
| tools | `Measurable/ProofsValue` | In a continuous model a linear metric is a measurable function of the state (for the example in WalkForm) |

### The model in the robot's head against reality

How wrong are the values if the robot's model is wrong?

* **Main theorem** `InterpMap.CommutesOpen.filter_exact` (`Trial/Analyst/BeliefImage.lean`): Bayes' rule in a coarser model gives exact beliefs in reality: if the map commutes, the sensor reads the image only and the AI player's filter is Bayes' rule in its model, the belief at every memory state is the exact posterior, in reality, of the state of the model that is the case.
* **Main theorem** `InterpMap.Comparable.gac_error_le` (`Trial/Analyst/Misspec.lean`): a misspecification bound for a capability: with a tolerance `ε` per event and weights of at most `q`, the capability of a goal in the model differs from the capability in reality, for the goal and boundary values pulled back along the map, by at most `errBound q ε n = q ε ∑_{i<n} (q (1 - ε))^i`, ….
* **Main theorem** `InterpMap.ComparableOn.gac_error_le` (`Trial/Analyst/Partial.lean`): the bound for a capability whose model fits on a part of the states.
* **Main theorem** `MisspecExample.chain_error` (`Trial/Analyst/MisspecEx.lean`): the bound is attained: the model's capability exceeds the one of reality by exactly `errBound q ε n`, for every discount factor, every misspecification `ε` per move and every number of events.
* **Read first**: `Interp`, `Misspec`, `Partial`, `Several`.
* Notes: `notes/analyst.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Analyst/BeliefImage` | Exact beliefs along an interpretation map |
| R (3) | `Analyst/Interp` | Interpretation maps and exactness |
| R (1) | `Analyst/Misspec` | A bound for misspecified models |
| R (7) | `Analyst/MisspecEx` | The misspecification bounds are attained |
| R (2) | `Analyst/MisspecLaws` | The distance of two finite laws, and one step of an error bound |
| R (2) | `Analyst/Partial` | Interpretation maps that fit on a part of the states |
| version | `Analyst/Compose` | Interpretation maps compose, and their errors add (the bound of Misspec for a model reached through a level in between) |
| version | `Analyst/MisspecCount` | The misspecification bound with a horizon, with discounting, and for the power count (other forms of the bound in Misspec; natural exponents) |
| version | `Analyst/RealExp` | The misspecification bound for the power count with real exponents (MisspecCount has natural exponents) |
| version | `Analyst/Several` | Several AI players inside one reality (for a family of AI players what Mind.withMind is for one) |
| example | `Analyst/SeveralEx` | Two AI players in one reality, with different models and memories |
| example | `Analyst/TwoAI` | Two embedded AI players with different models and principals (one message changes what one of the two does) |

### Worked examples with exact numbers

Do the definitions compute what was worked out by hand?

* **Read first**: `Grid`, `Design`; `Power…` are the numbers of the EMPO metrics.
* Notes: `notes/design-examples.md`.

| | module | what it holds |
|---|---|---|
| needed | `Examples/Design` | Counterexamples behind the design: what a power count depends on, with exact numbers (e.g. the options of a model do not determine its count; also a rule that is not optimal) |
| example | `Examples/EvalRemedy` | Test: Lean computes the reachable states and a capability on a grid with 2,440 states (the evaluators are in the core now; only their checks on the grid are left here) |
| example | `Examples/Grid` | A generated grid model for the table evaluator |
| example | `Examples/PowerPolicy` | A worked example in which the robot follows the paper's power-law policy (exponent 2, and the robot's action matters, unlike in PowerRound) |
| example | `Examples/PowerPolicyModel` | A worked example in which the robot follows the power-law policy: the model (for PowerPolicy) |
| example | `Examples/PowerRound` | A worked example in rounds: two humans, one robot, all levels of power as fractions |
| example | `Examples/PowerRoundPaper` | The worked example in rounds, read in the quantities of the paper, without logarithms (exponent 1, the paper asks for more than 1; its definitions serve PowerPolicy) |
| example | `Examples/PowerRoundWF` | The worked example in rounds meets the laws of a model (for PowerRound) |
| tools | `Examples/PowerCount` | Power and long-term power without logarithms, for models in rounds (countPower is powerCount of IPPointwise with the capability as an input; the rest only here) |

## Same definition, two names

44 groups of definitions have the same body, up to the names of variables. Where no reason is given they are to become one definition.

| definition | the same as | why there are two |
|---|---|---|
| `AdversaryEx.sure` (`Trial/Power/AdversaryPlayers`) | `BldgExample.always` (`Trial/Levels/Hierarchy`), `MisspecExample.aim` (`Trial/Analyst/MisspecEx`), `SeveralEx.person` (`Trial/Analyst/SeveralEx`) | data of examples |
| `BldgExample.chi` (`Trial/Levels/Hierarchy`) | `RevisionExample.chi` (`Trial/Levels/Revision`) | data of examples |
| `Constrained.inSet` (`Trial/Rules/DamageSeveral`) | `OpenHier.atHarm` (`Trial/Rules/HierRounds`) | in rounds and on hierarchies |
| `Entity.Team.Ok` (`Trial/Levels/EntityTeam`) | `Pool.Menu.Ok` (`Trial/AxiomPool/Menus`) | the same words for different types |
| `Entity.Team.fixed` (`Trial/Levels/EntityTeamEx`) | `EntryCount.Halves.rows` (`Trial/Levels/FamilyCount`) | data of examples |
| `EventGameForm.Timed` (`SafeAgents/Models/Domains/SemiMarkov`) | `KernelForm.Timed` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.capCount` (`Trial/Analyst/Interp`) | `EventGameForm.capCountR` (`Trial/Analyst/RealExp`) | whole and real exponents |
| `EventGameForm.closeWith` (`SafeAgents/Core/Fin`) | `KernelForm.closeWith` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.gac` (`SafeAgents/Power/Metrics`) | `KernelForm.gac` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.gacBelow` (`SafeAgents/Power/Metrics`) | `KernelForm.gacBelow` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.hit` (`SafeAgents/Power/Metrics`) | `KernelForm.hit` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.infoTuple` (`SafeAgents/Core/Fin`) | `KernelForm.infoTuple` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.label` (`SafeAgents/Core/Fin`) | `KernelForm.label` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.lift` (`SafeAgents/Core/Fin`) | `KernelForm.lift` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.liftInfo` (`SafeAgents/Core/Fin`) | `KernelForm.liftInfo` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.menuAt` (`SafeAgents/Core/Fin`) | `KernelForm.menuAt` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.pathLawFrom` (`SafeAgents/Core/Fin`) | `KernelForm.pathLawFrom` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.weight` (`SafeAgents/Core/Fin`) | `KernelForm.weight` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `GoalFree.AxiomsShared` (`Trial/GoalFree/Situations`) | `GoalFree.ProspectShared` (`Trial/GoalFree/Prospects`) | one list for two classes of situations |
| `HierMetric.Same` (`Trial/Power/WholeMetricNumbers`) | `HierMetricTop.Same` (`Trial/Power/WholeMetricTop`) | without and with the value `∞` |
| `HierProposal.unprevented` (`Trial/Rules/HierProposal`) | `Constrained.Proposal.unprevented` (`Trial/Rules/Proposal`) | in rounds and on hierarchies |
| `HierProposal.worth` (`Trial/Rules/HierPrincipals`) | `Constrained.Proposal.worth` (`Trial/Rules/PrincipalsRule`) | in rounds and on hierarchies |
| `Hierarchy.nextData` (`Trial/Power/WholeLowHier`) | `Hierarchy.nextDataTop` (`Trial/Power/WholeMetricTop`) | without and with the value `∞` |
| `IPObject.onRound` (`SafeAgents/Power/Axioms/OnRound`) | `CountObject.onSemiMarkov` (`Trial/Power/CountSM`) | the same words for different types |
| `LevelCEndPow.randSpec` (`SafeAgents/Power/Axioms/LevelCEndPow`) | `selCVRand` (`Trial/Power/LevelCSelection`) | data of examples |
| `Move.fst` (`SafeAgents/Models/Domains/RoundCopy`) | `Move.forget` (`Trial/Aspiration/Rule`), `Mind.Move.forgetInfo` (`Trial/Mind/Belief`) | the same words for different types |
| `OpenHier.follow` (`Trial/Rules/HierWorst`) | `Constrained.Proposal.answerBy` (`Trial/Rules/ProposalKnown`) | in rounds and on hierarchies |
| `Pool.AxiomChoiceHelps` (`Trial/AxiomPool/Options`) | `Pool.AxiomDeathLeast` (`Trial/AxiomPool/OthersGoals`) | one demand under two headings of the catalogue |
| `Pool.AxiomDeathLeastAny` (`Trial/AxiomPool/OthersGoals`) | `Pool.AxiomLeastPower` (`Trial/AxiomPool/OptionsChance`) | one demand under two headings of the catalogue |
| `PowerPolicy.cap` (`Trial/Examples/PowerPolicy`) | `PowerRound.cap` (`Trial/Examples/PowerRound`) | data of examples |
| `PowerPolicy.capTab` (`Trial/Examples/PowerPolicy`) | `PowerRound.capTab` (`Trial/Examples/PowerRound`) | data of examples |
| `RoundModel.IsChild` (`SafeAgents/Power/Axioms/CountTree`) | `RoundForm.Next` (`Trial/Power/Embedding`) | the same words for different types |
| `SMGadget.pol` (`SafeAgents/Power/Axioms/SMGadgets`) | `SMMulti.pol` (`SafeAgents/Power/Axioms/SMMultiGadget`), `TickGadget.pol` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`), `TickMulti.pol` (`SafeAgents/Power/Axioms/P5aExpTickGadget`), `TickWaitGadget.pol` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`), `Mind.iidChance` (`Trial/Mind/Code`), `NoisySensor.act` (`Trial/Analyst/BeliefImage`), `Mind.Coin.chance` (`Trial/Mind/Belief`) | data of examples |
| `SMLeak.goals` (`SafeAgents/Power/Axioms/SMFirstIP`) | `IPZGadget.goals` (`Trial/Power/Axioms/FirstIPVerdictZProof`) | data of examples |
| `SMWLat.PosW` (`SafeAgents/Power/Axioms/SMFirstPWScale`) | `Lives.PosNumbers` (`Trial/Power/WeightedLives`) | the library has it for pairs of numbers; to be joined when the trial definition moves to the library |
| `SemiMarkovExample.SplitRound.expNegP` (`Trial/Power/SemiMarkovExamples`) | `TickExample.Levels.expNegP` (`Trial/Power/TickExamples`) | data of examples |
| `StatePolicy.OnMenu` (`SafeAgents/Core/Fin`) | `KernelForm.OnMenu` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `Steerability.kindShift` (`Trial/Steer/StrategicKinds`) | `WholeAgg.raise` (`Trial/Power/WholeAggRule`) | for lists with kinds and for multisets |
| `TimeDatum.joint` (`Trial/Power/RandCount`) | `WayDatum.joint` (`Trial/Power/WholeCountData`) | the same words for different types |
| `WholeCount.famCount` (`Trial/Power/WholeCountFamily`) | `WholeCount.timeFam` (`Trial/Power/RandNeededCountFam`) | for sure and for random times |
| `WholeLow.IsMoveLaw` (`Trial/Power/WholeLowRule`) | `WholeLow.IsTopLaw` (`Trial/Power/WholeLowTop`) | without and with the value `∞` |
| `WholeLow.twoMoves` (`Trial/Power/WholeLowRule`) | `WholeLow.twoMovesTop` (`Trial/Power/WholeLowTop`) | without and with the value `∞` |
| `goalContribution` (`Trial/Power/IPPointwiseGen`) | `goalContributionReal` (`Trial/Power/TrajCountReal`) | whole and real exponents |
| `listPowSum` (`Trial/Power/IPPointwise`) | `Steerability.attCount` (`Trial/Steer/Strategic`), `Steerability.fleetCount` (`Trial/Steer/Strategic`) | the same sum for different quantities; whole exponents in the last one |
