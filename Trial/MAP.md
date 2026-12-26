# Map of `Trial/`

Written by `tools/map/map.py` from `tools/map/topics.toml`, the headers of the modules and the compiled files; not to be edited by hand.

The 962 modules stand under 47 topics. The mark in front of a module:

* **R**, 132 modules: it holds a definition that the statement of a main theorem uses (in brackets how many). These 673 definitions are the ones to review: if they say what they should, the main theorems say what they should.
* **P**, 158 modules: no such definition, but the proof of a main theorem uses it. Lean checks proofs; they need no review.
* **·**, 672 modules: neither. Special cases, examples, proofs that an axiom is needed, verdicts on axioms that are not on a list, variants.

## Topics

| topic | question | modules | R | P |
|---|---|---|---|---|
| **The metric of the published note** | | | | |
| [One model out of a hierarchy, and its count](#one-model-out-of-a-hierarchy-and-its-count) | How is the metric computed from a hierarchy of models that refine each other? | 21 | 7 | 5 |
| [Axioms on the count of one person](#axioms-on-the-count-of-one-person) | Which axioms force the sum of `v^(1−ζ) q^ζ` over the waypoints? | 35 | 2 | 13 |
| [Axioms on the power of all and on long-term power](#axioms-on-the-power-of-all-and-on-long-term-power) | Which axioms force the aggregate over people with their numbers, and the discounted sum over time? | 27 | 6 | 8 |
| [One list of axioms for the whole metric](#one-list-of-axioms-for-the-whole-metric) | Do the axioms leave exactly the metric of the note, with exactly one choice of its six numbers? | 13 | 2 | 4 |
| [Plays that may never end](#plays-that-may-never-end) | What is the metric where situations can recur? | 10 | 5 | 3 |
| [Births, deaths, and which human lives which life](#births-deaths-and-which-human-lives-which-life) | Who is counted if people are born or die, and does it matter which human lives which life? | 9 |  |  |
| **Power without goals** | | | | |
| [One choice with finitely many outcomes](#one-choice-with-finitely-many-outcomes) | Which axioms that name no goal leave exactly the individual power of the note? | 21 | 3 | 12 |
| [Klyubin's empowerment and its regularised version](#klyubins-empowerment-and-its-regularised-version) | Which axioms hold exactly for a channel capacity, and how does it compare with individual power? | 28 | 6 | 16 |
| [The family between the two metrics](#the-family-between-the-two-metrics) | What lies between the regularised version and individual power, and which list of axioms holds for all of it? | 21 | 2 | 15 |
| [Several rounds, and how well a goal can be read from behaviour](#several-rounds-and-how-well-a-goal-can-be-read-from-behaviour) | How do the metrics of a whole play compare with the predictability of a goal? | 6 | 3 | 1 |
| [Random times, plans that may fail, any number of plans](#random-times-plans-that-may-fail-any-number-of-plans) | Do the characterisations hold where outcomes come at random times or not at all? | 29 | 4 | 7 |
| [Any set of outcomes](#any-set-of-outcomes) | What remains if the outcomes form any measurable space? | 14 |  |  |
| [Several persons, hierarchies, the complete metric](#several-persons-hierarchies-the-complete-metric) | Do axioms that name no goal leave exactly the complete metric of the note, on every hierarchy? | 12 | 4 | 2 |
| **A pool of candidate axioms** | | | | |
| [One choice: outcomes, volumes, channels, options](#one-choice-outcomes-volumes-channels-options) | Which axioms from the literature on choice and information hold for the metric of the note, and for which numbers? | 31 | 6 | 1 |
| [Several decisions in a row](#several-decisions-in-a-row) | The same for games of several rounds. | 20 | 1 |  |
| [Several people, time and chance](#several-people-time-and-chance) | Which axioms on equity, on time and on risk hold for which order of aggregation? | 27 |  |  |
| **Rules of the robot** | | | | |
| [Families of rules, from axioms](#families-of-rules-from-axioms) | Which axioms leave a soft rule with penalties for a decline of long-term power or of steerability? | 33 | 3 | 8 |
| [What long-term power is compared with](#what-long-term-power-is-compared-with) | A decline from which level: the present one, the one at the start, the greatest that some action leaves? | 43 | 2 | 5 |
| [The proposed rule, in rounds](#the-proposed-rule-in-rounds) | Help one principal softly, keep long-term power and steerability, avoid responsibility for certain harms: does exactly one behaviour do so, and what does it guarantee? | 35 | 7 | 5 |
| [Several harms, several principals, several overseers](#several-harms-several-principals-several-overseers) | What does the rule become with several harms, principals or overseers, and what does each way to combine them allow? | 13 |  |  |
| [The rules on hierarchies of models](#the-rules-on-hierarchies-of-models) | The note's rule and the proposed rule on a hierarchy of models: does exactly one policy fit its own consequences, and what does it guarantee? | 17 | 10 |  |
| [The note's rule where situations recur](#the-notes-rule-where-situations-recur) | Does some behaviour fit its own consequences where a play may never end, and is it the only one? | 12 | 1 | 2 |
| [Aspirations instead of maximisation](#aspirations-instead-of-maximisation) | Can a robot meet an aspiration, a set of acceptable values, without maximising anything? | 12 | 3 | 3 |
| [Decision rules, and policy models of AI players](#decision-rules-and-policy-models-of-ai-players) | Which axioms force the power law or the exponential rule, and which policy does the evaluation expect of an AI player? | 33 | 3 | 3 |
| **The axioms of the EMPO paper** | | | | |
| [The objects that the axioms speak of](#the-objects-that-the-axioms-speak-of) | Which data does a metric read, and on which domain? | 15 | 2 |  |
| [What holds, what fails, what repairs it](#what-holds-what-fails-what-repairs-it) | Do the paper's axioms leave its metrics, level by level? | 57 | 1 | 1 |
| [Moves that take time: the SemiMarkov and the Tick domain](#moves-that-take-time-the-semimarkov-and-the-tick-domain) | The same where moves have durations. | 25 |  |  |
| [Goals as trajectories: which count of possibilities](#goals-as-trajectories-which-count-of-possibilities) | If a goal is a course of events, which weighted count of courses do the axioms leave? | 46 | 3 | 1 |
| [Renaming, and the order of simultaneous events](#renaming-and-the-order-of-simultaneous-events) | Do the metrics ignore names, and the order in which simultaneous moves are written? | 22 |  |  |
| [Two plays side by side](#two-plays-side-by-side) | What is the product of two models, with rounds, clocks or ticks? | 11 |  |  |
| **Steerability** | | | | |
| [Prevention along a path](#prevention-along-a-path) | How well can an overseer prevent things step by step, against the best that is possible? | 24 | 4 | 4 |
| [One robot](#one-robot) | Which axioms leave the prevention steerability of one robot? | 31 | 2 | 2 |
| [A fleet of robots](#a-fleet-of-robots) | Which axioms leave the aggregate over several robots, with kinds and with weights? | 14 | 2 | 8 |
| **Responsibility, ambiguity, groups** | | | | |
| [Our models as trees of the responsibility library](#our-models-as-trees-of-the-responsibility-library) | Do the theorems of the responsibility library hold on our models? | 30 | 4 | 6 |
| [Moves without probabilities, and groups that act as one](#moves-without-probabilities-and-groups-that-act-as-one) | What is a value if the chances of a move are unknown, and what can a group do that shares its information? | 8 |  |  |
| **Beliefs and inference** | | | | |
| [What an AI player remembers and believes](#what-an-ai-player-remembers-and-believes) | When is the memory of an AI player a posterior, and when do two AI players agree? | 14 | 2 | 5 |
| [Models inside models](#models-inside-models) | Does a model code that may contain itself have exactly one value? | 8 | 3 | 1 |
| [Assistance games](#assistance-games) | Can an assistance game be solved with the belief as the robot's memory? | 8 | 4 | 4 |
| [Active inference, and how to be satisfied with enough](#active-inference-and-how-to-be-satisfied-with-enough) | How do the forms of the expected free energy compare, and what does a rule guarantee that stops at enough? | 18 | 2 | 4 |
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
| P | `Power/CompoundAxioms` | The hierarchy axioms (H1) to (H3) of the candidate metric, as predicates |
| · | `Power/CompoundCut` | Locality (H2) holds for the count of the candidate metric |
| · | `Power/CompoundGeneric` | (GR), generic refinement consistency, fixes the yardstick |
| · | `Power/CompoundGoals` | Goals as itineraries, and the count of one model as a sum over goals |
| · | `Power/CompoundH1Not` | (H1) as the note words it is false for the count of the candidate metric |
| R (4) | `Power/CompoundLevels` | The levels above the count, with their scale factors |
| R (6) | `Power/CompoundLow` | The powerlessness count of the compound model |
| P | `Power/CompoundMerge` | The two readings of the waypoints of the compound model `M*` |
| R (12) | `Power/CompoundMetric` | The candidate metric on a hierarchy, in bits |
| P | `Power/CompoundRec` | The count of the compound model is well defined |
| · | `Power/CompoundRefine` | What a refinement does to the count: (H3), and (H1) for stretches of one fine move |
| · | `Power/CompoundSame` | (H4), one hierarchy for all actions of a decision |
| · | `Power/CompoundSingle` | A hierarchy of one model, and the weighted count N2-w |
| R (3) | `Power/CompoundSound` | Sound data of a hierarchy, and counts that are at least 1 |
| P | `Power/CompoundSplit` | The split of a waypoint by a hand-over, and its neutrality |
| · | `Power/CompoundSplitAct` | The split at a hand-over from the axiom on splitting an action |
| P | `Power/CompoundStretch` | The passage sums of a refined stretch against the coarse term |
| · | `Power/CompoundVerdicts` | The count of the candidate metric meets (H3), and (H1) for stretches of one fine move |
| R (4) | `Power/HierUnder` | A hierarchy of models for a given policy of the robot |

### Axioms on the count of one person

Which axioms force the sum of `v^(1−ζ) q^ζ` over the waypoints?

* `timeCount_iff` (`Trial/Power/RandCountIff.lean`): The axioms on the count characterise the count of the note, for any law of the time of arrival.
* `countAxioms_iff` (`Trial/Power/WholeCountIff.lean`): The axioms (V0) to (V6) characterise the note's count (main theorem of the count).
* **Read first**: `RandCount` and `RandCountIff` first: the time of arrival may have any law. The files `WholeCount…` treat sure durations, the special case; `WholeCountIndep`, `…Rivals`, `RandNeeded…` show which axioms are needed.
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| P | `Power/RandCells` | A random time between two times with finitely many values |
| R (5) | `Power/RandCount` | The count where the time of arrival may have any law |
| P | `Power/RandCountIff` | The axioms on the count characterise it for any law of the time of arrival |
| P | `Power/RandDisc` | Every discount of random durations is a Laplace transform |
| · | `Power/RandNeeded` | Which axioms on a move with a random time can be left out (part 1) |
| · | `Power/RandNeededChance` | Which axioms on a move with a random time can be left out (part 3) |
| · | `Power/RandNeededCount` | The complete list for durations with any law, without the axioms that follow |
| · | `Power/RandNeededCountFam` | A family of counts for durations with any law, and which conditions each member meets |
| · | `Power/RandNeededCountFan` | Data with any laws occur on hierarchies with random durations |
| · | `Power/RandNeededCountHier` | Nothing can be left out of the shorter list for durations with any law |
| · | `Power/RandNeededCountList` | None of the 25 conditions for durations with any law follows from the others |
| · | `Power/RandNeededCountRead` | Readings of the law of a time of arrival, for the examples |
| · | `Power/RandNeededCountRivals` | For each axiom on the count and on one player's power, an example that meets the others |
| · | `Power/RandNeededCountSure` | Which examples for sure waits do not carry over to waits with any law |
| · | `Power/RandNeededCuts` | With random times one clause of the axiom on cuts follows from the others |
| · | `Power/RandNeededMix` | Lots over random times, and the values that random waits can give |
| · | `Power/RandNeededRules` | Which axioms on a move with a random time can be left out (part 2) |
| · | `Power/RandNeededSteady` | With random times the steady state axiom follows from the other axioms on a move |
| R (10) | `Power/RandTime` | Random durations |
| P | `Power/WholeCountAxioms` | The axioms (V0) to (V6) of a count on hierarchies |
| · | `Power/WholeCountCap` | The axioms (V4) of the count in one axiom, with a capability |
| · | `Power/WholeCountCopies` | The rival count with another exponent for the weight of an action |
| P | `Power/WholeCountCore` | The count of the weighted metric from its axioms, the core on functions |
| P | `Power/WholeCountData` | What a count reads of a hierarchy |
| · | `Power/WholeCountExcept` | For each axiom of the count, a count that meets all the others |
| P | `Power/WholeCountFamily` | A family of counts, and which axioms each member meets |
| P | `Power/WholeCountFan` | Every finite list of waypoints is shown by a small hierarchy |
| P | `Power/WholeCountForm` | The form that the axioms force on a function of the data |
| P | `Power/WholeCountIff` | The axioms (V0) to (V6) characterise the note's count |
| · | `Power/WholeCountIndep` | The twelve axioms (V0) to (V6) of the count are independent |
| P | `Power/WholeCountLocal` | Counts that are a function of the data, and the axioms on that function |
| · | `Power/WholeCountMean` | The rival count that averages over a random wait |
| · | `Power/WholeCountShape` | The form of a count without the axioms (V4) and with a weaker (V1) |
| P | `Power/WholeCountSolve` | Every function of the data gives a count on hierarchies |
| P | `Power/WholeCountWait` | The capability of a random wait, from axioms |

### Axioms on the power of all and on long-term power

Which axioms force the aggregate over people with their numbers, and the discounted sum over time?

* `WholeAgg.aggHierAxioms_iff` (`Trial/Power/WholeAggHier.lean`): The axioms characterise the note's level P on hierarchies: an aggregate power meets the axioms if and only if there is one `ξ > 0` such that on every hierarchy with at least one player and positive numbers of humans, for every level I of at least 0, `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))`.
* `WholeLow.lowRand_iff` (`Trial/Power/RandLow.lean`): The characterisation, for one move with random times: a rule meets (L1) to (L4), (L5′), (L6) and (L7) if and only if, on every law of a move, it is `L = −(1/η) log₂ E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L′)]` for some `η, κ, ω > 0`, where the durations may have any law.
* **Read first**: `WholeAggRule` and `WholeLowRule` state the axioms; `RandLow` admits random durations. `WholeLowTop…` admits the value `∞` at the edge.
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (2) | `Power/RandLow` | Long-term power where a move may take a random time with any law |
| P | `Power/WholeAggCore` | Groups enter an aggregate power through their values alone |
| P | `Power/WholeAggForm` | The axioms on aggregate power characterise the note's level P, on profiles |
| R (1) | `Power/WholeAggHier` | The axioms on aggregate power characterise the note's level P, on hierarchies |
| P | `Power/WholeAggJoin` | Joining two groups of players, the real-number core of the aggregate power |
| · | `Power/WholeAggRivals` | The axioms on aggregate power are independent |
| R (8) | `Power/WholeAggRule` | The axioms on aggregate power, on profiles |
| P | `Power/WholeLowCore` | From the axioms on long-term power to the rule of the note |
| P | `Power/WholeLowCut` | The cut axiom on long-term power is the conjunction of four clauses |
| · | `Power/WholeLowForms` | Which forms of the SemiMarkov domain keep the value at a cut |
| · | `Power/WholeLowGen` | The ten clauses of the axioms on long-term power, and rules that average a generator |
| · | `Power/WholeLowGlobal` | Axioms on long-term power, read on whole hierarchies |
| R (4) | `Power/WholeLowHier` | Long-term powers on hierarchies, and the rule for one move |
| · | `Power/WholeLowIndep` | The axioms on long-term power are independent of each other |
| P | `Power/WholeLowMetric` | The axioms on long-term power characterise the note's level L |
| P | `Power/WholeLowReal` | All data of one move occur, already with one model and one move |
| · | `Power/WholeLowRivals` | Five clauses on long-term power that do not follow from the others |
| · | `Power/WholeLowRivalsB` | Two more clauses on long-term power that do not follow from the others |
| R (13) | `Power/WholeLowRule` | The axioms on long-term power, for one move |
| P | `Power/WholeLowSat` | The axioms on long-term power hold exactly for the rules of the note |
| · | `Power/WholeLowSum` | The steady state with a free unit does not follow from the other clauses |
| · | `Power/WholeLowTop` | Long-term power that may be infinite, for one move |
| · | `Power/WholeLowTopForm` | The axioms on long-term power fix its values at ∞ |
| · | `Power/WholeLowTopSat` | Long-term power that may be infinite, the characterisation for one move |
| R (2) | `Power/WholeLowUnit` | The axioms that the note's `metricL` meets without a constant |
| · | `Power/WholeLowWorst` | A share of the expectation and a share of the largest value |
| · | `Power/WholeLowWorstRule` | Two clauses on long-term power and the worst branch |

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
| P | `Power/RandMetricIff` | The axioms characterise the complete weighted metric for durations with any law |
| P | `Power/RandMetricSure` | Sure durations as a special case, and exactly one choice of the six numbers |
| · | `Power/SemiMarkovMetric` | The complete weighted metric on the SemiMarkov domain |
| · | `Power/SemiMarkovWay` | Models of the SemiMarkov domain as hierarchies of one model |
| P | `Power/WholeMetric` | One list of axioms for the complete weighted metric |
| · | `Power/WholeMetricClauses` | The list of axioms on the complete weighted metric, clause by clause |
| P | `Power/WholeMetricIff` | The axioms characterise the complete weighted metric |
| · | `Power/WholeMetricIndep` | Each axiom on the complete weighted metric is independent of all the others |
| R (2) | `Power/WholeMetricNumbers` | The numbers of the complete weighted metric are determined by its values |
| · | `Power/WholeMetricRival` | Power metrics that break exactly one axiom on the count |
| · | `Power/WholeMetricRound` | The complete weighted metric on models of the Round domain |
| · | `Power/WholeMetricTop` | The complete weighted metric with long-term power ∞ at the edge |

### Plays that may never end

What is the metric where situations can recur?

* **Main theorem** `endless_iff_unique` (`Trial/Power/EndlessRec.lean`): The characterisation with exactly one choice of the six numbers.
* **Read first**: `EndlessCut`, `EndlessLimit`, `EndlessMetric`, `EndlessAxioms`; the theorem is in `EndlessRec`.
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| R (10) | `Power/EndlessAxioms` | Axioms for the complete metric where plays may never end |
| R (7) | `Power/EndlessCut` | A hierarchy of models whose plays are cut after some steps |
| · | `Power/EndlessExample` | One of `m` things, again and again |
| P | `Power/EndlessIff` | The axioms characterise the complete metric also where plays never end |
| P | `Power/EndlessKernels` | The steps of the two recursions on a hierarchy |
| R (2) | `Power/EndlessLimit` | Values that may be infinite, and limits of a step that is repeated |
| · | `Power/EndlessLow` | When time runs on, and the note's recursion for long-term power |
| R (1) | `Power/EndlessMetric` | The power of all where counts may be infinite, and the limit of long-term power |
| P | `Power/EndlessRec` | One choice of the six numbers, and the note's recursion for the count |
| R (4) | `Power/EndlessValues` | The metric on cut plays, step by step |

### Births, deaths, and which human lives which life

Who is counted if people are born or die, and does it matter which human lives which life?

* `Births.RanksBy.noSadistic_iff` (`Trial/Power/BirthsMomentTable.lean`): No sadistic conclusion for `b > 0`: exactly for `k = 2^(−ξ b)`.
* `Lives.aggOf_swap_iff` (`Trial/Power/WeightedLives.lean`): When two players may exchange their powers in the weighted metric: if the powers differ, exactly when the players stand for the same number of humans.
* **Read first**: `BirthsMoment` (one moment), `BirthsTime` (over time), `BirthsTimeHier` (on hierarchies); `WeightedLives` for players that stand for several humans.
* Notes: `notes/entities.md`, `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| · | `Power/BirthsMoment` | Births and deaths at one moment, who is counted |
| · | `Power/BirthsMomentMean` | Births and deaths at one moment, the verdicts for the mean |
| · | `Power/BirthsMomentTable` | Births and deaths at one moment, the verdicts for total, critical level and "all" |
| · | `Power/BirthsMomentVerdicts` | Births and deaths at one moment, the tables of the four versions |
| · | `Power/BirthsTime` | Births and deaths over time, who is counted |
| · | `Power/BirthsTimeHier` | Births and deaths over time, on hierarchies |
| · | `Power/BirthsTimeVerdicts` | Births and deaths over time, the verdict table |
| · | `Power/WeightedLives` | Which human lives which life, for players that stand for several humans |
| · | `Power/WeightedLivesOrder` | Two orders of aggregation, with the numbers of humans |

## Power without goals

### One choice with finitely many outcomes

Which axioms that name no goal leave exactly the individual power of the note?

* **Main theorem** `GoalFree.goalFree_iff` (`Trial/GoalFree/Unique.lean`): the characterisation: the five axioms hold exactly for the metrics `power ζ r` with `ζ ≥ 1`, `r ≥ 0`.
* **Read first**: `Situations` states the five axioms, `Unique` has the theorem. `Needed` and `NeededPlans` show which axioms are needed; `Differences` has axioms on which this metric and Klyubin's empowerment part.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| · | `GoalFree/CommonLot` | A lot that everybody sees |
| P | `GoalFree/Complete` | The complete metric without goals |
| R (1) | `GoalFree/Differences` | Power without goals: axioms on which the two metrics part |
| · | `GoalFree/LotStrict` | When a lot is drawn, power falls on average |
| · | `GoalFree/LowPower` | Metrics that take a mean of an order below 0 |
| · | `GoalFree/Needed` | Power without goals: which axioms cannot be left out |
| · | `GoalFree/NeededPlans` | Power without goals: `AxiomMorePlans` cannot be left out |
| · | `GoalFree/OnePlan` | A single plan with an uncertain outcome, and two plans that end in even lots |
| R (3) | `GoalFree/Options` | Numbers of options: what a choice and a lot do to them |
| P | `GoalFree/OptionsMean` | Counting options in the arithmetic mean: the individual power |
| P | `GoalFree/Own` | Power without goals: the note's metric and the five axioms |
| R (22) | `GoalFree/Situations` | Power without goals: situations, and five axioms on them |
| P | `GoalFree/SituationsOk` | Power without goals: the constructions give situations |
| P | `GoalFree/Unique` | Power without goals: five axioms, and one family of metrics |
| P | `GoalFree/UniqueAbove` | Power without goals: no metric on the list counts more than the note |
| P | `GoalFree/UniqueBelow` | Power without goals: no metric on the list counts less than the note |
| P | `GoalFree/UniqueCount` | Power without goals: lots, choices and sure outcomes |
| P | `GoalFree/UniqueForm` | Power without goals: the count behind a metric |
| P | `GoalFree/UniqueScale` | Power without goals: the scale of a seen lot is linear or exponential |
| P | `GoalFree/UniqueSteps` | Power without goals: comparisons, sure outcomes, the scale |
| P | `GoalFree/UniqueTold` | Power without goals: to be told more adds at most a fixed amount |

### Klyubin's empowerment and its regularised version

Which axioms hold exactly for a channel capacity, and how does it compare with individual power?

* **Main theorem** `GoalFree.klyubin_iff` (`Trial/GoalFree/Bits.lean`): the six axioms hold exactly for Klyubin's empowerment.
* **Main theorem** `GoalFree.regAxioms_iff` (`Trial/GoalFree/RegUnique.lean`): the list holds exactly for the regularised versions with `ζ ≥ 1` and `r ≥ 0`.
* **Main theorem** `GoalFree.regKlyubin_le` (`Trial/GoalFree/Regularised.lean`): The entropy-regularised version of Klyubin's empowerment is at most `ζ` times the individual power, in every situation: with volumes, delays and any number of plans.
* **Read first**: `Information` (the capacity of a menu), `Capacity`, `BitsBasics` (six axioms) and `Bits` (they hold for Klyubin's empowerment only); `Regularised`, `RegularisedAxioms`, `RegUnique` for the regularised version.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| P | `GoalFree/Bits` | Power without goals, in bits: six axioms, and one metric |
| P | `GoalFree/BitsAbove` | Power without goals, in bits: at most Klyubin's empowerment |
| R (2) | `GoalFree/BitsBasics` | Power without goals, in bits: six axioms, and menus alone |
| P | `GoalFree/BitsBelow` | Power without goals, in bits: at least Klyubin's empowerment |
| P | `GoalFree/BitsChoice` | Power without goals, in bits: free choices among sure outcomes |
| · | `GoalFree/BitsNeeded` | Power without goals, in bits: which axioms cannot be left out |
| · | `GoalFree/BitsNeededNoise` | Power without goals, in bits: the axiom on changes that nobody steers is needed |
| · | `GoalFree/BitsNeededPlans` | Power without goals, in bits: the axiom on further plans is needed, and so all six are |
| P | `GoalFree/BitsRatio` | Power without goals, in bits: means of powers of a ratio of laws |
| P | `GoalFree/BitsSpread` | Power without goals, in bits: a way to draw the plan so that it stands out |
| R (1) | `GoalFree/Capacity` | Power without goals: Klyubin's empowerment and the five axioms |
| · | `GoalFree/CapacityOrders` | The capacities of the orders `α` of information theory |
| R (1) | `GoalFree/Floor` | How far `regKlyubin ζ r` and `ζ` times the individual power can be apart |
| · | `GoalFree/Guess` | What an observer can guess, in bits |
| R (5) | `GoalFree/Information` | Klyubin's empowerment of a menu |
| R (1) | `GoalFree/PlanCapacity` | The capacity of a menu whose plans have a worth of their own |
| P | `GoalFree/RegAbove` | The regularised version: an upper bound of power |
| P | `GoalFree/RegBasics` | The list of the regularised version: sure outcomes and free choices |
| P | `GoalFree/RegBelow` | The regularised version: a lower bound of power |
| P | `GoalFree/RegCopies` | The regularised version: the same situation many times |
| P | `GoalFree/RegDraws` | The regularised version: a menu imitated by draws |
| P | `GoalFree/RegLots` | The regularised version: a seen lot between two situations |
| P | `GoalFree/RegUnique` | Power without goals: five axioms, and the regularised versions |
| P | `GoalFree/RegWords` | The regularised version: the power of a code |
| R (2) | `GoalFree/Regularised` | The entropy-regularised version of Klyubin's empowerment |
| P | `GoalFree/RegularisedAxioms` | The entropy-regularised version of Klyubin's empowerment meets its list |
| P | `GoalFree/RegularisedLots` | The entropy-regularised version of Klyubin's empowerment: lots and choices |
| · | `GoalFree/RegularisedMore` | The entropy-regularised version of Klyubin's empowerment: further axioms |

### The family between the two metrics

What lies between the regularised version and individual power, and which list of axioms holds for all of it?

* **Main theorem** `GoalFree.family_iff` (`Trial/GoalFree/Family.lean`): The list holds exactly for the family.
* **Read first**: `Between` (the metrics), `Family` (one list for all orders `β`). `Mean…` and `Order…` are lemmas on means of an order.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| · | `GoalFree/Bent` | Individual power as Klyubin's empowerment with chances changed at a price |
| R (3) | `GoalFree/Between` | Metrics between Klyubin's empowerment and individual power |
| · | `GoalFree/BetweenBent` | The whole family as Klyubin's empowerment with chances changed at a price |
| P | `GoalFree/BetweenEnds` | The two ends of the family between Klyubin's empowerment and power |
| P | `GoalFree/BetweenFirst` | The first-order condition for the family of metrics |
| P | `GoalFree/BetweenOrder` | The metrics between Klyubin's empowerment and power grow with their order |
| R (2) | `GoalFree/Family` | One list of axioms for the whole family |
| P | `GoalFree/MeanAbove` | The mean of order β: a bound from one comparison measure |
| P | `GoalFree/MeanBelow` | The mean of order β: at least the options of the metric between the two |
| P | `GoalFree/MeanCentre` | The mean of order β: no more options than the metric between the two |
| P | `GoalFree/MeanCover` | Disjoint sets of one size inside the sets of a family |
| P | `GoalFree/MeanLots` | Seen lots under a mean of order β |
| P | `GoalFree/MeanOrder` | Which orders the mean after a seen lot can have |
| P | `GoalFree/MeanTypes` | The mean of order β: outcomes of finitely many types |
| P | `GoalFree/MeanUnique` | The axioms with the mean of order β single out one family |
| P | `GoalFree/MeanWords` | The mean of order β: disjoint sets of outcomes as the words of a code |
| · | `GoalFree/OrderLoss` | Means of any order: which order, and what a lot costs |
| P | `GoalFree/OrderMeans` | Means of an order, and laws made from laws |
| P | `GoalFree/Orders` | Sums with a mean over the plans |
| · | `GoalFree/OrdersBelow` | Sums with a mean of an order below 1 over the plans |
| P | `GoalFree/OrdersChoice` | Sums with a mean over the plans, over a choice |

### Several rounds, and how well a goal can be read from behaviour

How do the metrics of a whole play compare with the predictability of a goal?

* **Main theorem** `GoalFree.game_chain` (`Trial/GoalFree/RevealingGame.lean`): the chain of the paper, up to the individual power that counts courses.
* **Read first**: `Rounds`, `RoundsCapacity`, then `RevealingGame`.
* Notes: `notes/goal-free.md`, `notes/revealing-goals.md`.

| | module | what it holds |
|---|---|---|
| R (2) | `GoalFree/RevealingGame` | The capacity of the goal-revelation paper is the one of the whole play |
| P | `GoalFree/RevealingPlay` | Plays of the goal-revelation paper: the first round, and a formula for directed information |
| · | `GoalFree/RevealingPower` | The individual power of the goal-revelation paper is the metric with random times |
| · | `GoalFree/Revelation` | How well the outcome predicts the goal |
| R (1) | `GoalFree/Rounds` | Power without goals: several rounds |
| R (1) | `GoalFree/RoundsCapacity` | Klyubin's empowerment over several rounds, also entropy-regularised |

### Random times, plans that may fail, any number of plans

Do the characterisations hold where outcomes come at random times or not at all?

* `GoalFree.prospectAxioms_existsUnique` (`Trial/GoalFree/ProspectsUnique.lean`): The characterisation, for exactly one pair of numbers.
* `GoalFree.prospectOptionAxioms_existsUnique` (`Trial/GoalFree/ProspectsFamilyIff.lean`): The characterisation, for exactly one triple of numbers.
* **Read first**: `Prospects` contains the situations with sure delays as a special case; `ProspectsUnique` has the characterisation, `ProspectsFamily…` the one of the whole family.
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| R (19) | `GoalFree/Prospects` | Power without goals: random times, plans that may fail, any number of plans |
| · | `GoalFree/ProspectsAgree` | Metrics that agree on situations agree for random times |
| · | `GoalFree/ProspectsBits` | Plans that may come to nothing, and the mean in bits |
| P | `GoalFree/ProspectsBounds` | Tools for bounds of the power of a prospect whose outcomes come within a given time |
| R (1) | `GoalFree/ProspectsCount` | The count behind a metric on prospects: names, merging, seen lots |
| · | `GoalFree/ProspectsFamily` | Metrics between Klyubin's empowerment and individual power, for random times |
| · | `GoalFree/ProspectsFamilyAxioms` | The sums of the metrics between Klyubin's empowerment and individual power |
| · | `GoalFree/ProspectsFamilyIff` | The characterisation of the family of metrics for random times |
| · | `GoalFree/ProspectsFamilyLimits` | The family of metrics for random times, and times without a bound |
| · | `GoalFree/ProspectsFamilyList` | The family of metrics for random times meets its list of axioms |
| · | `GoalFree/ProspectsFamilyLoss` | What failing and waiting cost in the family of metrics |
| · | `GoalFree/ProspectsFamilyNeeded` | Which axioms of the family on prospects cannot be left out |
| · | `GoalFree/ProspectsFamilyOrder` | How the family of metrics on prospects depends on its order |
| · | `GoalFree/ProspectsFamilyPeople` | Several persons and the long run, with the family of metrics on prospects |
| P | `GoalFree/ProspectsFixed` | Situations among the prospects |
| P | `GoalFree/ProspectsLoss` | What a plan that may come to nothing costs, and choices among such plans |
| · | `GoalFree/ProspectsNeeded` | Power without goals, with random times: three axioms that cannot be left out |
| · | `GoalFree/ProspectsNeededList` | A list without redundant axioms, for groups with prospects and for moves with random times |
| · | `GoalFree/ProspectsNeededPeople` | No axiom on several persons can be left out, for prospects |
| · | `GoalFree/ProspectsNeededPlans` | Power without goals, with random times: `AxiomMorePlans` cannot be left out |
| · | `GoalFree/ProspectsNet` | Prospects with fixed times are close to situations |
| P | `GoalFree/ProspectsOwn` | The note's metric meets the five axioms on prospects |
| R (1) | `GoalFree/ProspectsPeople` | Several persons and the long run, with random times |
| P | `GoalFree/ProspectsRepeat` | A prospect again and again: factors that do not matter |
| R (1) | `GoalFree/ProspectsRounds` | Several rounds with random times |
| · | `GoalFree/ProspectsRows` | Sums over rows of chances that need not add up to 1 |
| P | `GoalFree/ProspectsSandwich` | The count of a prospect between two multiples of the note's count |
| · | `GoalFree/ProspectsSlots` | Slots of time |
| P | `GoalFree/ProspectsUnique` | The five axioms on prospects force the note's metric, also for random times |

### Any set of outcomes

What remains if the outcomes form any measurable space?

* `GoalFree.wideAxioms_existsUnique` (`Trial/GoalFree/WideForm.lean`): And for one pair of numbers only.
* `GoalFree.bounded_existsUnique` (`Trial/GoalFree/WideIff.lean`): … and for exactly one choice of the two numbers.
* **Read first**: `Wide`, `WideForm`, `WideFinite` (finitely many outcomes as a special case), `WideBeyond` (where the five axioms are not enough).
* Notes: `notes/goal-free.md`.

| | module | what it holds |
|---|---|---|
| · | `GoalFree/Wide` | Power without goals: any number of outcomes |
| · | `GoalFree/WideBeyond` | Power without goals: where five axioms are not enough |
| · | `GoalFree/WideBounded` | Power without goals: wide prospects with a finite volume and bounded densities |
| · | `GoalFree/WideCells` | Power without goals: finite descriptions of a space of outcomes |
| · | `GoalFree/WideExample` | Power without goals: placing a marker on a line |
| · | `GoalFree/WideFinite` | Power without goals: finite prospects among the wide ones |
| · | `GoalFree/WideFive` | Power without goals: the five axioms for any number of outcomes |
| · | `GoalFree/WideForm` | Power without goals: the axioms for any number of outcomes force the formula |
| · | `GoalFree/WideIff` | Power without goals: five axioms for any number of outcomes |
| · | `GoalFree/WideNoise` | Power without goals: a change of the outcome that nobody steers, for any number of outcomes |
| · | `GoalFree/WideNow` | Power without goals: prospects with one plan and without a wait |
| · | `GoalFree/WideOps` | Power without goals: the constructions for any number of outcomes |
| · | `GoalFree/WideUpper` | Power without goals: no more power than the metric |
| · | `GoalFree/WideWaits` | Power without goals: random times split off the outcome |

### Several persons, hierarchies, the complete metric

Do axioms that name no goal leave exactly the complete metric of the note, on every hierarchy?

* **Main theorem** `hier_iff_unique` (`Trial/GoalFree/HierComplete.lean`): The characterisation with exactly one choice of the numbers.
* **Read first**: `People` (several persons), `HierOutlook` (what a person has before them in a hierarchy), `HierComplete` (the theorem).
* Notes: `notes/goal-free.md`, `notes/hierarchy-metric.md`.

| | module | what it holds |
|---|---|---|
| R (7) | `GoalFree/HierComplete` | The complete metric on hierarchies of models, characterised without goals |
| · | `GoalFree/HierEndless` | The axioms without goals where plays may never end |
| · | `GoalFree/HierEndlessUnique` | The axioms without goals where plays may never end: one choice of the six numbers |
| · | `GoalFree/HierNeeded` | Nothing can be left out of the shorter list for the characterisation on hierarchies |
| R (6) | `GoalFree/HierOutlook` | The outlook of a player in a hierarchy of models |
| R (1) | `GoalFree/Outlook` | What one person has before them, in general |
| R (8) | `GoalFree/People` | Several persons, each with a situation of their own |
| P | `GoalFree/PeopleForm` | The power of all, characterised without goals |
| P | `GoalFree/PeopleMetrics` | The power of all for the three lists on one human |
| · | `GoalFree/PeopleNeeded` | No axiom on several persons can be left out |
| · | `GoalFree/PeopleNeededLists` | No axiom on several persons can be left out, for the other lists on one human |
| · | `GoalFree/Veil` | Chance for one human and inequality between humans |

## A pool of candidate axioms

### One choice: outcomes, volumes, channels, options

Which axioms from the literature on choice and information hold for the metric of the note, and for which numbers?

* **Read first**: `Menus` first; each file starts with a table of its axioms and verdicts.
* Notes: `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| · | `AxiomPool/AddBits` | A metric that adds up bits |
| R (1) | `AxiomPool/Channels` | The pool of axioms without goals: outcomes seen through a channel |
| · | `AxiomPool/ChannelsCoordinates` | The pool of axioms without goals: a continuum of outcomes in other coordinates |
| · | `AxiomPool/ChannelsEnds` | The pool of axioms without goals: does only the end count? |
| R (1) | `AxiomPool/ChannelsLoss` | The pool of axioms without goals: lost outcomes and noise |
| · | `AxiomPool/ChannelsMeaning` | The pool of axioms without goals: what the number means |
| · | `AxiomPool/ChannelsMixtures` | The pool of axioms without goals: chance, seen and unseen |
| R (1) | `AxiomPool/ChannelsNumbers` | The pool of axioms without goals: numbers of outcomes and of options |
| · | `AxiomPool/ChannelsSplit` | The pool of axioms without goals: outcomes split by lot, and names |
| R (8) | `AxiomPool/Menus` | The pool of axioms: what one person can bring about |
| · | `AxiomPool/Options` | The pool of axioms: freedom of choice, more options |
| · | `AxiomPool/OptionsActs` | The pool of axioms: whether the own act counts |
| · | `AxiomPool/OptionsActsMore` | Three more verdicts where goals read the own act |
| · | `AxiomPool/OptionsApart` | The pool of axioms: options that are drawn apart |
| · | `AxiomPool/OptionsChance` | The pool of axioms: no choice, luck, and chance before a choice |
| · | `AxiomPool/OptionsDifference` | When the note's metric counts only what the choice changes |
| · | `AxiomPool/OptionsGoals` | The pool of axioms: options and the goals behind them |
| · | `AxiomPool/OptionsLemmas` | The pool of axioms: freedom of choice, lemmas |
| · | `AxiomPool/OptionsNamed` | The pool of axioms: options whose own act is a part of the waypoint |
| · | `AxiomPool/OptionsNamedMore` | The pool of axioms: more on options whose own act is a part of the waypoint |
| · | `AxiomPool/OptionsPrevent` | To attain and to prevent, with volumes and times |
| · | `AxiomPool/OptionsRedundant` | The pool of axioms: options that make each other redundant |
| · | `AxiomPool/OptionsWidths` | The pool of axioms: prevention, best options, and what a choice changes |
| · | `AxiomPool/Others` | The pool of axioms: freedom of choice when others move too |
| P | `AxiomPool/OthersGames` | The pool of axioms: examples with a second player, and the power of groups |
| R (1) | `AxiomPool/OthersGoals` | The pool of axioms: humans and goals without influence, links and delays |
| · | `AxiomPool/OthersJoined` | Players who join, with the humans they stand for |
| · | `AxiomPool/ShortList` | A short list of axioms that singles out the formula for one round |
| · | `AxiomPool/ShortListMenus` | A short list of axioms that names no goal |
| · | `AxiomPool/ShortListNeeded` | The short list: each axiom is needed, the range `ζ > 1`, several rounds |
| R (1) | `AxiomPool/Volumes` | The pool of axioms: volumes behind a channel |

### Several decisions in a row

The same for games of several rounds.

* **Read first**: `Trees` and `Rounds` first. `GeneralRounds…` states the axioms of one round for games of several rounds; those for one round follow (`onOneRound`).
* Notes: `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| · | `AxiomPool/GeneralRounds` | The pool of axioms without goals: from one round to several |
| · | `AxiomPool/GeneralRoundsChange` | The pool of axioms without goals: a small change of the chances of a game |
| · | `AxiomPool/GeneralRoundsChannels` | The pool of axioms without goals: channels in a game of several rounds |
| · | `AxiomPool/GeneralRoundsEnds` | The pool of axioms without goals: a metric that counts complete plays |
| · | `AxiomPool/GeneralRoundsNumbers` | The pool of axioms without goals: numbers of ends and of ways in a game |
| · | `AxiomPool/GeneralRoundsSplit` | The pool of axioms without goals: split and separate landings in a game |
| · | `AxiomPool/KeepOpen` | The pool of axioms: keeping options open |
| · | `AxiomPool/Recursion` | The pool of axioms: courses of events with chance |
| · | `AxiomPool/RecursionLemmas` | The pool of axioms: tools for the axioms on courses of events with chance |
| · | `AxiomPool/RecursionVerdicts` | The pool of axioms: courses of events with chance, verdicts |
| · | `AxiomPool/Rewriting` | The pool of axioms: rewriting a game, and symmetric positions |
| · | `AxiomPool/Rounds` | The pool of axioms: several rounds, recursion and horizon |
| · | `AxiomPool/RoundsAfter` | The pool of axioms: one game after another |
| · | `AxiomPool/RoundsBehaviour` | The pool of axioms: how the person would act |
| · | `AxiomPool/RoundsCopies` | The pool of axioms: copies of states, and records of choices |
| · | `AxiomPool/RoundsPlans` | The pool of axioms: plans for several rounds |
| · | `AxiomPool/RoundsSeeing` | The pool of axioms: seeing what chance did |
| · | `AxiomPool/RoundsTime` | The pool of axioms: waiting |
| · | `AxiomPool/RoundsTogether` | The pool of axioms: two games at the same time, over several rounds |
| R (1) | `AxiomPool/Trees` | The pool of axioms: several decisions in a row |

### Several people, time and chance

Which axioms on equity, on time and on risk hold for which order of aggregation?

* **Read first**: `Orders` states the three orders of aggregation. `GeneralLives`, `GeneralTimes`, `GeneralStretches`, `GeneralStretchLaws` and `GeneralBirths` state axioms for every prospect with chance; the ones for sure courses (`Transfers`, `Trades`, `Stretches`, `OverTime`, …) follow.
* Notes: `notes/axiom-pool.md`.

| | module | what it holds |
|---|---|---|
| · | `AxiomPool/AcrossHumans` | Own long-term power, humans who are not concerned, and numbers |
| · | `AxiomPool/Agree` | When the three orders agree, and two inequalities |
| · | `AxiomPool/Chance` | The pool of axioms: chance |
| · | `AxiomPool/ChanceFates` | The pool of axioms: common fates, equal worlds, groups side by side |
| · | `AxiomPool/ChanceHumans` | The pool of axioms: chance and several humans |
| · | `AxiomPool/ChanceLemmas` | The pool of axioms: tools for the axioms on chance and time |
| · | `AxiomPool/Compare` | Comparing the three orders |
| · | `AxiomPool/FutureLives` | The pool of axioms: equity for the future, for the orders that begin with lives |
| · | `AxiomPool/FutureRates` | The pool of axioms: the future and own rates of discounting |
| · | `AxiomPool/GeneralBirths` | The pool of axioms in general: births and deaths with time and chance |
| · | `AxiomPool/GeneralLives` | The pool of axioms in general: whole lives with chance |
| · | `AxiomPool/GeneralStretchLaws` | The pool of axioms in general: stretches of time by chance |
| · | `AxiomPool/GeneralStretches` | The pool of axioms in general: stretches of time and the future, with chance |
| · | `AxiomPool/GeneralTimes` | The pool of axioms in general: time, with chance |
| · | `AxiomPool/LaterLives` | Power now and later, and lives that begin later |
| · | `AxiomPool/Newborn` | The pool of axioms: births, deaths and trades with those who come later |
| · | `AxiomPool/Orders` | The pool of axioms: humans, time and chance, in three orders |
| · | `AxiomPool/OrdersCompared` | The three orders of adding up, compared |
| · | `AxiomPool/OverTime` | The pool of axioms: time |
| · | `AxiomPool/OwnTrade` | Moving power within one's own life |
| · | `AxiomPool/Stretches` | The pool of axioms: stretches of time |
| · | `AxiomPool/Trades` | Trades: who pays with later power for present power |
| · | `AxiomPool/TradesChance` | Trades where only chance makes a difference |
| · | `AxiomPool/TradesLives` | Trades, for the orders that go through the lives |
| · | `AxiomPool/Transfers` | Transfers of power between humans |
| · | `AxiomPool/TransfersLives` | Transfers of own long-term power |
| · | `AxiomPool/TwoWorlds` | Two small worlds in which the orders can be told apart |

## Rules of the robot

### Families of rules, from axioms

Which axioms leave a soft rule with penalties for a decline of long-term power or of steerability?

* **Main theorem** `Constrained.severalForm_iff_unique` (`Trial/Rules/SeveralFormIff.lean`): The axioms hold exactly for the rules of the form, each with exactly one choice of its numbers.
* **Read first**: `ConstrainedFamily` (what is read at one state), `SeveralForm` (several constraints at once), `SeveralFormIff` (the theorem); `PlayBounds` goes from one choice to a whole play.
* Notes: `notes/constrained-rules.md`.

| | module | what it holds |
|---|---|---|
| P | `Rules/ConstrainedAxioms` | Candidate axioms on rules constrained by long-term power |
| · | `Rules/ConstrainedContinuity` | A true level excludes continuity |
| · | `Rules/ConstrainedCounter` | Counterexamples on two and three actions |
| · | `Rules/ConstrainedDecline` | Two more axioms on the constrained rule: lost levels and expected declines |
| · | `Rules/ConstrainedDoor` | The rule whose reference is its own long-term power: the door |
| · | `Rules/ConstrainedExclusion` | True level against independence of the choice: exclusion theorems |
| · | `Rules/ConstrainedExist` | The rule whose reference is its own long-term power: a solution exists |
| P | `Rules/ConstrainedFacts` | Facts about the family of rules constrained by long-term power |
| R (3) | `Rules/ConstrainedFamily` | Rules constrained by long-term power: the family, and what is read at one state |
| P | `Rules/ConstrainedForm` | The exponential form with a separate shortfall term, at a given reference |
| · | `Rules/ConstrainedFormIndep` | The characterisation of the form as an equivalence, and which axioms it needs |
| P | `Rules/ConstrainedFormNames` | That names do not matter follows from the other axioms of the form |
| P | `Rules/ConstrainedGuarantee` | What the constrained rule guarantees for long-term power, at one state |
| · | `Rules/ConstrainedNumbers` | Weight, penalty and net score at high and at low references |
| · | `Rules/ConstrainedPriority` | Strict priority of long-term power, continuity, and assistance |
| · | `Rules/ConstrainedShape` | The fourteen axioms do not force the exponential form |
| · | `Rules/ConstrainedVerdictsFamily` | Verdicts that hold for every version of the reference |
| · | `Rules/ConstrainedVerdictsNo` | Which axioms each version of the reference fails |
| · | `Rules/ConstrainedVerdictsNoFun` | Which axioms the references that are given by a function fail |
| · | `Rules/ConstrainedVerdictsYes` | Which axioms each version of the reference meets |
| P | `Rules/LinearOn` | Linear systems on a finite set of situations |
| · | `Rules/Losses` | How the losses of several people are charged together |
| R (2) | `Rules/PlayBounds` | From one choice to a whole play |
| R (6) | `Rules/SeveralForm` | Several constraints at once: the form of the rule |
| P | `Rules/SeveralFormIff` | Several constraints at once: converse, unique numbers, independence |
| P | `Rules/SeveralGuarantee` | Several constraints: how much the rule can lose at one choice |
| · | `Rules/SeveralMargin` | Several constraints: how the factors read the margin |
| · | `Rules/SeveralOrder` | The order that reads shares only, and how strict a rule is |
| · | `Rules/SeveralOrderForm` | The finite penalty, characterised |
| · | `Rules/SeveralPlay` | Several constraints over a whole play |
| · | `Rules/SeveralPriority` | Several constraints: one strictly before another |
| · | `Rules/SeveralRepeat` | No protection for ever without a memory |
| · | `Rules/SeveralVersions` | Several constraints near the critical level: what excludes what, and two versions |

### What long-term power is compared with

A decline from which level: the present one, the one at the start, the greatest that some action leaves?

* `Constrained.step_iff` (`Trial/Rules/RefAxiomsTime.lean`): Theorem (carried references without a unit).
* `Constrained.present_iff` (`Trial/Rules/RefAxiomsTime.lean`): The present level: a carried reference is never below and never above the present level exactly if it is, after any steps, the last level.
* **Read first**: `ReferenceVersions` and `RefAxioms` state versions and axioms; `ReferenceRound` and `ReferenceWhole` use them in one round and in a whole model.
* Notes: `notes/constrained-rules.md`.

| | module | what it holds |
|---|---|---|
| · | `Rules/RefAxioms` | Axioms on the reference of a rule constrained by long-term power |
| · | `Rules/RefAxiomsDecline` | The total decline with any reference |
| · | `Rules/RefAxiomsExclusion` | Which axioms on a reference exclude each other |
| · | `Rules/RefAxiomsFollow` | What a reference cannot do that is the level under some choice |
| · | `Rules/RefAxiomsForm` | Means of several levels that shift with them: the form |
| · | `Rules/RefAxiomsGate` | A gate with three positions, with the paper's metric |
| · | `Rules/RefAxiomsGateStays` | With the paper's metric the gap of the reference stays |
| · | `Rules/RefAxiomsGroups` | The soft mean as a reference, characterised by groups that keep their size |
| · | `Rules/RefAxiomsGroupsIndep` | The axioms of the soft mean are independent of each other |
| · | `Rules/RefAxiomsImagined` | The power only version of the reference, characterised |
| · | `Rules/RefAxiomsIndep` | The axioms for the own versions and for power only: which are needed |
| · | `Rules/RefAxiomsJoin` | Joining two levels: soft maximum, maximum, and their mirror images |
| · | `Rules/RefAxiomsLevel` | The level that was set earlier, characterised as a reference |
| · | `Rules/RefAxiomsMap` | References that read levels only, as functions of the menu and the levels |
| · | `Rules/RefAxiomsOneMenu` | Groups that keep their size: the reference on one menu |
| · | `Rules/RefAxiomsOwn` | The own versions of the reference, characterised |
| · | `Rules/RefAxiomsSeparate` | Two separate choices at once, and the reference |
| · | `Rules/RefAxiomsSeparateMore` | More references for which separate choices add up |
| · | `Rules/RefAxiomsSoftMax` | The soft maximum, the best and the worst action meet the two-step axioms |
| · | `Rules/RefAxiomsSoftMean` | The soft mean and the plain mean as references |
| · | `Rules/RefAxiomsTime` | References that are carried over time, and the start value |
| · | `Rules/RefAxiomsTwoSteps` | The soft maximum as a reference, characterised by a choice in two steps |
| · | `Rules/RefAxiomsTwoStepsIndep` | The two-step axioms are independent of each other: four examples |
| · | `Rules/RefAxiomsVerdicts` | Verdicts on references: soft maximum, soft mean, the level set earlier |
| · | `Rules/RefAxiomsVerdictsOwn` | Verdicts on references: the own versions and power only |
| · | `Rules/RefAxiomsWild` | The two-step axioms are independent of each other |
| P | `Rules/ReferenceDecline` | The expected decline of long-term power over a whole play |
| · | `Rules/ReferenceFacts` | Facts on the versions of the reference |
| · | `Rules/ReferenceIdle` | States at which the robot's action has no effect |
| R (3) | `Rules/ReferenceRound` | The choice at a state of a Round model |
| · | `Rules/ReferenceRoundDoor` | The door as a model of the Round domain |
| · | `Rules/ReferenceRoundDoorThree` | Three solutions in a Round model |
| P | `Rules/ReferenceRoundLocal` | The metric at later states does not read the choice at a state |
| · | `Rules/ReferenceStart` | Versions that read the start state |
| · | `Rules/ReferenceStartDoor` | The versions in the whole model of the door |
| · | `Rules/ReferenceStartExist` | One equation for one number: the versions that read the start state |
| · | `Rules/ReferenceStartVerdicts` | Verdicts on the start version of the reference in whole models |
| P | `Rules/ReferenceVersions` | Versions of the reference of a rule constrained by long-term power |
| R (1) | `Rules/ReferenceWhole` | Rules at one state, followed in a whole model |
| · | `Rules/ReferenceWholeCont` | Long-term power depends continuously on the whole behaviour |
| P | `Rules/ReferenceWholeInduction` | Backward induction for a rule at one state |
| P | `Rules/ReferenceWholeLP` | The paper's metric in whole models |
| · | `Rules/ReferenceWholeVersions` | The versions of the reference in whole models |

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
| · | `Rules/ProposalBoundsParts` | What each restraint of the proposed rule guarantees |
| P | `Rules/ProposalBrouwer` | The proposed rule has a solution for every continuous version |
| · | `Rules/ProposalCont` | The quantities of the proposed rule depend continuously on the behaviour |
| · | `Rules/ProposalDegree` | The sum of the contributions to harm is a degree of responsibility |
| R (1) | `Rules/ProposalDegreeAux` | Least likelihoods in the tree of a play |
| P | `Rules/ProposalDegreeNodes` | The nodes of the tree of a play |
| · | `Rules/ProposalExample` | An example for the proposed rule: tea or salad |
| · | `Rules/ProposalExampleChoice` | Tea or salad: the choice probabilities |
| · | `Rules/ProposalExampleColumns` | Tea or salad: the columns for utility, prevention and harm |
| · | `Rules/ProposalExampleKept` | Tea or salad: the bounds of a whole play in numbers |
| · | `Rules/ProposalExampleOwn` | Tea or salad: the robot's own levels at the start |
| · | `Rules/ProposalExamplePick` | Tea or salad: which of the two solutions is picked |
| · | `Rules/ProposalExampleStrict` | Tea or salad: a risk is not strict causation |
| · | `Rules/ProposalExampleTable` | Tea or salad: the table of the example |
| · | `Rules/ProposalExampleTwo` | Tea or salad: the user's formula has two solutions |
| P | `Rules/ProposalExists` | A behaviour that follows the proposed rule exists |
| P | `Rules/ProposalHarm` | The contributions to harm, summed over a play |
| · | `Rules/ProposalHarmLate` | The second reading of the contribution to harm depends on the later self |
| · | `Rules/ProposalKnown` | Three more readings of the contribution to harm |
| · | `Rules/ProposalKnownDegree` | Three more degrees of responsibility where the humans decide |
| · | `Rules/ProposalKnownRule` | The proposed rule with any contribution to harm that does not read the policy |
| R (2) | `Rules/ProposalLocal` | What the quantities of the proposed rule read |
| · | `Rules/ProposalOneChoice` | The second reading of the contribution to harm as a degree of one decision |
| · | `Rules/ProposalPick` | The proposed rule with own levels: one more sentence leaves exactly one behaviour |
| · | `Rules/ProposalRange` | The ranges of the quantities of the proposed rule |
| · | `Rules/ProposalRefs` | Versions of the two references in the proposed rule |
| · | `Rules/ProposalStrict` | Strict causation and the contributions to harm |
| R (1) | `Rules/ProposalTree` | The play of the proposed rule as a decision tree |
| · | `Rules/ProposalTreeWF` | The tree of a play is well formed |
| P | `Rules/ProposalWorst` | Contributions to harm for the worst that people may do |
| R (2) | `Rules/ProposalWorstDegree` | The third reading of the contribution to harm is a degree of responsibility |
| · | `Rules/ProposalWorstRule` | The proposed rule with the third reading of the contribution to harm |
| R (4) | `Rules/ProposalWorstTree` | The tree of a play in which the humans decide |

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
| · | `Rules/Damage` | What the robot is charged with for a harm: the axioms behind the first reading |
| · | `Rules/DamageExample` | A dilemma: two harms, and at one state one of them must happen |
| · | `Rules/DamageRule` | The proposed rule with several harms |
| · | `Rules/DamageSeveral` | Several harms: charged one by one, or together |
| · | `Rules/Overseers` | The proposed rule with several overseers |
| · | `Rules/OverseersExample` | Two overseers and a switch: what each version of the rule notices |
| · | `Rules/OverseersGroup` | Several overseers: one is enough, or together |
| · | `Rules/Principals` | Several principals at one choice: one sum, or a lottery between their own rules |
| · | `Rules/PrincipalsRule` | The proposed rule with several principals |
| · | `Rules/PrincipalsSay` | Several principals at one choice: what exaggerating gains, and what everybody is assured of |
| · | `Rules/PrincipalsWorst` | Several principals at one choice: the worst off first |
| · | `Rules/ProposalPlus` | The proposed rule with further parts |
| · | `Rules/Solo` | Small plays in which the robot alone decides |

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
| · | `Rules/HierDamage` | Several harms, on a hierarchy of models |
| R (2) | `Rules/HierDegree` | Contributions to harm on a hierarchy of models are degrees of responsibility |
| · | `Rules/HierExample` | The robot's rules on a hierarchy of models: an example with two models |
| R (5) | `Rules/HierOwn` | Limits set by the robot's own present level, on a hierarchy of models |
| R (3) | `Rules/HierPeople` | Plays on a hierarchy of models in which the humans may do several things |
| R (5) | `Rules/HierPlay` | What the proposed rule guarantees over a whole play on a hierarchy of models |
| · | `Rules/HierPlayExample` | The bound over a whole play: the hypotheses can be met |
| · | `Rules/HierPlus` | The proposed rule with further parts, on a hierarchy of models |
| · | `Rules/HierPrincipals` | The proposed rule with several principals, on a hierarchy of models |
| R (18) | `Rules/HierProposal` | The proposed rule of the robot on a hierarchy of models |
| R (9) | `Rules/HierRounds` | A hierarchy of models as a model in rounds |
| R (7) | `Rules/HierRule` | The robot's rule on a hierarchy of models: exactly one policy fits its own consequences |
| · | `Rules/HierSum` | The avoidable part of the chance of harm, on a hierarchy of models |
| R (3) | `Rules/HierWorst` | What a robot can guarantee on a hierarchy of models, whatever the humans do |
| · | `Rules/HierWorstRule` | The proposed rule on hierarchies of models, with contributions to harm by what people may do |
| R (3) | `Rules/StepRule` | Soft rules that are computed state by state, on any set of states |

### The note's rule where situations recur

Does some behaviour fit its own consequences where a play may never end, and is it the only one?

* **Main theorem** `OpenHier.steady_exists` (`Trial/Rules/EndlessRuleExists.lean`): Where situations recur, some policy is consistent with the note's rule.
* **Read first**: `EndlessRule`, `EndlessRuleExists`, `EndlessRuleOne` (when there is exactly one), `EndlessRuleThree` (when there may be three).
* Notes: `notes/weighted-metric.md`.

| | module | what it holds |
|---|---|---|
| · | `Rules/EndlessRoom` | A room that the robot may leave: the smallest play in which a situation recurs |
| R (10) | `Rules/EndlessRule` | The note's rule where situations recur |
| P | `Rules/EndlessRuleCont` | The numbers of the metric depend continuously on the robot's policy, where situations recur |
| · | `Rules/EndlessRuleCut` | The note's rule for plays that are cut off later and later |
| · | `Rules/EndlessRuleEnds` | Where plays end, the rule for recurring situations is the rule that is known already |
| · | `Rules/EndlessRuleExample` | Where situations recur, three policies may be consistent with the note's rule |
| · | `Rules/EndlessRuleExampleCut` | Which consistent policy the plays that are cut off lead to |
| P | `Rules/EndlessRuleExists` | Where situations recur, some policy is consistent with the note's rule |
| · | `Rules/EndlessRuleHelp` | Where situations recur: power that feeds on itself, three consistent policies with `β = η` |
| · | `Rules/EndlessRuleOne` | Where situations recur: exactly one consistent policy if `β ≤ η` and the robot has no hand in power |
| · | `Rules/EndlessRuleSwing` | Plays that are cut off later and later need not have a limit |
| · | `Rules/EndlessRuleThree` | Where situations recur: for every `β > η` there may be three consistent policies |

### Aspirations instead of maximisation

Can a robot meet an aspiration, a set of acceptable values, without maximising anything?

* **Main theorem** `Aspiration.guarantee` (`Trial/Aspiration/RuleGuarantee.lean`): the guarantee (plan Section 5.11, test case 2): if the aspiration meets the feasibility set at `x₀`, some history-dependent policy on the menu of the free movers has its value at `x₀` in the aspiration.
* **Main theorem** `Aspiration.exists_rule_of_sourceDetermined` (`Trial/Aspiration/RuleRepair.lean`): the repair of the intended claim (`ExistsPropagatingRule` with `SourceDetermined G`): if the pre-event state of a move determines its source, there is one rule on the menus, with aspiration sets as labels, that propagates every non-empty aspiration inside a self-supporting family of convex sets, ….
* **Read first**: `Rule`, `RuleGuarantee`; `SetValued` for several goals at once.
* Notes: `notes/aspiration.md`.

| | module | what it holds |
|---|---|---|
| R (10) | `Aspiration/Rule` | The aspiration rule as a decision rule with memory |
| · | `Aspiration/RuleCounter` | Aspiration labels do not carry the source of a move |
| · | `Aspiration/RuleExists` | The statement `exists_rule`, and why it is weaker than its name |
| P | `Aspiration/RuleGuarantee` | The guarantee of the aspiration rule |
| R (3) | `Aspiration/RulePropagates` | A rule that propagates its aspirations inside a family |
| P | `Aspiration/RuleRepair` | Repairs of the claim that a propagating rule exists |
| R (9) | `Aspiration/SetValued` | The set-valued recursion with explicit stages |
| · | `Aspiration/SetValuedCounter` | The two hypotheses of Lemma 1 are needed |
| · | `Aspiration/SetValuedJoint` | One state policy for a joint feasible point |
| · | `Aspiration/SetValuedLemma1` | Lemma 1 of the aspiration paper |
| · | `Aspiration/SetValuedMarkov` | The value of a state policy, and pure state policies |
| P | `Aspiration/SetValuedSplit` | The splits of an aspiration exist |

### Decision rules, and policy models of AI players

Which axioms force the power law or the exponential rule, and which policy does the evaluation expect of an AI player?

* `luceForm_iff` (`Trial/Power/DecisionForms.lean`): (T1): with at least three actions, the rules that meet (D2), (D3) and (D4) on admissible data are exactly the Luce rules with positive weights.
* `certEquiv_metric_iff` (`Trial/Power/CertEquivConsistent.lean`): The metric at a random successor: on the rescaled scale the long-term power is itself a certainty equivalent, `L(s) = −(1/κ) log₂ E 2^(−κ T)` with `κ = ηρ` and `T` the power of the trajectory from `s` on, for every `ρ` (`notes/normalisation.md`, Section 2.2).
* **Read first**: `DecisionAxioms`, `DecisionForms`, `PolicyModel`; `CertEquiv` for rules that read laws of long-term power.
* Notes: `notes/phase-b-decision-rules.md`, `notes/phase-b-policy-model.md`, `notes/phase-b-certainty-equivalents.md`, `notes/robot-policy-bases.md`.

| | module | what it holds |
|---|---|---|
| · | `Power/AdversaryPlayers` | The worst case over whom? Two versions of the adversarial basis |
| P | `Power/CertEquiv` | Certainty equivalents of laws of `L` |
| · | `Power/CertEquivConsistent` | Which certainty equivalent agrees with the long-term power metric |
| · | `Power/CertEquivRule` | Decision rules that read laws of `L` through a certainty equivalent |
| R (8) | `Power/DecisionAxioms` | Candidate axioms on decision rules |
| R (1) | `Power/DecisionForms` | The Luce forms of a decision rule, and Luce's theorem |
| · | `Power/DecisionFormsClosed` | Decision rules that may give an action the probability 0 |
| P | `Power/DecisionFormsCost` | Which axioms force the power law and the exponential rule |
| · | `Power/DecisionFormsLaw` | The forms (a), (b), (c) of question B2 as rules on laws of `L` |
| · | `Power/DecisionVerdicts` | Which decision rule meets which axioms |
| P | `Power/DecisionVerdictsLaw` | The forms (a), (b), (c) of question B2 against the axioms |
| · | `Power/DecisionVerdictsTwo` | The characterisations fail for two actions |
| R (2) | `Power/PolicyModel` | Decision rules, tie rules and policy models of the AI players |
| · | `Power/PolicyModelBinding` | Binding later choices gains nothing |
| · | `Power/PolicyModelChange` | The change to a harmful policy, with a probability per unit of time |
| · | `Power/PolicyModelChangeBinding` | Binding and the worst alternative under the switching basis |
| · | `Power/PolicyModelChangeLaws` | What the switching basis with a probability per unit of time does |
| · | `Power/PolicyModelCommit` | Commitments: restricted availability gains nothing |
| · | `Power/PolicyModelCommitForm` | Commitments as a component of the state |
| · | `Power/PolicyModelFlagForm` | The two forms of the switching basis agree |
| · | `Power/PolicyModelJoint` | The joint backward induction under two policy models |
| · | `Power/PolicyModelRoundSwitch` | The switch flag of the Round domain and of event game forms |
| · | `Power/PolicyModelRoundSwitchData` | The data of the switching basis on the Round domain |
| · | `Power/PolicyModelRoundSwitchEvil` | The change to an adversary on the Round domain |
| · | `Power/PolicyModelRoundSwitchLevels` | The paper's levels under the switching basis on the Round domain |
| · | `Power/PolicyModelRoundSwitchPath` | Level L: the change is not on the path |
| · | `Power/PolicyModelRoundSwitchRounds` | The switching basis on the Round domain, round by round |
| · | `Power/PolicyModelRoundSwitchValues` | The values of the switching basis on the Round domain |
| · | `Power/PolicyModelSwitch` | The policy model that might turn harmful: the switching basis |
| · | `Power/PolicyModelTree1` | Tree 1: binding gains under the actual policy |
| · | `Power/PolicyModelTree1Change` | Tree 1 under the switching basis with a positive probability |
| · | `Power/PolicyModelTree1Commit` | Tree 1: a commitment gains under the adversarial basis |
| · | `Power/PolicyModelVolume` | The tie rule by action volume, and the limit of soft rules |

## The axioms of the EMPO paper

### The objects that the axioms speak of

Which data does a metric read, and on which domain?

* **Read first**: Most of these definitions are in the library now; what is left here are tests of their shape and helpers.
* Notes: `notes/model-design.md`, `notes/what-belongs-where.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `CoreSketch/Views` | Type-level sketches: the tree view |
| · | `GameTheoryBridge` | Trial bridge into GameTheory |
| · | `Models/Discount` | The metric's weights (step 4 of the batch) |
| · | `Models/GoalExamples` | A goal about goals, and the special goal types |
| · | `Models/Goals` | Goals (step 5 of the batch) |
| · | `Models/Humans` | The modeller's record of the other players (step 6 of the batch) |
| R (7) | `Models/Inputs` | What an evaluation takes (step 6 of the batch) |
| · | `Power/Bases` | Robot-policy bases of C and of L |
| · | `Power/Data` | Helpers of the power strand, Assumption A, and the record of the toy model |
| · | `Power/Objects` | The abstract objects of the power metrics (step 8 of the batch) |
| · | `Power/Operations` | The operations on models that the axioms speak about |
| · | `Power/OperationsProdCounter` | The counter-instance of `IsRound.ProdNextWaypointAt` over a semiring that is not commutative |
| · | `Power/Round` | The Round domain (step 7 of the batch) |
| · | `Power/RoundCopy` | The copying by round count |
| · | `Power/Shape` | The shape tests of plan task 2.1 (f) |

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
| · | `Power/Axioms/Counters` | Three findings against the first theorems of individual power |
| · | `Power/Axioms/Duration` | The levels T and L weighted by duration |
| · | `Power/Axioms/Findings` | The findings of part (e) as statements |
| · | `Power/Axioms/FirstIP34E` | Parts 3 and 4 of Proposition 2, corrected, proved: `FirstTheoremIP34E` (step T6) |
| · | `Power/Axioms/FirstIPVerdict` | Verdicts on `FirstTheoremIP` and `FirstTheoremIP4S` (Proposition 2 on the Round domain) |
| · | `Power/Axioms/FirstIPVerdictUncond` | The verdicts on `FirstTheoremIP` and `FirstTheoremIP4S` without named hypotheses |
| · | `Power/Axioms/FirstIPVerdictZ` | Formula (2) for relevant humans from its two forms: the last step of the proof |
| · | `Power/Axioms/FirstIPVerdictZCap` | On `coverageDomain` every real number is a capability |
| · | `Power/Axioms/FirstIPVerdictZEmpty` | `FirstTheoremIPZRel` and its repair `FirstTheoremIPZRelRec` hold emptily |
| · | `Power/Axioms/FirstIPVerdictZFaithful` | Proposition 2 on the general layer, repaired: components that the product represents faithfully |
| · | `Power/Axioms/FirstIPVerdictZGadget` | The gadget for `FirstTheoremIPZFaithful` |
| · | `Power/Axioms/FirstIPVerdictZMain` | `FirstTheoremIPZFaithful`: the wait, the two functions, and the theorem |
| · | `Power/Axioms/FirstIPVerdictZProof` | The proof of `FirstTheoremIPZFaithful` |
| · | `Power/Axioms/FirstIPVerdictZRec` | A repair of `FirstTheoremIPZRel`: the coverage domain with the laws of the record |
| · | `Power/Axioms/FirstIPVerdictZSat` | The hypotheses of `FirstTheoremIPZFaithful` are met: formula (2) is equivalent to them |
| · | `Power/Axioms/FirstIPVerdictZSub` | Why `ParFaithful` asks matched own movers and no waits inside events |
| · | `Power/Axioms/FirstIPVerdictZWait` | (I6-D) for movers that are not relevant contradicts the separable form |
| · | `Power/Axioms/FirstLNecPaper` | The EMPO paper's formulas meet the hypotheses of `firstL_forms_not_selected` |
| · | `Power/Axioms/FirstPRound` | First theorems of the level P on the Round domain, many humans: the false claim (step X6) |
| · | `Power/Axioms/FirstPRoundPaper` | The claim `FirstTheoremPRoundMean` refuted with the EMPO paper's objects (step X6) |
| · | `Power/Axioms/FirstTRound` | The first theorem of the level T on the Round domain: the claim of step X8 |
| · | `Power/Axioms/FirstTheorems` | The representation results Q1 to Q3 as named hypotheses, and the statements of the # first theorems of Phase A |
| R (1) | `Power/Axioms/Paper` | The formulas of the EMPO paper as abstract objects, and two counter-models |
| P | `Power/Axioms/PaperC` | The EMPO paper's capability satisfies (C1a) to (C6a) on the Round domain |
| · | `Power/Axioms/PaperP` | The aggregates of the form `−ld ∑ f(I_h)` (step W10) |
| · | `Power/Axioms/PaperT8b` | The EMPO paper's objects against (T8b-h) and (L5b-h) |
| · | `Power/Axioms/Parallel` | The axioms of part (e) on the general layer: (I7) on the parallel evolution, and the # forms with content of (I6), (I7) and (P8) there |
| · | `Power/Axioms/SumForm` | The sum form `ldSumIP C φ` against the level I (step U6) |
| · | `Power/Embedding` | The embedding theorem: the paper's acyclic form, and the paper's capability |
| · | `Power/EmbeddingOcc` | The embedding theorem, level L: the occupation sum over an ordered field |
| · | `Power/I6nI2aNot` | The claims `FindingI6nI2aSM` and `FindingI6nI2aTick` are false as they stand |
| · | `Power/IPPointwise` | Individual power, pointwise from the GAC values |
| · | `Power/IPPointwiseGen` | Individual power, pointwise, for any goal set |
| · | `Power/IPPointwiseLog` | Individual power of a goal set over the reals, as a relation |
| · | `Power/IPPointwiseRound` | Individual power, pointwise: the statements on the Round domain |
| · | `Power/LPBellman` | The Bellman equation of long-term power for `ρ = 1`: names and the paper's objects |
| · | `Power/LevelCEnd` | The level-C claims with the steps read at the end of the event |
| · | `Power/LevelCSelection` | The selection of the level-C form on the SemiMarkov and Tick domains |
| · | `Power/LimitI` | Limit statements for the composition axiom (I7) |
| · | `Power/LimitPTL` | Limit statements for the composition axioms of the levels P, T and L |
| · | `Power/P5aExpClaims` | (P5a) with (A-P) leaves `f` exponential: the claims, proved, and their sharp forms |
| · | `Power/PaperResultsCor1` | Corollary 1 of the EMPO paper for any initial level of individual power |
| · | `Power/PaperResultsMenuNearest` | The optimal size of a menu is not always the nearest integer to the peak |
| · | `Power/Z2Empty` | (Z2) and (P8-Z) on the Tick and the SemiMarkov domain hold emptily |
| · | `Power/Z2EmptyEnd` | (Z2) and (P8-Z) under the axioms of the level C hold emptily |
| · | `Power/Z2Match` | (I7-Z) and (P8-Z) asked only where the capabilities multiply: statements |
| · | `Power/Z2MatchEnd` | The claims with the suffix `End` and with (I7-Zm), (P8-Zm) |
| · | `Power/Z2MatchEndMap` | A capability changed by a function: devices for `TickZ2CDtEndMatch` |
| · | `Power/Z2MatchEndMean` | Formula (2) with (I7-Zm) gives the power form; the claim `TickP8ZCDtEndMatch` |
| · | `Power/Z2MatchEndModel` | The claims `…EndMatch` are not empty |
| · | `Power/Z2MatchEndNot` | `TickZ2CDtEndMatch` is false |
| · | `Power/Z2MatchEndRescale` | What holds under the hypotheses of `TickZ2CDtEndMatch`: formula (2) for a changed capability |
| · | `Power/Z2MatchEndStrict` | (P8-Zm) is strictly weaker than (P8-Z) on the Tick domain |
| · | `Power/Z2MatchGen` | (I7-Z) and (P8-Z) on the general layer: the same gap, and the variant of (P8-Z) |
| · | `Power/Z2MatchGenMore` | (P8-Zf) on the general layer is met by formula (2), and what fails in the pair against (P8-Z) |
| · | `Power/Z2MatchModel` | The hypotheses of the claims with (I7-Zm) and (P8-Zm) hold together |
| · | `Power/Z2MatchProof` | The claims with (I7-Zm) and (P8-Zm): proofs, and the disproof without the sign condition |

### Moves that take time: the SemiMarkov and the Tick domain

The same where moves have durations.

* **Main theorem** `smFirstTheoremGACEnd_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level C, SemiMarkov domain: `smFirstTheoremGACEnd` without a named hypothesis.
* **Main theorem** `smFirstTheoremIPC01` (`SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`): The first theorem of the level I with (C01) [proved]: `smFirstTheoremIPC01Static` with the static multiples `smStaticMultiples` of the level C.
* **Main theorem** `smFirstTheoremPSum_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level P, SemiMarkov domain: `smFirstTheoremPSum` without a named hypothesis.
* **Main theorem** `smFirstTheoremTEv_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level T, SemiMarkov domain: `smFirstTheoremTEv` without a named hypothesis.
* **Main theorem** `smFirstTheoremLEv_uncond` (`SafeAgents/Power/Axioms/UncondQ1.lean`): Level L, SemiMarkov domain: `smFirstTheoremLEv` without a named hypothesis.
* **Read first**: `SemiMarkovModel`, `TickModel`, `SMLevels`; `SMSplit…` and `SMInst…` treat ways to split a wait.
* Notes: `notes/semi-markov-domain.md`, `notes/tick-domain.md`, `notes/phase-a-g-semimarkov.md`.

| | module | what it holds |
|---|---|---|
| · | `Power/SMCounter` | The counter-models of the claims of `Trial/Power/SMLevels.lean` |
| · | `Power/SMCounterP4` | `SMFirstTheoremPWeighted` is false |
| · | `Power/SMCounterWF` | The weighted log-sum form with (P4a) on well-formed models |
| · | `Power/SMFirstIP` | The separable and the logarithmic form of the level I on the SemiMarkov domain |
| · | `Power/SMFirstIPPow` | The power form of the inner function on the SemiMarkov domain |
| · | `Power/SMFirstPC01` | The first theorems of the level P on the SemiMarkov domain with (C01) |
| · | `Power/SMFirstPSumWF` | The log-sum form with (P4a) on well-formed models |
| · | `Power/SMFirstTEv` | The first theorems of the level T per event from the realisation per event |
| · | `Power/SMIPC01` | The first theorem of the level I with (C01), from static multiples |
| · | `Power/SMInstClaims` | The claims of the level T under the instant reading (wave 11), disproved |
| · | `Power/SMInstTCoupled` | Which coupling of a split makes the instant reading of P non-empty on waits |
| · | `Power/SMInstTCoupledEx` | The coupled splits of a wait, a variant without paths and one with a path |
| · | `Power/SMLevels` | The first theorems of the levels I, P, T and L on the SemiMarkov domain |
| · | `Power/SMSplitGoal` | A goal-coupled split of waits |
| · | `Power/SMSplitGoalCover` | The goal-coupled repairs, from the weak coverage of the split with the record |
| · | `Power/SMSplitGoalGac` | The weak coverage of the split with the record |
| · | `Power/SMSplitGoalSit` | The split with the pulled-back record of the humans |
| · | `Power/SMSplitGoalUnit` | The repairs of the goal-coupled split, side by side |
| · | `Power/SMSplitGoalVerdict` | The verdicts on the goal-coupled split of waits |
| · | `Power/SemiMarkovExamples` | Examples of the SemiMarkov domain |
| · | `Power/SemiMarkovModel` | The SemiMarkov domain as a type, and the operations that change states |
| · | `Power/SemiMarkovReadings` | The readings of part (e) on the SemiMarkov domain |
| · | `Power/TickExamples` | Examples of the Tick domain |
| · | `Power/TickModel` | The Tick domain as a type, and the operations that change states |
| · | `Power/TickReadings` | The readings of part (e) on the Tick domain |

### Goals as trajectories: which count of possibilities

If a goal is a course of events, which weighted count of courses do the axioms leave?

* **Main theorem** `firstTheoremCountTree` (`SafeAgents/Power/Axioms/CountTreeFirst.lean`): `FirstTheoremCountTree` holds: with `countG_form` the realised rule (`countRecAt_rule`) is the local rule of `V_θ` (`n2CountTheta_localRule`), and the two counts agree by induction on the rank.
* **Main theorem** `firstTheoremCountGraph` (`SafeAgents/Power/Axioms/CountGraph.lean`): `FirstTheoremCountGraph` holds: on 𝒟₀ the count is `V_θ` (`firstTheoremCountTree`); at a state of a graph, by induction on the rank, the pairs are those of `V_θ`, every such multiset is realised on 𝒟₀ (`countReal_gen`; a lone successor has the aim probability 1, `RoundModel.aimProb_only`), and ….
* **Main theorem** `firstTheoremCountKinds` (`Trial/Power/CountKindThm.lean`): `FirstTheoremCountKinds` holds: `firstTheoremCountKindRule` gives a discount and an exponent for each kind, and `kind_one_exponent` makes the exponents agree.
* **Read first**: `TrajCount` (the count), `TrajCountAxioms`, `CountKind…` (events of several kinds), `CountInfo…` (partial observability).
* Notes: `notes/phase-b-trajectory-count.md`, `notes/goals.md`.

| | module | what it holds |
|---|---|---|
| · | `Power/CountAct` | Step G6 of the bridge, weights on actions |
| · | `Power/CountActLink` | Step G6, the split at any action and depth, and the link to the Round models |
| · | `Power/CountActModel` | Step G6 on a model of one state, and the aim probability with several robots |
| · | `Power/CountActTree` | Step G6, the count with volumes on actions on a whole tree |
| · | `Power/CountInfo` | Step G4, partial observability: world states as waypoints |
| P | `Power/CountInfoB4` | Question B4: REC leaves no choice of the events of a trajectory goal |
| · | `Power/CountInfoBelief` | Step G4: the count of the observed sequences meets REC on beliefs |
| · | `Power/CountInfoBlind` | Step G4: REC alone gives the paths of world states |
| · | `Power/CountInfoC1` | Step G4: (C1) and N2 with full information force the count of the observed sequences |
| · | `Power/CountInfoCell` | Step G4: the count that REC alone selects |
| · | `Power/CountInfoChain` | Step G4: chain models with an observation map |
| · | `Power/CountInfoFork` | Step G4: the two observation maps on the fork |
| · | `Power/CountInfoLinear` | Step G4: for `ζ = 1` the count of the observed sequences meets REC |
| · | `Power/CountInfoObs` | Step G4, partial observability: observed states as waypoints |
| · | `Power/CountInfoPaths` | Step G4: sequences of goals as paths of the graph |
| · | `Power/CountInfoRec` | Step G4: REC and (C1) with observed states as waypoints force `ζ = 1` |
| · | `Power/CountInfoTree` | Step G4: the tree of all sequences of labels |
| R (6) | `Power/CountKind` | Events of different kinds, 2: a rule for each kind of event |
| R (2) | `Power/CountKindExp` | Events of different kinds, 3: (C1) forces one exponent for all kinds |
| · | `Power/CountKindRobots` | Events of different kinds, 5: several robots that act at once |
| · | `Power/CountKindSplit` | Events of different kinds, 1: a round played in two sub-rounds |
| · | `Power/CountKindSplitCount` | Events of different kinds, 1: the counts of a round played in two sub-rounds |
| R (1) | `Power/CountKindThm` | Events of different kinds, 4: the characterisation |
| · | `Power/CountRand` | Step G5 of the bridge, random waits |
| · | `Power/CountRandCap` | Step G5, the capability axiom read through `E a^(ζD)` |
| · | `Power/CountRandSplit` | Step G5, the split of a random wait |
| · | `Power/CountSM` | Step G3 of the bridge on SemiMarkov models with durations: the statements |
| · | `Power/CountSMCounts` | Step G3 on SemiMarkov models: the counts with a wait as counts on models |
| · | `Power/CountSMFirst` | Step G3 of the bridge on SemiMarkov models with durations: the characterisation |
| · | `Power/CountSMReadings` | Step G3 on SemiMarkov models: D-t meets the axioms, the per-state count does not |
| · | `Power/CountSMUnique` | Step G3 on SemiMarkov models: the count is D-t |
| · | `Power/CountTree` | The bridge G0 on the domain of trees with singleton goals (step (g) of plan task 3.8) |
| · | `Power/TrajCount` | The weighted trajectory count and its agreement theorem (Phase B, task 3.2 (b)) |
| · | `Power/TrajCountAgree` | The agreement theorem of the weighted trajectory count (Phase B, task 3.2 (b)) |
| · | `Power/TrajCountAxioms` | The axioms of the EMPO paper for the weighted trajectory count |
| · | `Power/TrajCountAxiomsNot` | Axioms of the EMPO paper that the weighted trajectory count does not satisfy |
| · | `Power/TrajCountGoalAxioms` | The axioms of the EMPO paper for a goal set with volumes |
| · | `Power/TrajCountGraph` | The graph of the waypoints of a game form |
| · | `Power/TrajCountListed` | The counts of listed goals are one quantity |
| · | `Power/TrajCountPower` | The weighted trajectory count and individual power, `2^(I_h) = V_h` |
| · | `Power/TrajCountReal` | Contributions with a real exponent, and the agreement theorem over ℝ (Phase B, task 3.2) |
| · | `Power/TrajCountRound` | The weighted trajectory count is the weighted count of the Round domain |
| · | `Power/TrajCountRoundPower` | The count of the Round domain realises the weighted trajectory count |
| · | `Power/TrajCountSmallTrees` | The weighted trajectory count on two small trees |
| · | `Power/TrajCountTree` | The weighted trajectory count on a tree is the count of the state goals |
| · | `Power/TrajCountTreeModel` | The hypotheses of the tree theorems hold on the trees of the Round domain |

### Renaming, and the order of simultaneous events

Do the metrics ignore names, and the order in which simultaneous moves are written?

* **Read first**: `Relabel`, `RelabelModels`; `Models/Reorder`.
* Notes: `notes/power-axiomatics.md`.

| | module | what it holds |
|---|---|---|
| · | `Models/Reorder` | Reordering hidden sub-moves within an event |
| · | `Models/ReorderChain` | The laws of the waypoint chain |
| · | `Models/ReorderClosure` | The reordering of hidden sub-moves as a relation |
| · | `Models/ReorderGoals` | The capability of a goal under reorderings of hidden sub-moves |
| · | `Models/ReorderMetrics` | Linear metrics under reorderings of hidden sub-moves |
| · | `Models/ReorderPerm` | Every order of a simultaneous event is a reordering |
| · | `Models/ReorderSwap` | Models that differ by swapped pairs, and their waypoint chains |
| · | `Power/Relabel` | Relabelling of models, signatures and game forms |
| · | `Power/RelabelCountW` | Relabelling on the Round domain, counts on graphs and counts with masses |
| · | `Power/RelabelLevels` | Invariance under relabelling on the general layer, levels I, P, T, L |
| · | `Power/RelabelModels` | Relabelling of profiles, joint policies, goal sets, records and world models |
| · | `Power/RelabelModelsClosure` | The relations of relabelling are reflexive, symmetric and transitive |
| · | `Power/RelabelPath` | Relabelling of moves, histories and path laws |
| · | `Power/RelabelReader` | A capability object that is not invariant under relabelling |
| · | `Power/RelabelRound` | Relabelling on the Round domain, the levels C, I and P |
| · | `Power/RelabelRoundClosure` | Relabelling on the Round domain, closure of the relation |
| · | `Power/RelabelRoundCount` | Relabelling on the Round domain, the count |
| · | `Power/RelabelRoundTL` | Relabelling on the Round domain, the levels T and L |
| · | `Power/RelabelSM` | Relabelling on the SemiMarkov domain |
| · | `Power/RelabelTick` | Invariance under relabelling on the Tick domain |
| · | `Power/RelabelTraj` | The weighted trajectory count is invariant under relabelling |
| · | `Power/RelabelUnique` | A model has exactly one relabelled model along given bijections |

### Two plays side by side

What is the product of two models, with rounds, clocks or ticks?

* **Read first**: `Relations`, `Clocks`, `Product`, `SemiMarkovProduct`, `TickProduct`; the others are counter-models.
* Notes: `notes/parallel-evolution.md`.

| | module | what it holds |
|---|---|---|
| · | `Parallel/Clocks` | The parallel product of forms whose waits are clocks or instants |
| · | `Parallel/Examples` | Examples of the parallel product over ℚ |
| · | `Parallel/OffMenu` | A believed policy off the menu: the counter-model of the static capability of the race product |
| · | `Parallel/OriginalCap` | The original waypoint-ending pair-capability claim |
| · | `Parallel/Product` | The independent parallel evolution: the race product |
| · | `Parallel/Relations` | The parallel product: the Round domain, sampling, and (I7) on `parA` |
| · | `Parallel/SemiMarkovProduct` | The parallel products on the SemiMarkov domain |
| · | `Parallel/StuckEvent` | A component that stops in the middle of an event: the counter-model of the race product |
| · | `Parallel/SubMoveWait` | A wait inside an event: the counter-model of the repaired (PE2) on the race product |
| · | `Parallel/TickProduct` | The parallel products on the Tick domain |
| · | `Parallel/UnitDiscount` | The unit-discount domain and the original pair-capability claim |

## Steerability

### Prevention along a path

How well can an overseer prevent things step by step, against the best that is possible?

* **Main theorem** `Steerability.eventProp3a` (`Trial/Steer/EventProp3.lean`): Proposition 3 (a) for goals read event by event: the capability of a greedy overseer is at most the optimal one.
* **Read first**: `Sequential` (goals of prevention for whole paths), `EventCells`, `EventCap`, `EventGreedy` (read event by event).
* Notes: `notes/steerability.md`.

| | module | what it holds |
|---|---|---|
| · | `Steer/EventAgree` | Goals read event by event and goals read move by move |
| R (2) | `Steer/EventCap` | The capability of a prevention goal read event by event |
| R (5) | `Steer/EventCells` | Trajectory prevention goals event by event, the definitions |
| · | `Steer/EventChain` | The greedy recursion of a chain of steps (steerability note, Proposition 3; task 4.5) |
| · | `Steer/EventChainPow` | The greedy recursion of a chain with integer and real powers (Proposition 3; task 4.5) |
| · | `Steer/EventEx` | Exact examples of goals read event by event |
| R (2) | `Steer/EventGreedy` | The greedy overseer for goals read event by event |
| · | `Steer/EventImage` | The note's sequential model with goals read event by event |
| · | `Steer/EventLaw` | The law of one event and the recursion from event to event |
| · | `Steer/EventLiteral` | The greedy recursion with the state at the next waypoint |
| P | `Steer/EventMove` | One move with an optimising mover (task 4.5, ruling 52), technical lemmas |
| · | `Steer/EventObserve` | What the overseer has to observe for goals read event by event |
| P | `Steer/EventProp3` | Proposition 3 of the steerability note for goals read event by event |
| · | `Steer/EventSteer` | Steerability with goals read event by event |
| R (3) | `Steer/Sequential` | Steerability over trajectory prevention goals |
| · | `Steer/SequentialAttain` | The optimum over trajectory prevention goals is attained |
| P | `Steer/SequentialAux` | Steerability over trajectory prevention goals, auxiliary lemmas |
| · | `Steer/SequentialBounds` | Laws and bounds of the note's sequential model |
| · | `Steer/SequentialCount` | Proposition 3 (b), (c), (d) at count level |
| · | `Steer/SequentialExact` | The exact capability satisfies the note's recursions |
| P | `Steer/SequentialImage` | The values of the image of the note's model as an event game form |
| · | `Steer/SequentialProp3` | Proposition 3 on the layered model, parts (a) and (e), and R_0 = \|G\| |
| · | `Steer/SequentialReal` | Proposition 3 (c) and (d) over ℝ |
| · | `Steer/SequentialWorst` | The worst-path product on the image of the note's model |

### One robot

Which axioms leave the prevention steerability of one robot?

* **Main theorem** `Steerability.prop1b` (`Trial/Steer/StrategicForm.lean`): Proposition 1(b) of the note, in bits, in both directions: with the unit `S [1/2] = −1` the factor is 1.
* **Read first**: `Strategic` (definitions), `StrategicForm`; `StrategicJoint…`, `StrategicNull…`, `StrategicProp…` follow the propositions of the steerability note.
* Notes: `notes/steerability.md`.

| | module | what it holds |
|---|---|---|
| R (4) | `Steer/Strategic` | Steerability in the strategic setting |
| · | `Steer/StrategicDiscount` | Discounting the attainment steerability |
| R (1) | `Steer/StrategicForm` | The form of one robot's prevention steerability |
| · | `Steer/StrategicFormAtt` | The form of one robot's attainment steerability |
| · | `Steer/StrategicFormAttCont` | Continuity is not needed for the attainment form |
| · | `Steer/StrategicFormPref` | The exponents in Proposition 1 of the steerability note |
| · | `Steer/StrategicFreeRobot` | Free robots; Propositions 7(b) and 8(a) on them |
| · | `Steer/StrategicIndep` | Independent behaviours on the strategic setting |
| · | `Steer/StrategicJoint` | Proposition 8(b), (c) of the steerability note |
| · | `Steer/StrategicJointEx` | The command bottleneck and the shared coin |
| · | `Steer/StrategicJointNoise` | Noise in another robot, and the range of Proposition 8(c) |
| · | `Steer/StrategicJointPrev` | Proposition 9(b), (c) of the steerability note, general settings |
| · | `Steer/StrategicJointPrevEx` | The prevention values of the bottleneck and the shared coin |
| · | `Steer/StrategicJointPrevMono` | Joint-cell prevention is never harder than a robot's own prevention |
| · | `Steer/StrategicJointPrevProd` | Proposition 9(b), (c) of the steerability note, product fleets and independence |
| · | `Steer/StrategicJointPrevSim` | Proposition 9(c) of the steerability note, the value of the simultaneous goals |
| P | `Steer/StrategicLists` | List lemmas for steerability in the strategic setting |
| · | `Steer/StrategicNull` | The null axiom and attainment goals |
| · | `Steer/StrategicNullEx` | The attainment steerability with and without the null axiom |
| · | `Steer/StrategicNullPrev` | The null axiom and prevention goals |
| · | `Steer/StrategicNullPrevAdd` | The null axiom with single-goal additivity, prevention goals |
| · | `Steer/StrategicObs` | Which lists of steerabilities a fleet can have |
| · | `Steer/StrategicObsModel` | The overseer as the player of a power model |
| · | `Steer/StrategicProdCoord` | The robots of a product fleet keep their capabilities |
| · | `Steer/StrategicProdLaw` | The product law of a product fleet |
| · | `Steer/StrategicProp7b` | Proposition 7(b) of the steerability note |
| · | `Steer/StrategicProp8` | Proposition 8(a) of the steerability note |
| P | `Steer/StrategicProps` | Propositions 2, 7(c), 9(a) and equation (16) of the steerability note |
| · | `Steer/StrategicRange` | Which capabilities and which values a robot can have |
| · | `Steer/StrategicSupp` | The laws of a strategic setting at the outcomes that occur |
| · | `Steer/StrategicUncomp` | Proposition 6 of the steerability note, uncompensability |

### A fleet of robots

Which axioms leave the aggregate over several robots, with kinds and with weights?

* **Main theorem** `Steerability.fleet_iff` (`Trial/Steer/StrategicFleetSuff.lean`): The characterisation of F with the unit fixed: if in addition a single robot of steerability 1 has the aggregate 1, the functional is `fleet ξ` itself.
* **Main theorem** `Steerability.kindForm_iff` (`Trial/Steer/StrategicKinds.lean`): The characterisation for robots of several kinds: a functional on fleets of robots with a kind and a steerability has the form with one requirement for each kind iff it satisfies the axioms and is, for a single robot of a fixed kind, additive up to a constant.
* **Main theorem** `Steerability.kind_sP8_iff` (`Trial/Steer/StrategicKinds.lean`): (sP8) for a robot of every kind leaves no weights (finding on Proposition 14 of the note): if the aggregate of a single robot of any fixed kind is additive in its steerability, then the aggregate is the anonymous F, up to a positive factor.
* **Main theorem** `Steerability.powerWeight_iff` (`Trial/Steer/StrategicPower.lean`): Proposition 15 from axioms, in both directions: a functional on fleets of robots with a power in `P` and a real steerability is `−(κ/ξ) log₂ ∑_r 2^(−ξ (S_r − κ′ I_r))` with `κ, ξ > 0` and `κ′ ≥ 0` iff it satisfies the fleet axioms with the power as the kind (`KindAxioms`), a single robot of more ….
* **Read first**: `StrategicFleetAxioms`, `StrategicFleetSuff`, `StrategicKinds`, `StrategicPower`.
* Notes: `notes/steerability.md`.

| | module | what it holds |
|---|---|---|
| R (9) | `Steer/StrategicFleetAxioms` | The axioms for the fleet aggregate F |
| · | `Steer/StrategicFleetIndep` | The six axioms of the fleet aggregate F are independent |
| P | `Steer/StrategicFleetNec` | The axioms imply the form of the fleet aggregate |
| P | `Steer/StrategicFleetSep` | Fleet functionals of separable form and the fleet axioms |
| P | `Steer/StrategicFleetShift` | The shift law of a fleet functional |
| P | `Steer/StrategicFleetSuff` | The characterisation of the fleet aggregate F |
| P | `Steer/StrategicFleetZero` | The fleet axioms for values at most 0 |
| · | `Steer/StrategicFleetZeroCont` | Continuity is not needed for values at most 0 |
| P | `Steer/StrategicFleetZeroNec` | The characterisation of F⁰ on values at most 0 |
| R (4) | `Steer/StrategicKinds` | The fleet axioms for robots of several kinds |
| P | `Steer/StrategicPower` | Weights by power |
| P | `Steer/StrategicWeight` | Fleet aggregation without anonymity: the weighted aggregate |
| · | `Steer/StrategicWeightNec` | The fleet axioms without anonymity give the weighted aggregate |
| · | `Steer/StrategicWeightSize` | The weighted aggregate for fleets of one size |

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
| · | `Resp/ApplyCheck` | A model on which the theorems of task 4.2 are checked by computation |
| · | `Resp/ApplyDominant` | No responsibility along a dominant plan, on unfolded models |
| · | `Resp/ApplyGroups` | The responsibility of two groups together on unfolded models |
| · | `Resp/ApplyNode` | Every possible decision draw is a node of the tree view |
| P | `Resp/ApplyPlay` | Plays and leaves of the tree view; no responsibility without an own decision |
| · | `Resp/ApplyReach` | Every node of the tree view can be reached without changing the play after it |
| · | `Resp/ApplyReading` | The variants 1 and 3 read in the closed model |
| · | `Resp/ApplyRecall` | Complete information of a group, in the model and in the tree view |
| · | `Resp/ApplySafe` | Responsibility that a group can avoid, on unfolded models |
| · | `Resp/ApplyVariants` | The axioms of the library for the variants 0 to 4 on unfolded models |
| R (1) | `Resp/ApplyVoid` | No responsibility voids on models without uncertainty |
| · | `Resp/Embed` | The embedding of a tree of the responsibility library into an event game form |
| · | `Resp/EmbedRenaming` | Tools for the round trip |
| · | `Resp/EmbedRoundTrip` | The round trip gives the tree back up to renaming |
| · | `Resp/Examples` | Embedded library examples and evaluated degrees |
| · | `Resp/Recall` | The recall predicates of an event game form |
| · | `Resp/RecallCheck` | A check of perfect group recall and the toy as a separating example |
| R (8) | `Resp/Unfold` | The unfolding into the responsibility library's own trees |
| · | `Resp/UnfoldAt` | The likelihood from a node is a conditional probability in the closed model |
| P | `Resp/UnfoldAttain` | Every resolution of the unfolded tree belongs to a resolution per history |
| R (5) | `Resp/UnfoldClosed` | The closed model of the unfolding, with ambiguity resolved per history |
| · | `Resp/UnfoldCore` | The unfolded tree and the core's path law |
| P | `Resp/UnfoldLike` | The likelihoods of the unfolded tree are those of the closed model |
| P | `Resp/UnfoldMark` | The probability of reaching a node of a tree, and events that mark a node |
| P | `Resp/UnfoldParts` | Partial histories and the parts of one move of the unfolding |
| · | `Resp/UnfoldPerState` | Resolution of ambiguity per history and per draw differ |
| · | `Resp/UnfoldProfile` | The unfolded tree and the path law of a profile |
| · | `Resp/UnfoldReach` | The probabilities of reaching the nodes of the unfolded tree |
| P | `Resp/UnfoldRes` | The resolution of the unfolded tree that belongs to a resolution per history |

### Moves without probabilities, and groups that act as one

What is a value if the chances of a move are unknown, and what can a group do that shares its information?

* `Groups.pooling_adds_nothing_iff` (`Trial/Groups/Pooling.lean`): When pooling adds nothing: a characterisation.
* **Read first**: `Ambiguity/WorstCase`, `Ambiguity/Hidden`, `Groups/Pooling`.
* Notes: `notes/ambiguity.md`, `notes/groups.md`.

| | module | what it holds |
|---|---|---|
| · | `Ambiguity/ForwardEx` | Responsibility and the place of an ambiguity: two examples |
| · | `Ambiguity/Hidden` | Ambiguity about whole trajectories: one hidden choice at the start |
| · | `Ambiguity/PowerEx` | Power under ambiguity: three versions that differ |
| · | `Ambiguity/RobustEx` | A policy that is best against ambiguity now need not be best later |
| · | `Ambiguity/WorstCase` | Ambiguity: the worst case is computed state by state |
| · | `Groups/GroupInfoEx` | Groups of agents: what a group cannot tell apart, an example |
| · | `Groups/Pooling` | Groups of agents: own information and pooled information |
| · | `Groups/PoolingEx` | Groups of agents: the coin example |

## Beliefs and inference

### What an AI player remembers and believes

When is the memory of an AI player a posterior, and when do two AI players agree?

* **Main theorem** `Mind.agree_iff_propOn` (`Trial/Mind/ShareAgree.lean`): agreement, characterised (first reading): two AI players with one likelihood hold the same posterior after every shared record of positive probability under *both* priors iff the priors are proportional, without division, on each set of hypotheses that some record leaves possible.
* **Read first**: `Belief`, `BeliefExact`, `ShareAgree`.
* Notes: `notes/mind.md`, `notes/updating-axioms.md`.

| | module | what it holds |
|---|---|---|
| R (13) | `Mind/Belief` | The AI player's memory and its updating rules |
| P | `Mind/BeliefExact` | A Bayes filter is a belief given the memory |
| P | `Mind/BeliefFactor` | The own policy factors out of the filter |
| P | `Mind/BeliefMarkov` | The state with the memory is Markov |
| P | `Mind/BeliefOcc` | The fibres of the occupation measure are the filter |
| P | `Mind/BeliefPath` | The occupation measure and the filter in the law of the paths |
| · | `Mind/BeliefRecall` | Perfect recall on route I with the view as the memory |
| · | `Mind/Embedded` | An embedded AI player |
| · | `Mind/HypothesesEx` | Hidden hypotheses: exact examples over ℚ |
| · | `Mind/HypothesesMean` | Model uncertainty in the aggregate: two applications of one metric |
| · | `Mind/HypothesesReal` | Model uncertainty in the aggregate: the count with a real exponent |
| R (4) | `Mind/ShareAgree` | Two AI players that share all data: when their posteriors agree |
| · | `Mind/ShareEvent` | Sharing between two AI players, stated with the filter |
| · | `Mind/ShareEventEx` | Sharing between two AI players: one small model, exact over ℚ |

### Models inside models

Does a model code that may contain itself have exactly one value?

* **Main theorem** `Mind.fixedPoint_model_existsUnique` (`Trial/Mind/CodeFixedPointModel.lean`): (fixed-point construction) codes that may contain themselves have exactly one value, if inner values are discounted: if in the meaning of every code the expected total weight on inner values is at most `q < 1`.
* **Read first**: `Code`, `CodeInner`, `CodeFixedPointModel`.
* Notes: `notes/mind.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Mind/Code` | Model codes |
| · | `Mind/CodeDepth` | The nesting depth of codes, and orders by the horizon |
| · | `Mind/CodeFinite` | Finitely many reachable beliefs, memories and codes |
| P | `Mind/CodeFixedPoint` | MARKED fixed-point construction for models that contain themselves |
| · | `Mind/CodeFixedPointEx` | Examples for codes that refer to codes, and to themselves |
| R (2) | `Mind/CodeFixedPointModel` | MARKED fixed-point construction, for codes with a meaning |
| R (2) | `Mind/CodeInner` | Linear values that read the values of inner models |
| · | `Mind/CodeOrder` | Which references between codes allow inner models to be evaluated |

### Assistance games

Can an assistance game be solved with the belief as the robot's memory?

* **Main theorem** `CIRL.cirlStep_exact_rule` (`Trial/CIRL/BeliefPost.lean`): the posterior rule is exact in the assistance game: under every rule of the AI player on its memory, the memory written by `cirlStep` from the prior is a posterior of the label.
* **Main theorem** `CIRL.Kitchen.reduction_rounds` (`Trial/CIRL/KitchenBelief.lean`): the reduction at the start, for every number of rounds: with the history (C0) and with the tilted belief (C1a) as the robot's memory, the value of the belief form at the start of `n` rounds is the mean over the prior of the values of the two labels.
* **Read first**: `Utility`, `Belief`; `Kitchen` is the worked example.
* Notes: `notes/assistance-games.md`.

| | module | what it holds |
|---|---|---|
| R (18) | `CIRL/Belief` | The AI player's belief about the label, the belief form and route A |
| P | `CIRL/BeliefAlg` | Weighted lists behind the reduction of the belief value |
| P | `CIRL/BeliefDefect` | The defect of a memory as a posterior |
| P | `CIRL/BeliefMean` | The value of the belief form is the mean of the values of the labels |
| R (1) | `CIRL/BeliefPost` | The posterior rule is exact |
| R (44) | `CIRL/Kitchen` | The kitchen, an assistance game with four movers |
| P | `CIRL/KitchenBelief` | The kitchen as a decision process on beliefs, for any number of rounds |
| R (8) | `CIRL/Utility` | Utility goals, the label, the prior and the values of an assistance game |

### Active inference, and how to be satisfied with enough

How do the forms of the expected free energy compare, and what does a rule guarantee that stops at enough?

* **Main theorem** `Mind.bayes_believesSuccessors` (`Trial/Mind/Inference.lean`): `bayes` believes only successors.
* **Main theorem** `Mind.classicalEFE_le_sum_cost` (`Trial/Mind/InferenceRealJensen.lean`): classical at most sophisticated (Jensen): for one fixed behaviour with exact beliefs the classical expected free energy is at most the mean of the costs at the beliefs.
* **Read first**: `Inference`, `InferenceReal…`, `Satisfice`.
* Notes: `notes/active-inference.md`, `notes/aspiration.md`.

| | module | what it holds |
|---|---|---|
| R (11) | `Mind/Inference` | Active inference for any updating rule |
| · | `Mind/InferenceBayes` | `bayes` with the own action as an input, and the linear form |
| · | `Mind/InferenceCounter` | A fixed procedure whose sophisticated value is not its linear value |
| · | `Mind/InferenceFixed` | The linear form of a fixed procedure |
| · | `Mind/InferenceFuel` | The horizon of the sophisticated recursion, at the readings of moves |
| P | `Mind/InferenceOcc` | The occupation measure and linear metrics |
| P | `Mind/InferenceReal` | The expected free energy with the real logarithm, 1: the risk term |
| · | `Mind/InferenceRealHuman` | The expected free energy with the real logarithm, 3: a person with a goal |
| P | `Mind/InferenceRealInfo` | The expected free energy with the real logarithm, 2: the reading by information |
| R (3) | `Mind/InferenceRealJensen` | The expected free energy with the real logarithm, 4: classical against sophisticated, for one fixed behaviour |
| · | `Mind/InferenceRule` | The value that a decision rule reads is the linear value of its own play |
| · | `Mind/InferenceSelf` | Plain `bayes` with a self-model that covers the play |
| · | `Mind/InferenceTower` | The tower law for posteriors, and small facts on the form with a mind |
| · | `Mind/Satisfice` | Satisficing active inference, 2: the guarantee |
| · | `Mind/SatisficeEx` | Satisficing active inference, 3: an exact example |
| · | `Mind/SatisficeLength` | Satisficing active inference, 1b: the fixed length of the episode |
| · | `Mind/SatisficeMacro` | Macro aspirations under refinement |
| P | `Mind/SatisficeTotals` | Satisficing active inference, 1: the classical expected free energy through totals of linear metrics |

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
| P | `Levels/HierarchyOptionsCells` | When the inputs of a macro model are the fine data |
| R (3) | `Levels/HierarchyOptionsEx` | A policy over options on the building example |
| · | `Levels/HierarchyOptionsExMean` | Exact on average, not at each state: the discounted building example |
| P | `Levels/HierarchyOptionsExact` | The macro model is exact for policies over its options |
| R (1) | `Levels/HierarchyOptionsMean` | The macro model is exact on average for policies over its options |
| · | `Levels/HierarchyOptionsMem` | The running option as a memory of the fine form |
| P | `Levels/HierarchyOptionsValue` | The value of a policy over options |
| · | `Levels/HierarchyOptionsWF` | The fine form with options is an admissible model |
| · | `Levels/HierarchyWF` | The macro form is well-formed |
| · | `Levels/HierarchyWeight` | The weighted macro form |

### Bounds on coarse models, and updates

Which bounds does a coarse model give, and what happens to them if a part is refined?

* **Main theorem** `isLeast_coarseGamma` (`Trial/Levels/BracketLike.lean`): `γ` is the least likelihood over the policies of the open movers, where every draw is made from one state.
* **Read first**: `BracketRead`, `BracketLike`; `UpdateStep`, `UpdateAccum`.
* Notes: `notes/error-bounds.md`, `notes/model-revision.md`.

| | module | what it holds |
|---|---|---|
| R (1) | `Levels/BracketLike` | Brackets for the guaranteed and the minimax likelihood of an outcome set |
| R (6) | `Levels/BracketRead` | A coarse model whose steps are read by functions, with state-wise optima |
| P | `Levels/BracketSaddle` | The state-wise optimum as the value of a game of state policies |
| R (2) | `Levels/Revision` | Model revision at one blind spot |
| · | `Levels/UpdateAccum` | Replacing and accumulating the inputs of refined steps |
| · | `Levels/UpdateDrop` | A replaced input can lower the computed lower bound |
| · | `Levels/UpdateStep` | One refinement inside a whole coarse model |

### Discretised time

How far is a model with time steps from one with waits of any law?

* **Main theorem** `Discretise.waitValue_roundUp_mem` (`Trial/Levels/DiscreteModel.lean`): A whole model in discretised time, for every law of the waits: every wait is rounded up to the grid with the step `δ`.
* **Read first**: `DiscreteWait`, `DiscreteModel`; `DiscreteClocks` for several clocks.
* Notes: `notes/error-bounds.md`.

| | module | what it holds |
|---|---|---|
| · | `Levels/DiscreteClocks` | Several clocks, and events that coincide in one step |
| · | `Levels/DiscreteClocksEx` | Examples for several clocks |
| · | `Levels/DiscreteCount` | Counts in a discretised model |
| R (1) | `Levels/DiscreteModel` | A whole acyclic model in discretised time |
| · | `Levels/DiscreteTV` | Two Markov models with finitely many states, compared step by step |
| R (1) | `Levels/DiscreteWait` | A wait in discretised time |

### Families of models of partial scope

What do models that each cover a part of the world say together?

* `countFamily_wellPosed_iff` (`Trial/Levels/FamilyCountValue.lean`): When the count in a finite family is well posed, where in every model the terms of the waypoints of a state add up to at most 1: exactly if from every place play can reach an exit at which no link is used, or a state at which they add up to less than 1.
* **Read first**: `Family`, `FamilyConsistent`, `FamilyContained`; `FamilyCompound` reads a hierarchy of refinements as a family.
* Notes: `notes/model-families.md`.

| | module | what it holds |
|---|---|---|
| · | `Levels/Family` | Families of models of partial scope: the definitions |
| · | `Levels/FamilyCompound` | A hierarchy of refinements as a family of models |
| · | `Levels/FamilyCompoundCount` | The metric on a hierarchy of refinements as values of families |
| · | `Levels/FamilyConsistent` | A consistent family of models (plan task 6.1): the values are those of reality |
| · | `Levels/FamilyContained` | A contained family of models (plan task 6.1): what it gives are bounds |
| · | `Levels/FamilyCount` | The count across a hand-over with a spread entry law |
| · | `Levels/FamilyCountBounds` | Bounds of the count of a family |
| · | `Levels/FamilyCountGoals` | Which goals the two ways of counting at a hand-over count |
| · | `Levels/FamilyCountLoops` | A well posed family whose value is no count |
| · | `Levels/FamilyCountRead` | What the human knows in the two ways of counting at a hand-over |
| · | `Levels/FamilyCountSum` | When the count of a family is a sum over sequences |
| · | `Levels/FamilyCountValue` | The count of trajectory goals as a value of a family |
| · | `Levels/FamilyCycle` | Families whose links lead back (plan task 6.1): the examples |
| · | `Levels/FamilyData` | Reality with the option in progress |
| · | `Levels/FamilyDataRows` | Consistent, one datum at a time |
| · | `Levels/FamilyExamples` | A fine short-term model inside one coarse state |
| · | `Levels/FamilyExamplesStep` | A fine model beneath one coarse step |
| · | `Levels/FamilyMean` | A family that is consistent in the mean |
| · | `Levels/FamilyPosed` | When the joined system of a family is well posed |
| · | `Levels/FamilySide` | Two models side by side (plan task 6.1): when the overlap has one value |
| · | `Levels/FamilyStep` | Where the readings of a family come from (plan task 6.1): game forms, states and steps |

### Players that stand for several humans

What is lost if one player stands for many humans or for a group?

* `Entity.note_standsFor_iff` (`Trial/Levels/EntityValue.lean`): The metric of the published note.
* **Read first**: `EntityValue` (many humans), `EntityTeam` (a group that acts as one), `EntityRelay` and `EntityResp` (degrees of responsibility), `EntityBirths`.
* Notes: `notes/entities.md`.

| | module | what it holds |
|---|---|---|
| · | `Levels/Entity` | Two-level models, an entity as a player |
| · | `Levels/EntityBirths` | One player for a group whose members are born and die |
| · | `Levels/EntityBounds` | A player that stands for many humans: the mean power in place of the right value |
| · | `Levels/EntityCount` | A player that acts for a group as one: the count of goals and realisability |
| · | `Levels/EntityLeast` | A player that stands for many humans: the smallest power, and errors over whole lives |
| · | `Levels/EntityRelay` | A player that acts for a group as one: its tree and the tree of its members |
| · | `Levels/EntityRelayEx` | Two examples on players and members that know different things |
| · | `Levels/EntityRelayOne` | When members cover the plans of their player; one move in place of two |
| · | `Levels/EntityRelayRaise` | A player that acts for a group as one: variant 1 |
| · | `Levels/EntityRelayRisk` | A player that acts for a group as one: the risk taken |
| · | `Levels/EntityRelaySure` | A player that acts for a group as one: strict causation, variant 0 |
| · | `Levels/EntityResp` | A player that acts for a group as one: degrees of responsibility |
| · | `Levels/EntityRisk` | The risk of an act in variant 3 |
| · | `Levels/EntityRounds` | From two-level models to the library's trees: rounds with finitely many options |
| · | `Levels/EntityRoundsTree` | The two trees of a two-level model with rounds |
| · | `Levels/EntityRoundsUse` | An entity and its members in a two-level model with rounds: their degrees |
| · | `Levels/EntityStream` | A player that stands for many humans: when one stream of values suffices |
| · | `Levels/EntityTeam` | A player that acts for a group as one: the group's power against the right value |
| · | `Levels/EntityTeamEx` | A player that acts for a group as one: how far its power can be from the right value |
| · | `Levels/EntityValue` | A player that stands for many humans: which one value of power it gets |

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
| · | `Measurable/FlowModel` | Flows with a bounded intensity of events: the four properties |
| R (23) | `Measurable/Form` | The measurable layer: the event game form with Mathlib's kernels |
| · | `Measurable/LongTerm` | Long-term power over real time, for `ρ = 1` |
| · | `Measurable/Occupation` | The two kernels of a model of motion and their four named properties |
| · | `Measurable/OccupationNot` | Two motions that lack a named property |
| P | `Measurable/ProofsClock` | The race of the measurable layer: memorylessness and the race of the rests |
| P | `Measurable/ProofsCons` | Histories of the measurable layer: adding a move is measurable |
| P | `Measurable/ProofsFamily` | The finite family as measures: a well-formed law is a probability |
| P | `Measurable/ProofsLaplace` | The finite family as measures: the Laplace weight is the standard weight |
| · | `Measurable/ProofsLaws` | Laws of probability of the measurable layer |
| P | `Measurable/ProofsPath` | E6: the path law of the embedded form |
| · | `Measurable/ProofsValue` | Values of the measurable layer: a linear metric is measurable in the state |
| R (3) | `Measurable/Stated` | The finite family as measures |
| R (1) | `Measurable/TruncateCut` | A model cut after `n` events, and waits at a bounded rate |
| · | `Measurable/TruncateHazard` | A model cut after `n` events, with a terminal hazard |
| R (1) | `Measurable/TruncateHorizon` | A model cut after `n` events, with a time horizon |
| R (1) | `Measurable/TruncatePoisson` | The tail of the Poisson law |
| · | `Measurable/WalkForm` | A continuous example: a person rides on a line (Checkpoint 7), the model |
| · | `Measurable/WalkPower` | A continuous example: a person rides on a line (Checkpoint 7), the power quantities |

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
| · | `Analyst/Compose` | Interpretation maps compose, and their errors add |
| R (3) | `Analyst/Interp` | Interpretation maps and exactness |
| R (1) | `Analyst/Misspec` | A bound for misspecified models |
| · | `Analyst/MisspecCount` | The misspecification bound with a horizon, with discounting, and for the power count |
| R (7) | `Analyst/MisspecEx` | The misspecification bounds are attained |
| R (2) | `Analyst/MisspecLaws` | The distance of two finite laws, and one step of an error bound |
| R (2) | `Analyst/Partial` | Interpretation maps that fit on a part of the states |
| · | `Analyst/RealExp` | The misspecification bound for the power count with real exponents |
| · | `Analyst/Several` | Several AI players inside one reality |
| · | `Analyst/SeveralEx` | Two AI players in one reality, with different models and memories |
| · | `Analyst/TwoAI` | Two embedded AI players with different models and principals |

### Worked examples with exact numbers

Do the definitions compute what was worked out by hand?

* **Read first**: `Grid`, `Design`; `Power…` are the numbers of the EMPO metrics.
* Notes: `notes/design-examples.md`.

| | module | what it holds |
|---|---|---|
| · | `Examples/Design` | The design counterexamples of plan task 2.12 |
| · | `Examples/EvalRemedy` | The remedy of L15, a listing by rank and a table on a search tree |
| · | `Examples/Grid` | A generated grid model for the table evaluator |
| · | `Examples/PowerCount` | The count-level quantities of the EMPO chain on a model of the Round domain |
| · | `Examples/PowerPolicy` | A worked example in which the robot's policy solves the paper's equation (5) |
| · | `Examples/PowerPolicyModel` | A worked example with a solved robot policy: the model and its laws (Checkpoint 3) |
| · | `Examples/PowerRound` | A worked example on the Round domain over `ℚ` (Checkpoint 3) |
| · | `Examples/PowerRoundPaper` | The worked example in the paper's quantities, without logarithms (Checkpoint 3) |
| · | `Examples/PowerRoundWF` | The laws of the worked example on the Round domain (Checkpoint 3) |

## Same definition, two names

61 groups of definitions have the same body, up to the names of variables. Where no reason is given they are to become one definition.

| definition | the same as | why there are two |
|---|---|---|
| `AdversaryEx.sure` (`Trial/Power/AdversaryPlayers`) | `BldgExample.always` (`Trial/Levels/Hierarchy`), `MisspecExample.aim` (`Trial/Analyst/MisspecEx`), `SeveralEx.person` (`Trial/Analyst/SeveralEx`) | data of examples |
| `BldgExample.chi` (`Trial/Levels/Hierarchy`) | `RevisionExample.chi` (`Trial/Levels/Revision`) | data of examples |
| `Constrained.groupOf` (`Trial/Rules/PrincipalsWorst`) | `GoalFree.people` (`Trial/GoalFree/Veil`), `Pool.players` (`Trial/AxiomPool/ChanceLemmas`) |  |
| `Constrained.inSet` (`Trial/Rules/DamageSeveral`) | `OpenHier.atHarm` (`Trial/Rules/HierRounds`) | in rounds and on hierarchies |
| `Entity.Team.Ok` (`Trial/Levels/EntityTeam`) | `Pool.Menu.Ok` (`Trial/AxiomPool/Menus`) | the same words for different types |
| `Entity.Team.fixed` (`Trial/Levels/EntityTeamEx`) | `EntryCount.Halves.rows` (`Trial/Levels/FamilyCount`) | data of examples |
| `Entity.edgeFlow` (`Trial/Levels/EntityBirths`) | `Pool.stays` (`Trial/AxiomPool/Recursion`) |  |
| `EventGameForm.Timed` (`SafeAgents/Models/Domains/SemiMarkov`) | `KernelForm.Timed` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.capCount` (`Trial/Analyst/Interp`) | `EventGameForm.capCountR` (`Trial/Analyst/RealExp`) |  |
| `EventGameForm.closeWith` (`SafeAgents/Core/Fin`) | `KernelForm.closeWith` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.gac` (`SafeAgents/Power/Metrics`) | `KernelForm.gac` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.gacBelow` (`SafeAgents/Power/Metrics`) | `KernelForm.gacBelow` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.hit` (`SafeAgents/Power/Metrics`) | `KernelForm.hit` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.infoTuple` (`SafeAgents/Core/Fin`) | `KernelForm.infoTuple` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.label` (`SafeAgents/Core/Fin`) | `KernelForm.label` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.lift` (`SafeAgents/Core/Fin`) | `KernelForm.lift` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.liftInfo` (`SafeAgents/Core/Fin`) | `KernelForm.liftInfo` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.menuAt` (`SafeAgents/Core/Fin`) | `KernelForm.menuAt` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.occLabels` (`Trial/CoreSketch/Views`) | `Resp.occLabels` (`Trial/Resp/Unfold`) |  |
| `EventGameForm.pathLawFrom` (`SafeAgents/Core/Fin`) | `KernelForm.pathLawFrom` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.treeSig` (`Trial/CoreSketch/Views`) | `Resp.treeSig` (`Trial/Resp/Unfold`) |  |
| `EventGameForm.weight` (`SafeAgents/Core/Fin`) | `KernelForm.weight` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `GoalFree.AxiomsShared` (`Trial/GoalFree/Situations`) | `GoalFree.ProspectShared` (`Trial/GoalFree/Prospects`) | one list for two classes of situations |
| `GoalFree.IsLaw` (`Trial/GoalFree/Information`) | `Entity.Team.IsBelief` (`Trial/Levels/EntityTeam`), `Pool.Duel.Belief` (`Trial/AxiomPool/Others`) |  |
| `GoalFree.eitherEquiv` (`Trial/GoalFree/BitsBasics`) | `GoalFree.sidesEquiv` (`Trial/GoalFree/RegLots`) |  |
| `GoalFree.peoplePower` (`Trial/GoalFree/People`) | `Pool.groupPower` (`Trial/AxiomPool/Menus`) |  |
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
| `Pool.Course.first` (`Trial/AxiomPool/KeepOpen`) | `Pool.Course.head` (`Trial/AxiomPool/Chance`) |  |
| `Pool.Goals.HasSure` (`Trial/AxiomPool/OthersGoals`) | `Pool.Goals.Stays` (`Trial/AxiomPool/OptionsLemmas`) |  |
| `Pool.Goals.prod` (`Trial/AxiomPool/OptionsGoals`) | `Pool.Goals.times` (`Trial/AxiomPool/ChannelsNumbers`) |  |
| `Pool.stayOnly` (`Trial/AxiomPool/OthersGoals`) | `Pool.staying` (`Trial/AxiomPool/RoundsPlans`) |  |
| `PowerPolicy.cap` (`Trial/Examples/PowerPolicy`) | `PowerRound.cap` (`Trial/Examples/PowerRound`) | data of examples |
| `PowerPolicy.capTab` (`Trial/Examples/PowerPolicy`) | `PowerRound.capTab` (`Trial/Examples/PowerRound`) | data of examples |
| `Resp.mkAmbiguity` (`Trial/Resp/Unfold`) | `TreeTarget.mkAmbiguity` (`Trial/CoreSketch/Views`) |  |
| `Resp.mkChance` (`Trial/Resp/Unfold`) | `TreeTarget.mkChance` (`Trial/CoreSketch/Views`) |  |
| `RoundModel.IsChild` (`SafeAgents/Power/Axioms/CountTree`) | `RoundForm.Next` (`Trial/Power/Embedding`) |  |
| `SMGadget.pol` (`SafeAgents/Power/Axioms/SMGadgets`) | `SMMulti.pol` (`SafeAgents/Power/Axioms/SMMultiGadget`), `TickGadget.pol` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`), `TickMulti.pol` (`SafeAgents/Power/Axioms/P5aExpTickGadget`), `TickWaitGadget.pol` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`), `Mind.iidChance` (`Trial/Mind/Code`), `NoisySensor.act` (`Trial/Analyst/BeliefImage`), `Mind.Coin.chance` (`Trial/Mind/Belief`) | data of examples |
| `SMLeak.goals` (`SafeAgents/Power/Axioms/SMFirstIP`) | `IPZGadget.goals` (`Trial/Power/Axioms/FirstIPVerdictZProof`) | data of examples |
| `SMWLat.PosW` (`SafeAgents/Power/Axioms/SMFirstPWScale`) | `Lives.PosNumbers` (`Trial/Power/WeightedLives`) |  |
| `SemiMarkovExample.SplitRound.expNegP` (`Trial/Power/SemiMarkovExamples`) | `TickExample.Levels.expNegP` (`Trial/Power/TickExamples`) | data of examples |
| `StatePolicy.OnMenu` (`SafeAgents/Core/Fin`) | `KernelForm.OnMenu` (`Trial/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `Steerability.conjCaps` (`Trial/Steer/StrategicFormAtt`) | `Steerability.prodCaps` (`Trial/Steer/StrategicNull`) |  |
| `Steerability.kindShift` (`Trial/Steer/StrategicKinds`) | `WholeAgg.raise` (`Trial/Power/WholeAggRule`) |  |
| `TimeDatum.joint` (`Trial/Power/RandCount`) | `WayDatum.joint` (`Trial/Power/WholeCountData`) | the same words for different types |
| `WholeCount.famCount` (`Trial/Power/WholeCountFamily`) | `WholeCount.timeFam` (`Trial/Power/RandNeededCountFam`) |  |
| `WholeLow.IsMoveLaw` (`Trial/Power/WholeLowRule`) | `WholeLow.IsTopLaw` (`Trial/Power/WholeLowTop`) | without and with the value `∞` |
| `WholeLow.twoMoves` (`Trial/Power/WholeLowRule`) | `WholeLow.twoMovesTop` (`Trial/Power/WholeLowTop`) | without and with the value `∞` |
| `expFactor` (`SafeAgents/Models/Discount`) | `discExp` (`Trial/Power/CompoundMetric`) |  |
| `goalContribution` (`Trial/Power/IPPointwiseGen`) | `goalContributionReal` (`Trial/Power/TrajCountReal`), `powContribution` (`Trial/Power/TrajCount`) |  |
| `leastActions` (`Trial/Power/PolicyModel`) | `Mind.leastOf` (`Trial/Mind/Inference`) |  |
| `limitIHit` (`SafeAgents/Power/Axioms/LimitI`) | `hitValue` (`Trial/Power/Axioms/PaperC`) |  |
| `listPowSum` (`Trial/Power/IPPointwise`) | `Steerability.attCount` (`Trial/Steer/Strategic`), `Steerability.fleetCount` (`Trial/Steer/Strategic`) |  |
