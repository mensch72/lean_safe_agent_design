# Map of the repository

Written by `tools/map/map.py` from `tools/map/topics.toml`, the headers of the modules and the compiled files; not to be edited by hand.

* **The library**, `SafeAgents/`, 673 modules: the 58 main theorems and all that they rest on, the core, and the axioms of the EMPO paper. It imports nothing of the trial.
* **The trial**, `Trial/`, 2406 modules: other versions, links, verdicts, counterexamples, worked examples. Its proofs are checked by Lean like those of the library (one statement, in `Trial/GameTheoryBridge.lean`, is open).

The modules stand under 59 topics. The mark in front of a module:

* **R**, 184 modules: it holds a definition that the statement of a main theorem uses (in brackets how many, 1114 in all). Whoever wants to know what a main theorem says reads these.
* **P**, 229 modules: no such definition, but the proof of a main theorem uses it.
* No main theorem needs the others. For those of the trial the mark says of what kind they are:
  * **version**, 371: another version side by side with others (another list of axioms, another order, rule or domain), with results of its own
  * **link**, 102: compares two metrics, two layers, or a notion of this project with one from the literature
  * **verdicts**, 239: which axioms a given metric or rule meets, without a characterisation
  * **needed**, 123: shows that an axiom cannot be left out or that a claim fails, or gives a counterexample
  * **example**, 132: worked numbers, or a test that a definition can be computed
  * **tools**, 197: lemmas and constructions that other files use
  * **covered**, 2: all that it proves of any interest is a special case of the theorem named
  * no mark, 1240: not sorted yet

## Topics

| topic | question | main theorems | library | trial |
|---|---|---|---|---|
| **The metric of the published note** | | | | |
| [One model out of a hierarchy, and its count](#one-model-out-of-a-hierarchy-and-its-count) | How is the metric computed from a hierarchy of models that refine each other? |  | 16 | 106 |
| [An example with three levels: two robots at a kerb ramp](#an-example-with-three-levels-two-robots-at-a-kerb-ramp) | What does a hierarchy of models show that one model does not? |  |  | 12 |
| [Axioms on the count of one person](#axioms-on-the-count-of-one-person) | Which axioms force the sum of `v^(1−ζ) q^ζ` over the waypoints? |  | 15 | 33 |
| [Axioms on the power of all and on long-term power](#axioms-on-the-power-of-all-and-on-long-term-power) | Which axioms force the aggregate over people with their numbers, and the discounted sum over time? |  | 14 | 27 |
| [One list of axioms for the whole metric](#one-list-of-axioms-for-the-whole-metric) | Do the axioms leave exactly the metric of the note, with exactly one choice of its six numbers? | 1 | 6 | 8 |
| [Plays that may never end](#plays-that-may-never-end) | What is the metric where situations can recur? | 1 | 8 | 7 |
| [Models that are uncertain among several](#models-that-are-uncertain-among-several) | What is the metric if it is not known which of several models holds? |  |  | 44 |
| [What a person can reach while others act, too](#what-a-person-can-reach-while-others-act-too) | Which chance of a goal counts if it also depends on what the other people and the robot do? |  | 3 | 90 |
| [A model that is only roughly right](#a-model-that-is-only-roughly-right) | How far off are the metric and the robot's behaviour if the chances in the model are not quite right? |  |  | 210 |
| [Births, deaths, and which human lives which life](#births-deaths-and-which-human-lives-which-life) | Who is counted if people are born or die, and does it matter which human lives which life? |  |  | 82 |
| **Power without goals** | | | | |
| [One choice with finitely many outcomes](#one-choice-with-finitely-many-outcomes) | Which axioms that name no goal leave exactly the individual power of the note? | 1 | 15 | 10 |
| [Klyubin's empowerment and its regularised version](#klyubins-empowerment-and-its-regularised-version) | Which axioms hold exactly for a channel capacity, and how does it compare with individual power? | 3 | 23 | 12 |
| [The family between the two metrics](#the-family-between-the-two-metrics) | What lies between the regularised version and individual power, and which list of axioms holds for all of it? | 1 | 17 | 43 |
| [Several rounds, and how well a goal can be read from behaviour](#several-rounds-and-how-well-a-goal-can-be-read-from-behaviour) | How do the metrics of a whole play compare with the predictability of a goal? | 1 | 4 | 14 |
| [Random times, plans that may fail, any number of plans](#random-times-plans-that-may-fail-any-number-of-plans) | Do the characterisations hold where outcomes come at random times or not at all? |  | 11 | 31 |
| [Any set of outcomes](#any-set-of-outcomes) | What remains if the outcomes form any measurable space? |  |  | 15 |
| [Several persons, hierarchies, the complete metric](#several-persons-hierarchies-the-complete-metric) | Do axioms that name no goal leave exactly the complete metric of the note, on every hierarchy? | 1 | 8 | 5 |
| **A pool of candidate axioms** | | | | |
| [One choice: outcomes, volumes, channels, options](#one-choice-outcomes-volumes-channels-options) | Which axioms from the literature on choice and information hold for the metric of the note, and for which numbers? |  | 7 | 19 |
| [Several decisions in a row](#several-decisions-in-a-row) | The same for games of several rounds. |  | 8 | 8 |
| [Several people, time and chance](#several-people-time-and-chance) | Which axioms on equity, on time and on risk hold for which order of aggregation? |  |  | 31 |
| **Rules of the robot** | | | | |
| [Families of rules, from axioms](#families-of-rules-from-axioms) | Which axioms leave a soft rule with penalties for a decline of long-term power or of steerability? | 1 | 17 | 16 |
| [What long-term power is compared with](#what-long-term-power-is-compared-with) | A decline from which level: the present one, the one at the start, the greatest that some action leaves? |  | 16 | 37 |
| [Own-reference fixed points and their homotopies](#own-reference-fixed-points-and-their-homotopies) | Where is the robot's own long-term power a fixed point of its choice, and how does that fixed point move with the strength and the parameters? |  |  | 410 |
| [The proposed rule, in rounds](#the-proposed-rule-in-rounds) | Help one principal softly, keep long-term power and steerability, avoid responsibility for certain harms: does exactly one behaviour do so, and what does it guarantee? | 2 | 17 | 99 |
| [Several harms, several principals, several overseers](#several-harms-several-principals-several-overseers) | What does the rule become with several harms, principals or overseers, and what does each way to combine them allow? |  |  | 95 |
| [A principal whose wishes are uncertain](#a-principal-whose-wishes-are-uncertain) | The robot has a belief about what its principal wants: which axioms leave the mean over the belief, which a type drawn by the belief, and what do hints and questions do? |  |  | 6 |
| [Helping well enough: a level that is promised](#helping-well-enough-a-level-that-is-promised) | Which chance of the present goal can the robot promise, how well does the rule keep it, and how is the level handed on after luck? |  |  | 4 |
| [The rules on hierarchies of models](#the-rules-on-hierarchies-of-models) | The note's rule and the proposed rule on a hierarchy of models: does exactly one policy fit its own consequences, and what does it guarantee? | 4 | 11 | 74 |
| [Fleets of robots that nobody can look into](#fleets-of-robots-that-nobody-can-look-into) | What can go wrong with a whole fleet of robots that assist within limits, and what can still be promised if the part that proposes actions is a black box? |  |  | 18 |
| [The note's rule and the proposed rule where situations recur](#the-notes-rule-and-the-proposed-rule-where-situations-recur) | Does some behaviour fit its own consequences where a play may never end, and is it the only one? | 1 | 3 | 166 |
| [Aspirations instead of maximisation](#aspirations-instead-of-maximisation) | Can a robot meet an aspiration, a set of acceptable values, without maximising anything? | 2 | 7 | 13 |
| [Decision rules, and policy models of AI players](#decision-rules-and-policy-models-of-ai-players) | Which axioms force the power law or the exponential rule, and which policy does the evaluation expect of an AI player? |  | 10 | 30 |
| **The axioms of the EMPO paper** | | | | |
| [The objects that the axioms speak of](#the-objects-that-the-axioms-speak-of) | Which data does a metric read, and on which domain? |  | 2 | 7 |
| [What holds, what fails, what repairs it](#what-holds-what-fails-what-repairs-it) | Do the paper's axioms leave its metrics, level by level? | 5 | 264 | 270 |
| [Moves that take time: the SemiMarkov and the Tick domain](#moves-that-take-time-the-semimarkov-and-the-tick-domain) | The same where moves have durations. | 5 |  | 35 |
| [Goals as trajectories: which count of possibilities](#goals-as-trajectories-which-count-of-possibilities) | If a goal is a course of events, which weighted count of courses do the axioms leave? | 3 | 12 | 38 |
| [Renaming, and the order of simultaneous events](#renaming-and-the-order-of-simultaneous-events) | Do the metrics ignore names, and the order in which simultaneous moves are written? |  | 4 | 22 |
| [Two plays side by side](#two-plays-side-by-side) | What is the product of two models, with rounds, clocks or ticks? |  |  | 11 |
| **Steerability** | | | | |
| [Prevention along a path](#prevention-along-a-path) | How well can an overseer prevent things step by step, against the best that is possible? | 1 | 17 | 9 |
| [One robot](#one-robot) | Which axioms leave the prevention steerability of one robot? | 1 | 4 | 13 |
| [A fleet of robots](#a-fleet-of-robots) | Which axioms leave the aggregate over several robots, with kinds and with weights? | 4 | 10 | 22 |
| **Responsibility, ambiguity, groups** | | | | |
| [Our models as trees of the responsibility library](#our-models-as-trees-of-the-responsibility-library) | Do the theorems of the responsibility library hold on our models? | 3 | 11 | 22 |
| [Moves without probabilities, and groups that act as one](#moves-without-probabilities-and-groups-that-act-as-one) | What is a value if the chances of a move are unknown, and what can a group do that shares its information? |  |  | 8 |
| **Beliefs and inference** | | | | |
| [What an AI player remembers and believes](#what-an-ai-player-remembers-and-believes) | When is the memory of an AI player a posterior, and when do two AI players agree? | 1 | 7 | 20 |
| [Models inside models](#models-inside-models) | Does a model code that may contain itself have exactly one value? | 1 | 7 | 3 |
| [Assistance games](#assistance-games) | Can an assistance game be solved with the belief as the robot's memory? | 2 | 8 | 13 |
| [Active inference, and how to be satisfied with enough](#active-inference-and-how-to-be-satisfied-with-enough) | How do the forms of the expected free energy compare, and what does a rule guarantee that stops at enough? | 2 | 6 | 22 |
| **Hierarchies of models** | | | | |
| [Two-level models and options](#two-level-models-and-options) | When is a coarse model exact for policies over options of the fine one? | 2 | 7 | 13 |
| [Bounds on coarse models, and updates](#bounds-on-coarse-models-and-updates) | Which bounds does a coarse model give, and what happens to them if a part is refined? | 1 | 4 | 8 |
| [Discretised time](#discretised-time) | How far is a model with time steps from one with waits of any law? | 1 | 2 | 6 |
| [Families of models of partial scope](#families-of-models-of-partial-scope) | What do models that each cover a part of the world say together? |  |  | 22 |
| [Players that stand for several humans](#players-that-stand-for-several-humans) | What is lost if one player stands for many humans or for a group? |  |  | 20 |
| **Other layers** | | | | |
| [Continuous states and times](#continuous-states-and-times) | Do the finite definitions agree with those by measures, and how far is a model that is cut? | 3 | 13 | 13 |
| [The model in the robot's head against reality](#the-model-in-the-robots-head-against-reality) | How wrong are the values if the robot's model is wrong? | 4 | 7 | 15 |
| [Worked examples with exact numbers](#worked-examples-with-exact-numbers) | Do the definitions compute what was worked out by hand? |  | 2 | 9 |
| **Foundations** | | | | |
| [The core](#the-core) | What is a model of a world with several players, chance and moves that take time? |  | 7 |  |
| [Types of models, goals and people](#types-of-models-goals-and-people) | Which special models do the axioms speak of, and what is recorded of people's goals? |  | 29 | 2 |
| [Classical theorems and bridges to Mathlib](#classical-theorems-and-bridges-to-mathlib) | Which known theorems on functional equations do the proofs use, and how do our finite laws relate to Mathlib's? |  | 14 |  |
| **The metric of the published note** | | | | |
| [Concrete numbers marked by hand in the paper](#concrete-numbers-marked-by-hand-in-the-paper) | Do the rounded numbers and example values marked by hand in the paper agree with the theorems? |  |  | 8 |

## The metric of the published note

### One model out of a hierarchy, and its count

How is the metric computed from a hierarchy of models that refine each other?

* [`handoverNeutral_iff`](SafeAgents/Power/CompoundSplit.lean#L276): The split in proportion to the hand-over is the only neutral one: for `ζ > 1`, among the splits with positive parts that add up to the volume of the waypoint, the hand-over is neutral exactly for `S = R`.
* [`axiomGR_iff`](Trial/Power/CompoundGeneric.lean#L209): (GR) fixes the yardstick: the count with the yardstick `p₁` is the expected count of the refined model with the yardstick `p₀`, on every hierarchy, exactly if `p₁ = p₀ C^(1/(ζ−1))`, where `C` is the factor of the random split.
* [`Hierarchy.tendsto_count_micro`](Trial/Power/RefineRandom.lean#L708): A coarse model approximates almost every fine random refinement of it.
* **Read first**: `Compound` (the compound model and its count), `CompoundLevels` (scale factors), `CompoundLow` (long-term power), `CompoundMetric` (the metric in bits). `HierUnder` gives the hierarchy for a given policy of the robot.
* Notes: [`hierarchy-metric`](notes/hierarchy-metric.md), [`weighted-metric`](notes/weighted-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (20) | [`Power/Compound`](SafeAgents/Power/Compound.lean) | The candidate metric on a hierarchy of models: the compound model and its count |
| R (1) | [`Power/CompoundAct`](SafeAgents/Power/CompoundAct.lean) | The value of the robot's actions on the compound model, at count level |
| R (4) | [`Power/CompoundLevels`](SafeAgents/Power/CompoundLevels.lean) | The levels above the count, with their scale factors |
| R (6) | [`Power/CompoundLow`](SafeAgents/Power/CompoundLow.lean) | The powerlessness count of the compound model |
| R (11) | [`Power/CompoundMetric`](SafeAgents/Power/CompoundMetric.lean) | The candidate metric on a hierarchy, in bits |
| R (3) | [`Power/CompoundSound`](SafeAgents/Power/CompoundSound.lean) | Sound data of a hierarchy, and counts that are at least 1 |
| R (4) | [`Power/HierUnder`](SafeAgents/Power/HierUnder.lean) | A hierarchy of models for a given policy of the robot |
| P | [`Power/CompoundAxioms`](SafeAgents/Power/CompoundAxioms.lean) | The hierarchy axioms (H1) to (H3) of the candidate metric, as predicates |
| P | [`Power/CompoundMerge`](SafeAgents/Power/CompoundMerge.lean) | The two readings of the waypoints of the compound model `M*` |
| P | [`Power/CompoundRec`](SafeAgents/Power/CompoundRec.lean) | The count of the compound model is well defined |
| P | [`Power/CompoundSplit`](SafeAgents/Power/CompoundSplit.lean) | The split of a waypoint by a hand-over, and its neutrality |
| P | [`Power/CompoundStretch`](SafeAgents/Power/CompoundStretch.lean) | The passage sums of a refined stretch against the coarse term |
| link | [`Power/CompoundGoals`](SafeAgents/Power/CompoundGoals.lean) | Goals as itineraries, and the count of one model as a sum over goals (recursive count = sum over goals; three files use it) |
| link | [`Power/CompoundSingle`](SafeAgents/Power/CompoundSingle.lean) | A hierarchy of one single model gives the weighted count of the round model (also: the only function that solves the equations of the count of one model) |
| tools | [`Power/CompoundRefine`](SafeAgents/Power/CompoundRefine.lean) | What refining one stretch of a model does to the count (for CompoundVerdicts) |
|  | [`Power/CompoundRank`](SafeAgents/Power/CompoundRank.lean) | A rank of situations from ranks of the models |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/CompoundEvents`](Trial/Power/CompoundEvents.lean) | The count in which only events of some models count (only events of the coarsest model count; then a consistent refinement changes nothing) |
| version | [`Power/CompoundGeneric`](Trial/Power/CompoundGeneric.lean) | If a random split of waypoints must not change the count, the unit of volume is fixed (another axiom: a random split of waypoints must not change the expected count) |
| version | [`Power/RefineTimeMetric`](Trial/Power/RefineTimeMetric.lean) | A metric in continuous time, and the metric when events are recorded (a metric in continuous time: stays count their length, and long-term power follows the power through them) |
| version | [`Power/WideLoop`](Trial/Power/WideLoop.lean) | A robot that follows its own soft rule where the states fill a continuum (on a continuum of states exactly one behaviour of the robot follows the soft rule of its own metric; the same on every grid) |
| version | [`Power/WideModel`](Trial/Power/WideModel.lean) | The metric for a model whose states fill a continuum (the metric for a model whose states fill a continuum: integrals over the landings) |
| link | [`Power/CompoundSplitAct`](Trial/Power/CompoundSplitAct.lean) | The split at a hand-over from the axiom on splitting an action (derives the neutrality of hand-overs from the axiom on splitting an action) |
| link | [`Power/OneModel`](Trial/Power/OneModel.lean) | Every hierarchy is one model (every hierarchy is one model with the same metric; so its count is a sum over trajectory goals) |
| link | [`Power/WideError`](Trial/Power/WideError.lean) | How near the metric on a grid is to that on a continuum (how near the metric on a grid is to that on a continuum, in bits, by how much the data vary within the cells) |
| link | [`Power/WideFix`](Trial/Power/WideFix.lean) | The grids fix the metric on a continuum (given the metric of finite models, the metric with integrals is the only limit on ever finer grids; the same for the robot's own rule) |
| link | [`Power/WideGrid`](Trial/Power/WideGrid.lean) | The model on a grid (the finite model that a grid of cells gives, and its metric written with integrals) |
| link | [`Power/WideGridLimit`](Trial/Power/WideGridLimit.lean) | On ever finer grids the power of people tends to that of the continuum (on ever finer grids the counts and powers of people tend to those of the continuum) |
| link | [`Power/WideGridLow`](Trial/Power/WideGridLow.lean) | On ever finer grids long-term power and the robot's rule tend to those of the continuum (the same for long-term power, the values of actions and the soft rule) |
| link | [`Power/WideOwnError`](Trial/Power/WideOwnError.lean) | How near the robot's own rule on a grid is to that on a continuum (the same for a robot that follows the soft rule of its own metric: the errors feed back) |
| link | [`Power/WideOwnRule`](Trial/Power/WideOwnRule.lean) | The robot's own rule on a continuum is the limit of its own rules on grids (on ever finer grids the behaviours that follow their own rule, and their metrics, tend to those on the continuum) |
| verdicts | [`Power/CompoundCut`](Trial/Power/CompoundCut.lean) | The count of a model depends on the rest of the hierarchy only through its exit values |
| verdicts | [`Power/CompoundVerdicts`](Trial/Power/CompoundVerdicts.lean) | A consistent refinement never lowers the count; when it leaves the count unchanged |
| verdicts | [`Power/EventSpreadRandom`](Trial/Power/EventSpreadRandom.lean) | Independent events at evenly spread times are evenly spread in the limit (independent events at random times are evenly spread in the limit, for almost every draw) |
| verdicts | [`Power/RefineRandom`](Trial/Power/RefineRandom.lean) | A finer model of which only a law is known: the count tends to that of another unit of volume (the count of a coarse model is the limit of the counts of almost all fine ones, with another unit of volume) |
| verdicts | [`Power/RefineRandomFactor`](Trial/Power/RefineRandomFactor.lean) | The factor of a random refinement (the factor for that unit, for the symmetric Dirichlet law and in general) |
| verdicts | [`Power/RefineRandomMean`](Trial/Power/RefineRandomMean.lean) | The mean count over the random refinements (the mean count over the random refinements; one draw for all landings fails) |
| verdicts | [`Power/RefineRandomMetric`](Trial/Power/RefineRandomMetric.lean) | The whole metric of a model as the limit of the metrics of almost all fine refinements (the same limit for the powers P and L, the values of the robot's actions and its rule) |
| verdicts | [`Power/RefineTime`](Trial/Power/RefineTime.lean) | A finer model that records events on the way (the count when a finer model records events during the stays) |
| verdicts | [`Power/RefineTimeDense`](Trial/Power/RefineTimeDense.lean) | Ever denser records: power and long-term power tend to those in continuous time (power and long-term power for ever denser records of events tend to those in continuous time) |
| verdicts | [`Power/RefineTimeHeld`](Trial/Power/RefineTimeHeld.lean) | Holding the power over a stay: how far the long-term power can be off (how far the long-term power is off if the power at the beginning of a stay is held for the whole stay) |
| verdicts | [`Power/RefineTimeLow`](Trial/Power/RefineTimeLow.lean) | Long-term power when events are recorded during the stays (the count of powerlessness when a finer model records events during the stays) |
| verdicts | [`Power/RefineTimeManyEvents`](Trial/Power/RefineTimeManyEvents.lean) | Many missing events: the way to continuous time (with many missing events the formula with a rate is near to the metric in continuous time: how near) |
| verdicts | [`Power/RefineTimeMean`](Trial/Power/RefineTimeMean.lean) | Long-term power if events come at random at a finite rate (long-term power if events come at random at a finite rate: the mean over all records lies between the coarse model and the formula with the mean count) |
| verdicts | [`Power/RefineTimePoisson`](Trial/Power/RefineTimePoisson.lean) | Long-term power if events come as in a Poisson process (long-term power if events come as in a Poisson process: how far the formula with the mean count is above the mean over all records) |
| verdicts | [`Power/RefineTimeRandom`](Trial/Power/RefineTimeRandom.lean) | Events on the way that nobody has recorded, and of which only a rate is known (events at random times: the mean of the count, and its limit when very many are recorded) |
| verdicts | [`Power/RefineTimeRule`](Trial/Power/RefineTimeRule.lean) | The robot's rule for ever denser records (the robot's rule for ever denser records of events tends to the rule in continuous time) |
| verdicts | [`Power/RefineTimeSpread`](Trial/Power/RefineTimeSpread.lean) | How far the formula with the mean count is off if many events are missing (for a given number of independent events in every stay the formula is above the mean by a term that falls like one over the rate) |
| verdicts | [`Power/StayLength`](Trial/Power/StayLength.lean) | The value of a stay: what may depend on where time is cut (what a stay may add so that recorded events change the count only by a term for the event) |
| needed | [`Power/CompoundH1Not`](Trial/Power/CompoundH1Not.lean) | Counterexample: a refinement with proportional capabilities can change the count (counterexample to a claim of the public note) |
| needed | [`Power/CompoundSame`](Trial/Power/CompoundSame.lean) | All actions of one decision must be evaluated on the same hierarchy of models (without this condition two actions with the same consequence can get different values) |
| example | [`Power/CompoundExamples`](Trial/Power/CompoundExamples.lean) | A coarse move and the model that refines it: three examples (two readings of a waypoint; a finer model can raise and lower long-term power) |
| example | [`Power/RefineTimeExample`](Trial/Power/RefineTimeExample.lean) | An example in which the assumed rate of unrecorded events decides what is better (a museum: the assumed rate of unrecorded events decides which of two options is better) |
| example | [`Power/WideKeep`](Trial/Power/WideKeep.lean) | An example with a robot that follows its own rule on a continuum: keeping the steering in order (a robot that follows its own rule and can keep the steering in order while a person drives) |
| example | [`Power/WideSteer`](Trial/Power/WideSteer.lean) | An example with a continuum of states: steering along a closed track (steering along a closed track: only the peak of the density of the error matters) |
| example | [`Power/WideSteerError`](Trial/Power/WideSteerError.lean) | How near a grid is in the example of the closed track (how near a grid is on the closed track, with numbers) |
| example | [`Power/WideVisit`](Trial/Power/WideVisit.lean) | An example with two levels, of which the coarser one is a continuum: a drive and a walk (a drive and a walk in turn: two levels, of which the coarser one is a continuum) |
| tools | [`Power/DrawnRec`](Trial/Power/DrawnRec.lean) | Linear recursions with randomly drawn coefficients (linear recursions with random coefficients: limits and means) |
| tools | [`Power/EventSpread`](Trial/Power/EventSpread.lean) | Many events in a stay, evenly spread in the limit (many events in a stay, evenly spread in the limit: discounted numbers and sums over the parts of the stay) |
| tools | [`Power/GridDens`](Trial/Power/GridDens.lean) | What a small cell adds per volume (what a small cell adds per volume, for all parameters of a compact space at once) |
| tools | [`Power/GridTools`](Trial/Power/GridTools.lean) | Sums over the cells of a grid, and uniform limits (sums over the cells of ever finer grids tend to integrals; for the files WideGrid*) |
| tools | [`Power/LackHarmonic`](Trial/Power/LackHarmonic.lean) | The mean of the lack of power lies between two means of the counts (for exponents at most ζ the mean lack of power is at most the lack of power of the harmonic means of the counts) |
| tools | [`Power/LackMean`](Trial/Power/LackMean.lean) | The mean of the lack of power, if the counts are random (the mean lack of power for random counts, against the lack of power of the mean counts) |
| tools | [`Power/PoissonEvents`](Trial/Power/PoissonEvents.lean) | Events that come as in a Poisson process (the mean of one over the number of the events that are still to come, for a Poisson process and for a given number of independent times) |
| tools | [`Power/StayCount`](Trial/Power/StayCount.lean) | The count with a value for each stay (the count with a value for each stay; means and limits over such values) |
| tools | [`Power/VolumeShares`](Trial/Power/VolumeShares.lean) | Volumes that depend on the state, and where a landing leads (volumes that depend on the state, and where a landing leads; for the files Wide*) |
| tools | [`Power/WideLoopLimit`](Trial/Power/WideLoopLimit.lean) | One step of the loop on ever finer grids (one step of the loop between the rule and the metric, on ever finer grids; for WideOwnRule) |
| tools | [`Power/WideMeasurable`](Trial/Power/WideMeasurable.lean) | Means over the landings of a function that is only measurable (means over the landings of a function that is only measurable; for WideOwnNumbers) |
|  | [`Power/WideGridActionIndependent`](Trial/Power/WideGridActionIndependent.lean) | Own-rule grid errors when the action law is constant off terminal states |
|  | [`Power/WideGridCounter`](Trial/Power/WideGridCounter.lean) |  |
|  | [`Power/WideGridErrorSources`](Trial/Power/WideGridErrorSources.lean) | Separating grid error from rule-change error at zero softness |
|  | [`Power/WideGridFeedComparison`](Trial/Power/WideGridFeedComparison.lean) |  |
|  | [`Power/WideGridLError`](Trial/Power/WideGridLError.lean) | Long-term grid errors without rule-change feedback |
|  | [`Power/WideGridNearConstant`](Trial/Power/WideGridNearConstant.lean) | Own-rule grid errors for a common near-constant action law |
|  | [`Power/WideGridNoZero`](Trial/Power/WideGridNoZero.lean) | Grid error without zero-uniformity |
|  | [`Power/WideGridProbabilityBand`](Trial/Power/WideGridProbabilityBand.lean) | Two-action grid errors with a positive probability floor |
|  | [`Power/WideGridSharpCell`](Trial/Power/WideGridSharpCell.lean) |  |
|  | [`Power/WideGridZeroBeta`](Trial/Power/WideGridZeroBeta.lean) | The zero-softness grid bound without the long-term variation term |
|  | [`Power/WideMoveAlgebra`](Trial/Power/WideMoveAlgebra.lean) | Algebraic interface for the stay-inclusive Move rule |
|  | [`Power/WideMoveAudit`](Trial/Power/WideMoveAudit.lean) | Audit: the unrestricted `levelL` continuity required by `WideRule.Ok` |
|  | [`Power/WideMoveBoundary`](Trial/Power/WideMoveBoundary.lean) | The zero boundary of the stay-inclusive action value |
|  | [`Power/WideMoveBridge`](Trial/Power/WideMoveBridge.lean) | A `WideRule` and a `WideOwn` for the stay-inclusive Move rule |
|  | [`Power/WideMoveCongr`](Trial/Power/WideMoveCongr.lean) | The continuum metric and Move value depend only on lower ranks and the present choice |
|  | [`Power/WideMoveCongrPower`](Trial/Power/WideMoveCongrPower.lean) | Congruence lemmas for the continuum Move criterion |
|  | [`Power/WideMoveContinuity`](Trial/Power/WideMoveContinuity.lean) | Continuity of the stay-inclusive Move value under a measurable update |
|  | [`Power/WideMoveCountContinuity`](Trial/Power/WideMoveCountContinuity.lean) | Scalar continuity of a one-step count |
|  | [`Power/WideMoveCounter`](Trial/Power/WideMoveCounter.lean) | A positive-duration counterexample to arbitrary-behaviour present-stay continuity |
|  | [`Power/WideMoveDegenerateCompare`](Trial/Power/WideMoveDegenerateCompare.lean) | Comparison and uniqueness for degenerate present-stay Move rules |
|  | [`Power/WideMoveDirect`](Trial/Power/WideMoveDirect.lean) | Existence for the stay-inclusive Move rule by rank induction |
|  | [`Power/WideMoveDirectChoice`](Trial/Power/WideMoveDirectChoice.lean) | Direct witnesses for degenerate stay-inclusive Move rules |
|  | [`Power/WideMoveDurationZero`](Trial/Power/WideMoveDurationZero.lean) | The present-stay Move rule at zero robot discount rate |
|  | [`Power/WideMoveEmpty`](Trial/Power/WideMoveEmpty.lean) | The stay-inclusive Move rule with no human players |
|  | [`Power/WideMoveEmptyUnique`](Trial/Power/WideMoveEmptyUnique.lean) | Uniqueness of the present-stay Move rule with no human players |
|  | [`Power/WideMoveExample`](Trial/Power/WideMoveExample.lean) | A fully explicit positive-duration Move example |
|  | [`Power/WideMoveFiniteState`](Trial/Power/WideMoveFiniteState.lean) | Positive-duration Move behaviours on finite state spaces |
|  | [`Power/WideMoveGrid`](Trial/Power/WideMoveGrid.lean) | Continuity and existence for the stay-inclusive rule on a fixed grid |
|  | [`Power/WideMoveLandingIndependent`](Trial/Power/WideMoveLandingIndependent.lean) | The present-stay rule with landing-independent transitions |
|  | [`Power/WideMoveLandingIndependentExists`](Trial/Power/WideMoveLandingIndependentExists.lean) | Existence for landing-independent transitions and arbitrary behaviours |
|  | [`Power/WideMoveLawInvariant`](Trial/Power/WideMoveLawInvariant.lean) | Positive-duration Move behaviours when present power is law-invariant |
|  | [`Power/WideMoveLawInvariantNoZeta`](Trial/Power/WideMoveLawInvariantNoZeta.lean) | Law-invariant present power without a positivity assumption on `ζ` |
|  | [`Power/WideMoveLevelLCriteria`](Trial/Power/WideMoveLevelLCriteria.lean) |  |
|  | [`Power/WideMoveLinearIntegrableExists`](Trial/Power/WideMoveLinearIntegrableExists.lean) | Existence from linear-integrable derived numbers |
|  | [`Power/WideMoveLinearPresent`](Trial/Power/WideMoveLinearPresent.lean) | Present-lack continuity in the one-aim linear regime |
|  | [`Power/WideMoveLinearity`](Trial/Power/WideMoveLinearity.lean) |  |
|  | [`Power/WideMoveLocal`](Trial/Power/WideMoveLocal.lean) | Local score continuity for the stay-inclusive Move rule |
|  | [`Power/WideMoveLocalSound`](Trial/Power/WideMoveLocalSound.lean) | Local fixed points for the stay-inclusive Move rule |
|  | [`Power/WideMoveLowReduction`](Trial/Power/WideMoveLowReduction.lean) | Reduction of present-lack continuity to the one-step player counts |
|  | [`Power/WideMoveMeasurable`](Trial/Power/WideMoveMeasurable.lean) | Continuity of the Move value after a measurable behaviour is changed at one state |
|  | [`Power/WideMoveMeasurableExists`](Trial/Power/WideMoveMeasurableExists.lean) | Measurable picked behaviours for the continuum present-stay rule |
|  | [`Power/WideMoveMeasurableModification`](Trial/Power/WideMoveMeasurableModification.lean) | Measurable modifications with the same metric numbers |
|  | [`Power/WideMoveNonneg`](Trial/Power/WideMoveNonneg.lean) |  |
|  | [`Power/WideMoveOneActionError`](Trial/Power/WideMoveOneActionError.lean) | Own-rule grid errors when the robot has only one action |
|  | [`Power/WideMovePick`](Trial/Power/WideMovePick.lean) | Local continuity for the picked stay-inclusive Move rule |
|  | [`Power/WideMovePicked`](Trial/Power/WideMovePicked.lean) | Picked stay-inclusive Move behaviours from the general step-rule theorem |
|  | [`Power/WideMovePickedContinuity`](Trial/Power/WideMovePickedContinuity.lean) | Continuity of the picked Move criterion |
|  | [`Power/WideMovePickedMeasurable`](Trial/Power/WideMovePickedMeasurable.lean) | Picked continuum Move behaviours through the measurable bridge |
|  | [`Power/WideMoveScoreContinuity`](Trial/Power/WideMoveScoreContinuity.lean) |  |
|  | [`Power/WideMoveSound`](Trial/Power/WideMoveSound.lean) | Continuity of the present-stay value on sound numbers |
|  | [`Power/WideMoveStruct`](Trial/Power/WideMoveStruct.lean) | Structural facts for the continuum Move rule |
|  | [`Power/WideMoveSufficiency`](Trial/Power/WideMoveSufficiency.lean) | Local sufficiency audit for the continuum present-stay rule |
|  | [`Power/WideMoveTerminalLanding`](Trial/Power/WideMoveTerminalLanding.lean) | Present-stay continuity when every landing is terminal |
|  | [`Power/WideMoveTopology`](Trial/Power/WideMoveTopology.lean) | The topology of the full-menu law domain |
|  | [`Power/WideMoveTransport`](Trial/Power/WideMoveTransport.lean) | Transport from the bridge own-rule to the continuum Move rule |

### An example with three levels: two robots at a kerb ramp

What does a hierarchy of models show that one model does not?

* [`Ramp.Street.order_two`](Trial/Power/RampOrder.lean#L755): The day and the way: still, the more robots on the ramp, the better, for all parameters.
* [`Ramp.Street.order_near`](Trial/Power/RampOrder.lean#L799): All three levels, Ada near the ramp: both robots on the ramp is the worst of the four joint actions, one of them on the ramp is best, no matter which, for all parameters.
* [`Ramp.together_corner`](Trial/Power/RampNumbers.lean#L569): What robots do that decide together, with the soft rule of the metric and `β = 20`, from 12 m away.
* [`Ramp.alone_corner`](Trial/Power/RampNumbers.lean#L686): What robots do that decide each for itself, with `β = 20`, from 12 m away.
* [`Ramp.Street.near_limits`](Trial/Power/RampLimits.lean#L1561): Ada near the ramp, all three levels in the model: each of the three limits is enough to keep the second robot off.
* [`Ramp.Street.blind_limits`](Trial/Power/RampLimits.lean#L1634): Without the crossing in the model even all three limits together hold nobody back: both robots wait on the ramp at least as often as without limits, because the model shows no reason not to.
* [`Ramp.Street.now_several`](Trial/Power/RampLimits.lean#L1428): If the limit is strong, at least three behaviours obey the rule with right forecasts: one in which both robots do the same, one in which Ada's robot waits on the ramp more often than Ben's, and one in which Ben's does.
* [`Ramp.Street.corner_waits`](Trial/Power/RampLimits.lean#L1704): The numbers for Ada 12 m from the ramp, if a parcel is worth `W = log 4`, so that without a limit each robot waits on the ramp with the probability 4/5, and the limit has the strength `b = 4 log 4`: still 4/5 if only what nobody could prevent any more is charged; 1/2 with right forecasts; 4/5 and ….
* [`Ramp.Street.corner_accounts`](Trial/Power/RampYear.lean#L786): The street corner over many mornings, with accounts: a parcel is worth `log 4` today, and each robot has an allowance of `1/5` and a price of `4/5 * log 4` divided by what is left.
* [`Ramp.Street.turns_better`](Trial/Power/RampTurns.lean#L538): Taking turns is better than any fixed arrangement: for two or more mornings it leaves less lack of long-term power.
* [`Ramp.Street.best_iff_turns`](Trial/Power/RampTurnsLevel.lean#L1309): An arrangement is best on every morning if and only if the robots take turns.
* [`Ramp.Street.corner_careless`](Trial/Power/RampAhead.lean#L444): At the corner of the example, with six or more mornings to come, each of the four joint actions has a chance between 0.24 and 0.26, also the one that blocks the ramp.
* **Read first**: `RampModel` (the story and the models), `RampCount` (closed forms), `RampOrder` (which joint action is best), `RampRobots` (robots that decide each for itself), `RampNumbers` (one corner in numbers), `RampTeam` (the two robots as a team, each with its own rule), `RampLimits` (what limits make them do), `RampYear` (many mornings, with accounts), `RampTurns` (whose turn it is), `RampTurnsLevel` (the same for the whole metric), `RampAhead` (how strongly the soft rule prefers it), `RampHours` (what it costs in hours to block the ramp).
* Notes: [`example-ramp`](notes/example-ramp.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| example | [`Power/RampAhead`](Trial/Power/RampAhead.lean) | The ramp with many mornings to come: the soft choice becomes careless (with many mornings to come the soft choice at the ramp becomes a random one) |
| example | [`Power/RampCount`](Trial/Power/RampCount.lean) | The two robots at the ramp: the counts and the powerlessness at every situation (closed forms for the example with three levels (RampModel)) |
| example | [`Power/RampHours`](Trial/Power/RampHours.lean) | The ramp with many mornings to come: what it costs in hours to block it (blocking the ramp costs at least two hours of the present lack of power, for any number of later mornings; a soft choice in such units stays careful) |
| example | [`Power/RampLimits`](Trial/Power/RampLimits.lean) | The two robots at the kerb ramp, with limits: what each reading makes them do (the two robots with limits: what each way to count the contribution to harm makes them do) |
| example | [`Power/RampModel`](Trial/Power/RampModel.lean) | An example with three levels: two robots at a kerb ramp (two persons, two robots, three levels, the finest one continuous (note example-ramp)) |
| example | [`Power/RampNumbers`](Trial/Power/RampNumbers.lean) | The two robots at the ramp: one corner in numbers (the same in numbers) |
| example | [`Power/RampOrder`](Trial/Power/RampOrder.lean) | The two robots at the ramp: what one, two and three levels say (the finest level turns the best joint action into the worst, for all parameters) |
| example | [`Power/RampRobots`](Trial/Power/RampRobots.lean) | The two robots at the ramp: deciding together or each for itself (two robots that decide each for itself, and their forecasts of each other) |
| example | [`Power/RampTeam`](Trial/Power/RampTeam.lean) | The two robots at the kerb ramp as a team, each with its own rule (the two robots as a team, each with the rule that assists within limits) |
| example | [`Power/RampTurns`](Trial/Power/RampTurns.lean) | Turns at the ramp: the metric when people look ahead over several mornings (looking ahead over several mornings: the metric asks the two robots to take turns) |
| example | [`Power/RampTurnsLevel`](Trial/Power/RampTurnsLevel.lean) | Turns at the ramp, for the whole metric (the same for the whole metric: an arrangement is best on every morning exactly if the robots take turns) |
| example | [`Power/RampYear`](Trial/Power/RampYear.lean) | A year of mornings at the ramp (a year of mornings: constant strengths add up, accounts that are carried over do not) |

### Axioms on the count of one person

Which axioms force the sum of `v^(1−ζ) q^ζ` over the waypoints?

* [`timeCount_iff`](SafeAgents/Power/RandCountIff.lean#L506): The axioms on the count characterise the count of the note, for any law of the time of arrival.
* [`countAxioms_iff`](SafeAgents/Power/WholeCountIff.lean#L178): The axioms (V0) to (V6) characterise the note's count (main theorem of the count).
* [`ownNumbers_iff`](Trial/Power/VersionsOwnNumbers.lean#L178): Own numbers in each situation: "a goal is a path" holds along all steps if and only if the numbers are the same in all situations that are connected by plays, forwards or backwards.
* [`timeCountRest_iff`](Trial/Power/VersionsDeadlineIff.lean#L383): Without the axiom that some wait is not fatal there is one further kind of count: the one in which only what comes at once counts.
* [`kindTime_iff`](Trial/Power/VersionsKindTimeRate.lean#L297): Kinds and durations in one count: a count that reads the kinds of the events and how long they take meets the axioms of both theorems, put together, if and only if it is `kindTimeCount a ζ` on the domain: each kind keeps a rate `a k > 0` per unit of time of its own, and the exponent `ζ > 0` is the ….
* [`kindEvent_iff`](Trial/Power/VersionsKindTimeEvent.lean#L315): A factor per event and a rate per unit of time for each kind: a count that reads the kinds of the events and how long they take meets the shared axioms and reads of a goal only the kinds of the events before it in their order, the time spent in events of each kind, and its probability, if and only ….
* [`bestCount_iff`](Trial/Power/VersionsLikenessAxioms.lean#L355): which axioms on the count hold if all goals are alike.
* **Read first**: `RandCount` and `RandCountIff` first: the time of arrival may have any law. The files `WholeCount…` treat sure durations, the special case; `WholeCountIndep`, `…Rivals`, `RandNeeded…` show which axioms are needed. `VersionsKindTime…`: kinds and durations in one count; `VersionsLikeness…`: goals that are alike add less.
* Notes: [`weighted-metric`](notes/weighted-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (5) | [`Power/RandCount`](SafeAgents/Power/RandCount.lean) | The count where the time of arrival may have any law |
| R (10) | [`Power/RandTime`](SafeAgents/Power/RandTime.lean) | Random durations |
| P | [`Power/RandCells`](SafeAgents/Power/RandCells.lean) | A random time between two times with finitely many values |
| P | [`Power/RandCountIff`](SafeAgents/Power/RandCountIff.lean) | The axioms on the count characterise it for any law of the time of arrival |
| P | [`Power/RandDisc`](SafeAgents/Power/RandDisc.lean) | Every discount of random durations is a Laplace transform |
| P | [`Power/WholeCountAxioms`](SafeAgents/Power/WholeCountAxioms.lean) | The axioms (V0) to (V6) of a count on hierarchies |
| P | [`Power/WholeCountCore`](SafeAgents/Power/WholeCountCore.lean) | The count of the weighted metric from its axioms, the core on functions |
| P | [`Power/WholeCountData`](SafeAgents/Power/WholeCountData.lean) | What a count reads of a hierarchy |
| P | [`Power/WholeCountFamily`](SafeAgents/Power/WholeCountFamily.lean) | A family of counts, and which axioms each member meets |
| P | [`Power/WholeCountFan`](SafeAgents/Power/WholeCountFan.lean) | Every finite list of waypoints is shown by a small hierarchy |
| P | [`Power/WholeCountForm`](SafeAgents/Power/WholeCountForm.lean) | The form that the axioms force on a function of the data |
| P | [`Power/WholeCountIff`](SafeAgents/Power/WholeCountIff.lean) | The axioms (V0) to (V6) characterise the note's count |
| P | [`Power/WholeCountLocal`](SafeAgents/Power/WholeCountLocal.lean) | Counts that are a function of the data, and the axioms on that function |
| P | [`Power/WholeCountSolve`](SafeAgents/Power/WholeCountSolve.lean) | Every function of the data gives a count on hierarchies |
| P | [`Power/WholeCountWait`](SafeAgents/Power/WholeCountWait.lean) | The capability of a random wait, from axioms |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/RandNeededCount`](Trial/Power/RandNeededCount.lean) | The complete list for durations with any law, without the axioms that follow (25 conditions in place of 28; three of them follow from the others) |
| version | [`Power/RandNeededCuts`](Trial/Power/RandNeededCuts.lean) | With random times one clause of the axiom on cuts follows from the others (the shortest list for one move: the clause on two chance moves and the steady state left out) |
| version | [`Power/RandNeededSteady`](Trial/Power/RandNeededSteady.lean) | With random times the steady state axiom follows from the other axioms on a move (a shorter list for one move, with a characterisation) |
| version | [`Power/VersionsDeadline`](Trial/Power/VersionsDeadline.lean) | A count without the axiom that some wait is not fatal (the count without "some wait is not fatal") |
| version | [`Power/VersionsDeadlineIff`](Trial/Power/VersionsDeadlineIff.lean) | No deadline but the present: the counts without the axiom that some wait is not fatal (its characterisation: one further kind of count) |
| version | [`Power/VersionsKindTimeEvent`](Trial/Power/VersionsKindTimeEvent.lean) | A count that reads kinds and durations: a factor per event and a rate per unit of time (kinds and durations, only the way to a goal is read: also a factor per event for each kind) |
| version | [`Power/VersionsKindTimeRate`](Trial/Power/VersionsKindTimeRate.lean) | A count that reads kinds and durations: each kind keeps a rate of its own (kinds and durations, a wait can be split: a rate for each kind, one exponent) |
| version | [`Power/VersionsLikeness`](Trial/Power/VersionsLikeness.lean) | A count in which goals that are alike add less (goals that are alike add less) |
| version | [`Power/VersionsOwnNumbers`](Trial/Power/VersionsOwnNumbers.lean) | Numbers of the count that depend on the situation (own numbers in each situation) |
| version | [`Power/WholeCountCap`](Trial/Power/WholeCountCap.lean) | Four axioms on waits in the count replaced by one that names a capability (the twelve axioms with one axiom in place of four; same counts) |
| version | [`Power/WholeCountCopies`](Trial/Power/WholeCountCopies.lean) | The rival count with another exponent for the weight of an action (one axiom replaced: how the split of an action in two copies counts) |
| version | [`Power/WholeCountMean`](Trial/Power/WholeCountMean.lean) | The rival count that averages over a random wait (one axiom replaced: how a random wait is read) |
| verdicts | [`Power/VersionsKindTimeVerdicts`](Trial/Power/VersionsKindTimeVerdicts.lean) | A count that reads kinds and durations: verdicts on the two lists of axioms (a factor per event and split waits exclude each other; special cases and examples) |
| verdicts | [`Power/VersionsLikenessAxioms`](Trial/Power/VersionsLikenessAxioms.lean) | Which axioms on the count remain if goals that are alike add less (which axioms the count of VersionsLikeness meets if all goals are alike) |
| verdicts | [`Power/VersionsLikenessPartly`](Trial/Power/VersionsLikenessPartly.lean) | Goals that are partly alike: when each axiom on the count holds (goals that are partly alike: for which shares each axiom on the count holds) |
| needed | [`Power/RandNeeded`](Trial/Power/RandNeeded.lean) | Axioms on a move with random time: cutting a wait and monotony do not follow from others (also tools for the two files that follow it (RandNeededRules, RandNeededChance)) |
| needed | [`Power/RandNeededChance`](Trial/Power/RandNeededChance.lean) | Axioms on a move with random time: the clauses on chance around a wait are needed |
| needed | [`Power/RandNeededCountHier`](Trial/Power/RandNeededCountHier.lean) | Nothing can be left out of the shorter list for durations with any law (final theorem on the independence of the 25 conditions, for metrics on hierarchies) |
| needed | [`Power/RandNeededCountList`](Trial/Power/RandNeededCountList.lean) | None of the 25 conditions for durations with any law follows from the others (the same on the level of functions of the data) |
| needed | [`Power/RandNeededCountRivals`](Trial/Power/RandNeededCountRivals.lean) | For each axiom on the count and on one player's power, an example that meets the others (examples for 11 of the 25 conditions) |
| needed | [`Power/RandNeededCountSure`](Trial/Power/RandNeededCountSure.lean) | Which examples for sure waits do not carry over to waits with any law (two examples for sure waits fail for random ones; one axiom is needed only in some wordings) |
| needed | [`Power/RandNeededRules`](Trial/Power/RandNeededRules.lean) | Axioms on a move with random time: five more that do not follow from the others |
| needed | [`Power/WholeCountExcept`](Trial/Power/WholeCountExcept.lean) | For each axiom of the count, a count that meets all the others (the examples for WholeCountIndep) |
| needed | [`Power/WholeCountIndep`](Trial/Power/WholeCountIndep.lean) | The twelve axioms on the count of one person are independent (for random waits with finitely many values; any law: RandNeededCountList) |
| tools | [`Power/RandNeededCountFam`](Trial/Power/RandNeededCountFam.lean) | A family of counts for durations with any law, and which conditions each member meets (for the examples in RandNeededCountRivals) |
| tools | [`Power/RandNeededCountFan`](Trial/Power/RandNeededCountFan.lean) | Data with any laws occur on hierarchies with random durations (carries examples from data to hierarchies, for RandNeededCountHier) |
| tools | [`Power/RandNeededCountRead`](Trial/Power/RandNeededCountRead.lean) | Readings of the law of a time of arrival, for the examples (for the examples in RandNeededCountRivals) |
| tools | [`Power/RandNeededMix`](Trial/Power/RandNeededMix.lean) | Lots over random times, and the values that random waits can give (for RandNeededCuts) |
| tools | [`Power/VersionsKindTime`](Trial/Power/VersionsKindTime.lean) | A count that reads the kinds of the events and how long they take: definitions (definitions only: counts that read kinds and durations; the theorems are in VersionsKindTimeRate and VersionsKindTimeEvent) |
| tools | [`Power/VersionsKindTimeForm`](Trial/Power/VersionsKindTimeForm.lean) | A count that reads kinds and durations: the rule of one kind, read on all models (from one kind to all kinds, for both lists of axioms) |
| tools | [`Power/VersionsKindTimeTests`](Trial/Power/VersionsKindTimeTests.lean) | A count that reads kinds and durations: three tests on the tree with two branches (what the test trees force; for VersionsKindTimeRate and VersionsKindTimeEvent) |
| tools | [`Power/VersionsKindTimeTree`](Trial/Power/VersionsKindTimeTree.lean) | A count that reads kinds and durations: a tree with two branches (test trees for VersionsKindTimeTests) |
| tools | [`Power/WholeCountShape`](Trial/Power/WholeCountShape.lean) | The form of a count while nothing is said on random waits and on the weight of an action (first step of the characterisations in WholeCountMean and WholeCountCopies) |

### Axioms on the power of all and on long-term power

Which axioms force the aggregate over people with their numbers, and the discounted sum over time?

* [`WholeAgg.aggHierAxioms_iff`](SafeAgents/Power/WholeAggHier.lean#L254): The axioms characterise the note's level P on hierarchies: an aggregate power meets the axioms if and only if there is one `ξ > 0` such that on every hierarchy with at least one player and positive numbers of humans, for every level I of at least 0, `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))`.
* [`WholeLow.lowRand_iff`](SafeAgents/Power/RandLow.lean#L182): The characterisation, for one move with random times: a rule meets (L1) to (L4), (L5′), (L6) and (L7) if and only if, on every law of a move, it is `L = −(1/η) log₂ E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L′)]` for some `η, κ, ω > 0`, where the durations may have any law.
* [`WholeLow.lowAxiomsFree_iff`](Trial/Power/VersionsNoCompensation.lean#L327): Long-term power without the axiom against compensation: a rule meets (L1) to (L5) if and only if it is the formula with some real exponent, positive, negative or 0, and some discount.
* [`WholeLow.isWeakEquiv_iff`](Trial/Power/VersionsWeakMono.lean#L304): The weak certainty equivalents: with "a better possible end is never worse", chance is summed up by the plain mean or an exponential mean, by the worst end, or by the best end, and by nothing else.
* [`WholeLow.endAxioms_iff`](Trial/Power/VersionsEndWeight.lean#L200): Reading the power at the end leaves the rules of the note, and nothing else.
* [`WholeLow.isGreatest_worstLow`](Trial/Power/VersionsAdversary.lean#L378): the greatest value `V_L` over all that people may do is the one that is found move by move backwards.
* [`WholeLow.lowAxiomsWeak_scales_iff`](Trial/Power/VersionsTimeFlowEnds.lean#L277): the worst end or the best end, with real waits: exactly the convex scales remain.
* **Read first**: `WholeAggRule` and `WholeLowRule` state the axioms; `RandLow` admits random durations. `WholeLowTop…` admits the value `∞` at the edge. `VersionsAdversary…`: the least and the greatest long-term power over all that people may do; `VersionsTimeFlow…`: which other effects of time the axioms leave.
* Notes: [`weighted-metric`](notes/weighted-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (2) | [`Power/RandLow`](SafeAgents/Power/RandLow.lean) | Long-term power where a move may take a random time with any law |
| R (1) | [`Power/WholeAggHier`](SafeAgents/Power/WholeAggHier.lean) | The axioms on aggregate power characterise the note's level P, on hierarchies |
| R (8) | [`Power/WholeAggRule`](SafeAgents/Power/WholeAggRule.lean) | The axioms on aggregate power, on profiles |
| R (4) | [`Power/WholeLowHier`](SafeAgents/Power/WholeLowHier.lean) | Long-term powers on hierarchies, and the rule for one move |
| R (13) | [`Power/WholeLowRule`](SafeAgents/Power/WholeLowRule.lean) | The axioms on long-term power, for one move |
| R (2) | [`Power/WholeLowUnit`](SafeAgents/Power/WholeLowUnit.lean) | The axioms that the note's `metricL` meets without a constant |
| P | [`Power/WholeAggCore`](SafeAgents/Power/WholeAggCore.lean) | Groups enter an aggregate power through their values alone |
| P | [`Power/WholeAggForm`](SafeAgents/Power/WholeAggForm.lean) | The axioms on aggregate power characterise the note's level P, on profiles |
| P | [`Power/WholeAggJoin`](SafeAgents/Power/WholeAggJoin.lean) | Joining two groups of players, the real-number core of the aggregate power |
| P | [`Power/WholeLowCore`](SafeAgents/Power/WholeLowCore.lean) | From the axioms on long-term power to the rule of the note |
| P | [`Power/WholeLowCut`](SafeAgents/Power/WholeLowCut.lean) | The cut axiom on long-term power is the conjunction of four clauses |
| P | [`Power/WholeLowMetric`](SafeAgents/Power/WholeLowMetric.lean) | The axioms on long-term power characterise the note's level L |
| P | [`Power/WholeLowReal`](SafeAgents/Power/WholeLowReal.lean) | All data of one move occur, already with one model and one move |
| P | [`Power/WholeLowSat`](SafeAgents/Power/WholeLowSat.lean) | The axioms on long-term power hold exactly for the rules of the note |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/VersionsAdversary`](Trial/Power/VersionsAdversary.lean) | The worst that people may do for long-term power (the greatest and the least long-term power over all that people may do) |
| version | [`Power/VersionsAdversaryHier`](Trial/Power/VersionsAdversaryHier.lean) | The worst and the best that people may do for long-term power, on a hierarchy of models (the same for hierarchies) |
| version | [`Power/VersionsEndWeight`](Trial/Power/VersionsEndWeight.lean) | A weight of its own for the power at the end of a move (a weight of its own for the power at the end of a move) |
| version | [`Power/VersionsNoCompensation`](Trial/Power/VersionsNoCompensation.lean) | Long-term power without the axiom against compensation (long-term power without the axiom on compensation) |
| version | [`Power/VersionsNoCompensationUnit`](Trial/Power/VersionsNoCompensationUnit.lean) | Long-term power without the axiom against compensation, with a free unit (the same with a free unit) |
| version | [`Power/VersionsTimeFlow`](Trial/Power/VersionsTimeFlow.lean) | What a wait does to a distance, if times are real numbers (an effect of time is a step on a scale) |
| version | [`Power/VersionsTimeFlowEnds`](Trial/Power/VersionsTimeFlowEnds.lean) | Long-term power that reads the worst or the best end: which effects of time remain (the worst and the best end: which effects of time remain) |
| version | [`Power/VersionsTimeFlowScale`](Trial/Power/VersionsTimeFlowScale.lean) | The scales of the effect of time (which scales occur, and when two of them have the same effect) |
| version | [`Power/VersionsWeakMono`](Trial/Power/VersionsWeakMono.lean) | What is left of the certainty equivalents if more is only never worse (more is only never worse: certainty equivalents) |
| version | [`Power/VersionsWeakMonoKinds`](Trial/Power/VersionsWeakMonoKinds.lean) | The kinds of long-term power that are left if more is only never worse (more is only never worse: the five kinds, and the effect of time) |
| version | [`Power/VersionsWeakMonoRule`](Trial/Power/VersionsWeakMonoRule.lean) | Long-term power if more is only never worse (more is only never worse: rules for one move) |
| version | [`Power/WholeLowTop`](Trial/Power/WholeLowTop.lean) | Long-term power that may be infinite, for one move (later values may be infinite: definitions, for WholeLowTopForm and WholeLowTopSat) |
| version | [`Power/WholeLowTopForm`](Trial/Power/WholeLowTopForm.lean) | The axioms on long-term power fix its values at ∞ (later values may be infinite; the harder half of the characterisation in WholeLowTopSat) |
| version | [`Power/WholeLowTopSat`](Trial/Power/WholeLowTopSat.lean) | Long-term power that may be infinite, the characterisation for one move (later values may be infinite) |
| link | [`Power/WholeLowGlobal`](Trial/Power/WholeLowGlobal.lean) | Axioms on long-term power, read on whole hierarchies (two axioms on one move are equivalent to invariances on whole hierarchies) |
| verdicts | [`Power/WholeLowForms`](Trial/Power/WholeLowForms.lean) | Long-term power with durations: which forms need only the value at a cut, not the play (the library's three forms for durations, against the axiom on cuts) |
| needed | [`Power/WholeAggRivals`](Trial/Power/WholeAggRivals.lean) | The axioms on aggregate power are independent |
| needed | [`Power/WholeLowIndep`](Trial/Power/WholeLowIndep.lean) | The axioms on long-term power are independent of each other (final theorem for moves with sure waits; random times: RandNeeded, …Rules, …Chance) |
| needed | [`Power/WholeLowRivals`](Trial/Power/WholeLowRivals.lean) | Five clauses on long-term power that do not follow from the others (examples for WholeLowIndep) |
| needed | [`Power/WholeLowRivalsB`](Trial/Power/WholeLowRivalsB.lean) | Two more clauses on long-term power that do not follow from the others (examples for WholeLowIndep) |
| needed | [`Power/WholeLowSum`](Trial/Power/WholeLowSum.lean) | The steady state with a free unit does not follow from the other clauses (also for the list with a free unit in the steady state) |
| needed | [`Power/WholeLowWorstRule`](Trial/Power/WholeLowWorstRule.lean) | Two more clauses on long-term power that do not follow: rules that weigh the worst branch (examples for WholeLowIndep) |
| example | [`Power/VersionsExclude`](Trial/Power/VersionsExclude.lean) | Two people whose goals exclude each other, or do not (same powers, but the goals of two people exclude each other in one case only) |
| example | [`Power/VersionsTimeFlowExamples`](Trial/Power/VersionsTimeFlowExamples.lean) | Three effects of time on long-term power, with their scales (effects of time that are not linear) |
| tools | [`Power/VersionsTwoEnds`](Trial/Power/VersionsTwoEnds.lean) | Two possible ends: where a mean stops to increase, only one end counts (for VersionsWeakMono) |
| tools | [`Power/WholeLowGen`](Trial/Power/WholeLowGen.lean) | The ten clauses of the axioms on long-term power, and rules that average a generator (for the independence proofs in WholeLowRivals, WholeLowIndep and WholeMetricClauses) |
| tools | [`Power/WholeLowWorst`](Trial/Power/WholeLowWorst.lean) | A share of the expectation and a share of the largest value (for WholeLowWorstRule) |

### One list of axioms for the whole metric

Do the axioms leave exactly the metric of the note, with exactly one choice of its six numbers?

* **Main theorem** [`timeMetricAxioms_iff_unique`](SafeAgents/Power/RandMetricSure.lean#L305): The characterisation with exactly one choice of the numbers: a power metric on hierarchies with random durations meets the axioms if and only if there is exactly one choice of the six numbers, with the signs of `Numbers.Ok`, for which it has the values of the note's metric.
* [`WholeMetric.metricAxioms_iff`](SafeAgents/Power/WholeMetricIff.lean#L572): One list of axioms characterises the complete weighted metric (main theorem).
* [`timeMetric_sure`](SafeAgents/Power/RandMetricSure.lean#L267): On sure durations the metric for random durations is the metric for numbers.
* **Read first**: `RandMetric` states the list for durations with any law, `RandMetricSure` has the theorem. `WholeMetric…` is the list for sure durations, a special case of the metric (`timeMetric_sure`); there each of the 31 axioms is shown to be needed (`WholeMetricIndep`). `RemarksLevels` has small facts about the formulas: units, limits, numbers.
* Notes: [`weighted-metric`](notes/weighted-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (9) | [`Power/RandMetric`](SafeAgents/Power/RandMetric.lean) | The complete weighted metric where every duration may have any law |
| R (2) | [`Power/WholeMetricNumbers`](SafeAgents/Power/WholeMetricNumbers.lean) | The numbers of the complete weighted metric are determined by its values |
| P | [`Power/RandMetricIff`](SafeAgents/Power/RandMetricIff.lean) | The axioms characterise the complete weighted metric for durations with any law |
| P | [`Power/RandMetricSure`](SafeAgents/Power/RandMetricSure.lean) | Sure durations as a special case, and exactly one choice of the six numbers |
| P | [`Power/WholeMetric`](SafeAgents/Power/WholeMetric.lean) | One list of axioms for the complete weighted metric |
| P | [`Power/WholeMetricIff`](SafeAgents/Power/WholeMetricIff.lean) | The axioms characterise the complete weighted metric |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/WholeMetricTop`](Trial/Power/WholeMetricTop.lean) | The complete weighted metric with long-term power ∞ at the edge (long-term power may take the value infinity) |
| link | [`Power/SemiMarkovMetric`](Trial/Power/SemiMarkovMetric.lean) | The complete weighted metric on the SemiMarkov domain (the characterisation for any law of durations, read on models of the SemiMarkov domain) |
| link | [`Power/SemiMarkovWay`](Trial/Power/SemiMarkovWay.lean) | Models of the SemiMarkov domain as hierarchies of one model (the reading of such a model as a hierarchy, used by SemiMarkovMetric) |
| link | [`Power/WholeMetricRound`](Trial/Power/WholeMetricRound.lean) | The complete weighted metric on models of the Round domain (also compares the recursion of long-term power with that of the EMPO paper) |
| needed | [`Power/WholeMetricIndep`](Trial/Power/WholeMetricIndep.lean) | Each axiom on the complete weighted metric is independent of all the others (final theorem on the independence of the 31 axioms; waits with finitely many values) |
| needed | [`Power/WholeMetricRival`](Trial/Power/WholeMetricRival.lean) | Power metrics that break exactly one axiom on the count (the examples on the count, for WholeMetricIndep) |
| example | [`Power/RemarksLevels`](Trial/Power/RemarksLevels.lean) | Small facts about the closed formulas (numbers of examples, limits and changes of units for the closed formulas) |
| tools | [`Power/WholeMetricClauses`](Trial/Power/WholeMetricClauses.lean) | The list of axioms on the complete weighted metric, clause by clause (gives a name to each of the 31 axioms, for the independence proofs) |

### Plays that may never end

What is the metric where situations can recur?

* **Main theorem** [`endless_iff_unique`](SafeAgents/Power/EndlessRec.lean#L63): The characterisation with exactly one choice of the six numbers.
* [`tendsto_timeCut_powers`](Trial/Power/VersionsCutTime.lean#L410): individual power and the power of all have the same limits, too.
* [`timedLow_close`](Trial/Power/VersionsCutTimeLong.lean#L27): for each number of steps, the cut at `T` changes the value by at most `C e^(−ω T)`.
* **Read first**: `EndlessCut`, `EndlessLimit`, `EndlessMetric`, `EndlessAxioms`; the theorem is in `EndlessRec`. `VersionsCutTime…`: plays cut after a length of time instead of a number of steps.
* Notes: [`weighted-metric`](notes/weighted-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (10) | [`Power/EndlessAxioms`](SafeAgents/Power/EndlessAxioms.lean) | Axioms for the complete metric where plays may never end |
| R (7) | [`Power/EndlessCut`](SafeAgents/Power/EndlessCut.lean) | A hierarchy of models whose plays are cut after some steps |
| R (2) | [`Power/EndlessLimit`](SafeAgents/Power/EndlessLimit.lean) | Values that may be infinite, and limits of a step that is repeated |
| R (1) | [`Power/EndlessMetric`](SafeAgents/Power/EndlessMetric.lean) | The power of all where counts may be infinite, and the limit of long-term power |
| R (4) | [`Power/EndlessValues`](SafeAgents/Power/EndlessValues.lean) | The metric on cut plays, step by step |
| P | [`Power/EndlessIff`](SafeAgents/Power/EndlessIff.lean) | The axioms characterise the complete metric also where plays never end |
| P | [`Power/EndlessKernels`](SafeAgents/Power/EndlessKernels.lean) | The steps of the two recursions on a hierarchy |
| P | [`Power/EndlessRec`](SafeAgents/Power/EndlessRec.lean) | One choice of the six numbers, and the note's recursion for the count |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/VersionsCutTime`](Trial/Power/VersionsCutTime.lean) | A play that is cut when a time has passed (plays cut after a length of time: the counts, I_h and P) |
| version | [`Power/VersionsCutTimeLong`](Trial/Power/VersionsCutTimeLong.lean) | Long-term power if a play is cut at a time: the limits (the same for long-term power) |
| link | [`Power/EndlessLow`](Trial/Power/EndlessLow.lean) | Endless plays: when long-term power is the only bounded solution of the note's recursion (where time runs on, the limit over cut plays is the only bounded solution) |
| link | [`Power/VersionsTimeRunsOn`](Trial/Power/VersionsTimeRunsOn.lean) | Time runs on exactly if any given time holds only finitely many steps (time runs on exactly if a given time holds finitely many steps) |
| example | [`Power/EndlessExample`](Trial/Power/EndlessExample.lean) | An endless play in closed form: one of `m` things, again and again (count and long-term power in closed form; when the count is finite) |
| tools | [`Power/VersionsCutTimeLow`](Trial/Power/VersionsCutTimeLow.lean) | The value `V_L` of a play that is cut at a time (for VersionsCutTimeLong) |
| tools | [`Power/VersionsCutTimeParts`](Trial/Power/VersionsCutTimeParts.lean) | What counts before and after a cut at a time `T` (for VersionsCutTimeLow) |

### Models that are uncertain among several

What is the metric if it is not known which of several models holds?

* [`Uncertain.eachModel_eachPerson_iff`](Trial/Power/UncertainModels.lean#L360): each model and each person: exactly one version is left.
* [`Uncertain.onlyChances_iff`](Trial/Power/UncertainGoals.lean#L233): "chances first" is the only version that reads nothing but the averaged chances and gives the known metric if the chances are known.
* [`Uncertain.sameInEach_onlyChances_iff`](Trial/Power/UncertainClash.lean#L230): "The same in each model" and "only the chances count" exclude each other, but for a single person and `ζ = 1`.
* [`Uncertain.eachPerson_onlyChances_iff`](Trial/Power/UncertainClash.lean#L297): "Only the prospects of each person count" and "only the chances count" go together exactly if `ζ = 1`, for versions that give the known metric if the chances are known.
* [`Uncertain.modelsLast_eachPerson_iff`](Trial/Power/UncertainModels.lean#L610): `modelsLast lam` reads only the prospects of each person, taken alone, exactly if `lam = ξ`.
* [`Uncertain.personsLast_eachModel_iff`](Trial/Power/UncertainModels.lean#L641): `personsLast lam` is at least as great whenever everybody's power is so in each model, exactly if `lam = ξ`.
* [`Uncertain.exchange_iff_mean`](Trial/Power/UncertainMean.lean#L466): the three demands hold exactly for the mean.
* [`Uncertain.beliefs_timeRule`](Trial/Power/UncertainLearning.lean#L517): long-term power on beliefs.
* [`Uncertain.look_iff`](Trial/Power/UncertainLook.lean#L115): exactly one version for uncertain models gives the known metric for a certain model and is changed by no look on average: `U = −(1/η) log₂ ∑_m p(m) 2^(−η f(m))`.
* **Read first**: `UncertainModels` (from the powers), `UncertainGoals` (from the chances of the goals), `UncertainClash` (which demands exclude each other), `UncertainLearning` (what an observation changes, distances, over time), `UncertainLeast` (how much averaged chances can hide), `UncertainLook` (the only version that a mere look leaves unchanged on average). `UncertainMean` is a theorem on means that the first one uses. For one person whose situation is not known: `CountInfo…`.
* Notes: [`weighted-metric`](notes/weighted-metric.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/UncertainGoals`](Trial/Power/UncertainGoals.lean) | Power when it is uncertain which of several models holds: the chances of the goals first (power from the chances of the goals, averaged over the models) |
| version | [`Power/UncertainModels`](Trial/Power/UncertainModels.lean) | Power when it is uncertain which of several models holds: the models or the persons first (power if it is uncertain which model holds: first over the persons or first over the models) |
| verdicts | [`Power/UncertainAggregateRandomCoupled`](Trial/Power/UncertainAggregateRandomCoupled.lean) | Aggregate time rules for coupled random waits (aggregate random-wait time rules under observed coupling, replacing product law by uncorrelated discount and continuation) |
| verdicts | [`Power/UncertainAggregateRandomEdge`](Trial/Power/UncertainAggregateRandomEdge.lean) | Edge extensions of the aggregate independent-wait time rules (aggregate random-wait time rules at edge observations with explicit continuation equation) |
| verdicts | [`Power/UncertainClash`](Trial/Power/UncertainClash.lean) | Uncertain models: which demands go together (which demands go together if it is uncertain which model holds) |
| verdicts | [`Power/UncertainLearning`](Trial/Power/UncertainLearning.lean) | Uncertain models: what an observation changes, how far the versions are apart, and long-term power (what an observation changes, how far the versions are apart, long-term power on beliefs) |
| verdicts | [`Power/UncertainLeast`](Trial/Power/UncertainLeast.lean) | How much averaged chances can hide: the least bound (how much averaged chances can hide: the bound is the least one) |
| verdicts | [`Power/UncertainLook`](Trial/Power/UncertainLook.lean) | A look that changes nothing for the persons (the only version for uncertain models that a mere look leaves unchanged on average) |
| example | [`Power/RemarksBeliefs`](Trial/Power/RemarksBeliefs.lean) | Small facts about beliefs: which model holds, and what others do (beliefs on models with the persons last, after a waypoint, and on new options of others) |
| example | [`Power/RemarksUncertain`](Trial/Power/RemarksUncertain.lean) | Small facts about uncertain models and about the rates of time (two doors in two models, what has been seen as the situation, rates that add up) |
| tools | [`Power/UncertainMean`](Trial/Power/UncertainMean.lean) | Only the mean does not see how two drawn numbers go together (for UncertainModels: only the mean does not see how two drawn numbers go together) |
|  | [`Power/UncertainAggregateMeasure`](Trial/Power/UncertainAggregateMeasure.lean) | The models-last time rule on an arbitrary measure space |
|  | [`Power/UncertainAggregateRandom`](Trial/Power/UncertainAggregateRandom.lean) | Aggregate count-derived hierarchy powers with independent random waits |
|  | [`Power/UncertainAtomicMeasure`](Trial/Power/UncertainAtomicMeasure.lean) | Countable-support priors on a general measurable model space |
|  | [`Power/UncertainAtomicTimeRule`](Trial/Power/UncertainAtomicTimeRule.lean) | Aggregate time rules for atomic priors on an arbitrary model space |
|  | [`Power/UncertainCorrelatedWait`](Trial/Power/UncertainCorrelatedWait.lean) | A correlated random wait need not give the mean-discount `TimeRule` |
|  | [`Power/UncertainCountable`](Trial/Power/UncertainCountable.lean) | Bayesian updating with countably many models |
|  | [`Power/UncertainCountableExample`](Trial/Power/UncertainCountableExample.lean) | A non-vacuous countable Bayesian update |
|  | [`Power/UncertainCountableModelDiscount`](Trial/Power/UncertainCountableModelDiscount.lean) | Countably many models with model-dependent discounts |
|  | [`Power/UncertainCountableObstruction`](Trial/Power/UncertainCountableObstruction.lean) | An obstruction to countable Bayes normalization without summability |
|  | [`Power/UncertainCountableSummability`](Trial/Power/UncertainCountableSummability.lean) | The weighted summability hypothesis in the countable Bayes rule is necessary |
|  | [`Power/UncertainCountableTime`](Trial/Power/UncertainCountableTime.lean) | The belief time rule for countably many models |
|  | [`Power/UncertainCountableTimeCounterexample`](Trial/Power/UncertainCountableTimeCounterexample.lean) | Summability is essential for the countable belief time rule |
|  | [`Power/UncertainCountableZero`](Trial/Power/UncertainCountableZero.lean) | The boundary case `η = 0` of the countable belief rule |
|  | [`Power/UncertainDegenerateWait`](Trial/Power/UncertainDegenerateWait.lean) | Mean-discount steps when the wait discount is degenerate |
|  | [`Power/UncertainGeneralizedFixedPoint`](Trial/Power/UncertainGeneralizedFixedPoint.lean) | A non-factorized mean-discount fixed point |
|  | [`Power/UncertainHierarchies`](Trial/Power/UncertainHierarchies.lean) | Uncertainty among whole hierarchies |
|  | [`Power/UncertainHierarchyModelDiscount`](Trial/Power/UncertainHierarchyModelDiscount.lean) | Uncertainty among hierarchies with model-dependent waits |
|  | [`Power/UncertainIndependentHierarchy`](Trial/Power/UncertainIndependentHierarchy.lean) | Independent random waits on finite hierarchies |
|  | [`Power/UncertainIndependentWait`](Trial/Power/UncertainIndependentWait.lean) | Independent random waits and model-dependent discounts |
|  | [`Power/UncertainIndependentWaitCap`](Trial/Power/UncertainIndependentWaitCap.lean) | Independent random waits through the exponent-one count rule |
|  | [`Power/UncertainLookLoss`](Trial/Power/UncertainLookLoss.lean) | Looks and losses with observation-dependent post-act values |
|  | [`Power/UncertainMeasure`](Trial/Power/UncertainMeasure.lean) | Bayesian updating on a general measurable model space |
|  | [`Power/UncertainMeasureCounterexample`](Trial/Power/UncertainMeasureCounterexample.lean) |  |
|  | [`Power/UncertainMeasureMetric`](Trial/Power/UncertainMeasureMetric.lean) | Integral models-last levels and weighted distances |
|  | [`Power/UncertainMeasureModelDiscount`](Trial/Power/UncertainMeasureModelDiscount.lean) | Aggregate time rules with model-dependent discounts on a measure space |
|  | [`Power/UncertainMeasureSharpness`](Trial/Power/UncertainMeasureSharpness.lean) | Sharpness of the general-measure aggregate time rule |
|  | [`Power/UncertainModelDiscount`](Trial/Power/UncertainModelDiscount.lean) | Uncertain models with model-dependent waits |
|  | [`Power/UncertainPosteriorTime`](Trial/Power/UncertainPosteriorTime.lean) | Aggregate time rules after Bayesian observations on a general model space |
|  | [`Power/UncertainRandomCountBridge`](Trial/Power/UncertainRandomCountBridge.lean) | Finite independent waits: a bridge from `eventRule` to the random-wait metric |
|  | [`Power/UncertainRandomWaitObserved`](Trial/Power/UncertainRandomWaitObserved.lean) | Observed random-wait hierarchy steps and the exact mean-discount condition |
|  | [`Power/UncertainSequentialLooks`](Trial/Power/UncertainSequentialLooks.lean) | Successive looks under an uncertain model |
|  | [`Power/UncertainSupport`](Trial/Power/UncertainSupport.lean) | Uncertain models with infinitely many models of finite support |
|  | [`Power/UncertainTimeRuleFixedPoint`](Trial/Power/UncertainTimeRuleFixedPoint.lean) | The discounted `TimeRule` as a finite fixed-point equation |

### What a person can reach while others act, too

Which chance of a goal counts if it also depends on what the other people and the robot do?

* [`Others.believed_iff`](Trial/AxiomPool/OthersBelief.lean#L238): The best mean chance over a belief: a reading has the five axioms exactly if there is a law on each list of options of the others such that the reading is the best mean chance on all tables of chances.
* [`Others.shown_iff`](Trial/AxiomPool/OthersReadings.lean#L639): If one own option is enough: a reading has the four axioms and `AxiomShown` exactly if it is `sureShown` on all tables of chances.
* [`Others.seeing_iff`](Trial/AxiomPool/OthersReadings.lean#L679): If one option of the others is enough: a reading has the four axioms and `AxiomSeeing` exactly if it is `sureSeeing` on all tables of chances.
* [`Others.hidden_iff`](Trial/AxiomPool/OthersReadings.lean#L760): If lots add nothing new, for neither side: a reading has `AxiomSure`, `AxiomRise`, `AxiomOwnLots` and `AxiomOthersLots` exactly if it is the sure chance with secret lots, `sureHidden`, on all tables of chances.
* [`Others.atOnce_iff`](Trial/AxiomPool/OthersAtOnce.lean#L103): The only reading that counts what can be made sure of and that both sides can reach at once is the sure chance with secret lots.
* [`Others.beliefs_iff`](Trial/AxiomPool/OthersBeliefs.lean#L327): A set of beliefs: a reading has the five axioms exactly if there is a nonempty set of laws on each list of options of the others such that the reading is the best chance that some lot gives under each of them.
* [`Others.cautious_iff`](Trial/AxiomPool/OthersRobot.lean#L221): A belief about the people and caution about the robot: a reading for three sides has the seven axioms exactly if it is the mixed reading for some belief, on all tables of chances.
* [`Others.not_adds_of_others`](Trial/AxiomPool/OthersBelief.lean#L268): A belief about the others or more options never help: not both.
* [`Others.named_goal`](Trial/AxiomPool/OthersReadings.lean#L584): Goals that name the own option: if the goal is reached only with the option `a`, each reading with the four axioms gives the least chance over what the others may do.
* [`Others.Contest.sureAlong_isGreatest`](Trial/AxiomPool/OthersPlay.lean#L426): For a goal that is a path the sure chances are multiplied: the greatest chance of the path that some plan of the person makes sure of is the product of the sure chances of the moves.
* [`Others.Contest.total_fewer`](Trial/AxiomPool/OthersPlay.lean#L577): With fewer options of the others the sum over all paths does not fall.
* **Read first**: `OthersTable` has the table of all verdicts. The files behind it: `OthersReadings` (sure chances), `OthersBelief` (a belief), `OthersAtOnce` (both sides at once), `OthersBeliefs` (several beliefs), `OthersRobot` (the robot apart from the people), `OthersPlay` (whole plays), `OthersCount` (whole plays with volumes and discounting); `OthersValue` has the minimax theorem. `Others` and `OthersGames` are earlier: a round with a second player, and the power of a group.
* Notes: [`weighted-metric`](notes/weighted-metric.md), [`axiom-pool`](notes/axiom-pool.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`AxiomPool/OthersGoals`](SafeAgents/AxiomPool/OthersGoals.lean) | The pool of axioms: humans and goals without influence, links and delays |
| P | [`AxiomPool/OthersGames`](SafeAgents/AxiomPool/OthersGames.lean) | The pool of axioms: examples with a second player, and the power of groups |
| verdicts | [`AxiomPool/Others`](SafeAgents/AxiomPool/Others.lean) | The pool of axioms: freedom of choice when others move too |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`AxiomPool/OthersBelief`](Trial/AxiomPool/OthersBelief.lean) | A belief about the others (a belief about the others, from the sum of the chances of exclusive goals) |
| version | [`AxiomPool/OthersBeliefs`](Trial/AxiomPool/OthersBeliefs.lean) | Several beliefs at once, and the least mean (a set of beliefs about the others) |
| version | [`AxiomPool/OthersCount`](Trial/AxiomPool/OthersCount.lean) | New options of the others: the count with volumes and discounting (sure chances in a whole play, with volumes and discounting; new options of others) |
| version | [`AxiomPool/OthersPlay`](Trial/AxiomPool/OthersPlay.lean) | What a person can make sure of in a whole play (sure chances in a whole play) |
| version | [`AxiomPool/OthersReadings`](Trial/AxiomPool/OthersReadings.lean) | Which number describes what a person can reach while others act, too (sure chances: seen by the others, with secret lots, seeing the others) |
| version | [`AxiomPool/OthersRobot`](Trial/AxiomPool/OthersRobot.lean) | A belief about the other people and caution about the robot (a belief about the other people and caution about the robot) |
| verdicts | [`AxiomPool/OthersAtOnce`](Trial/AxiomPool/OthersAtOnce.lean) | Can both sides get at the same time what their numbers say? (whether both sides can get their numbers at the same time) |
| verdicts | [`AxiomPool/OthersJoined`](Trial/AxiomPool/OthersJoined.lean) | Players who join, with the humans they stand for (coalitions and annexations, seen from the power of all humans together) |
| verdicts | [`AxiomPool/OthersNeeded`](Trial/AxiomPool/OthersNeeded.lean) | No axiom in the lists can be left out (no axiom in the lists of the other files can be left out) |
| verdicts | [`AxiomPool/OthersTable`](Trial/AxiomPool/OthersTable.lean) | The table of verdicts: four readings, fifteen axioms (fifteen axioms and four readings) |
| tools | [`AxiomPool/OthersValue`](Trial/AxiomPool/OthersValue.lean) | What a person can make sure of, whatever the others do (the sure chance with secret lots (minimax theorem), and what the other files use of it) |
|  | [`AxiomPool/OthersAbsorbingTotalReward`](Trial/AxiomPool/OthersAbsorbingTotalReward.lean) | Undiscounted total reward with absorption |
|  | [`AxiomPool/OthersBlockSaddle`](Trial/AxiomPool/OthersBlockSaddle.lean) | The finite saddle structure of two-state cycle means |
|  | [`AxiomPool/OthersCesaroDual`](Trial/AxiomPool/OthersCesaroDual.lean) | Cesàro and memoryless-profile algebra under reward negation |
|  | [`AxiomPool/OthersClosedWalkOptimality`](Trial/AxiomPool/OthersClosedWalkOptimality.lean) | Memoryless responses to compatible finite walks |
|  | [`AxiomPool/OthersCorrelatedMany`](Trial/AxiomPool/OthersCorrelatedMany.lean) | Correlated and independent opponents with arbitrarily many binary sides |
|  | [`AxiomPool/OthersDiscountedContest`](Trial/AxiomPool/OthersDiscountedContest.lean) | Discounted contests that need not end |
|  | [`AxiomPool/OthersDiscountedDeterminacy`](Trial/AxiomPool/OthersDiscountedDeterminacy.lean) | Vanishing-discount proof of finite memoryless determinacy |
|  | [`AxiomPool/OthersDiscountedLimit`](Trial/AxiomPool/OthersDiscountedLimit.lean) | Discounted values at the undiscounted boundary |
|  | [`AxiomPool/OthersDiscountedSaddle`](Trial/AxiomPool/OthersDiscountedSaddle.lean) | Vanishing-discount saddle extraction for finite mean-payoff arenas |
|  | [`AxiomPool/OthersDummySides`](Trial/AxiomPool/OthersDummySides.lean) | Dummy independent sides do not change a binary projection game |
|  | [`AxiomPool/OthersEnergyGames`](Trial/AxiomPool/OthersEnergyGames.lean) | Energy games on finite weighted turn-based arenas |
|  | [`AxiomPool/OthersEnergyHistoryDeterminacy`](Trial/AxiomPool/OthersEnergyHistoryDeterminacy.lean) | Energy games with arbitrary history-dependent strategies |
|  | [`AxiomPool/OthersEnergyHistoryMax`](Trial/AxiomPool/OthersEnergyHistoryMax.lean) | Memoryless sufficiency for energy games against history-dependent opponents |
|  | [`AxiomPool/OthersEnergyPotential`](Trial/AxiomPool/OthersEnergyPotential.lean) | Energy potential certificate for Max on finite turn-based arenas |
|  | [`AxiomPool/OthersEnergyPotentialHistory`](Trial/AxiomPool/OthersEnergyPotentialHistory.lean) | Energy potentials against history-dependent opponents |
|  | [`AxiomPool/OthersFiniteHorizonMeanPayoff`](Trial/AxiomPool/OthersFiniteHorizonMeanPayoff.lean) | Finite-horizon backward induction on finite turn-based mean-payoff arenas |
|  | [`AxiomPool/OthersFiniteMatrixObstruction`](Trial/AxiomPool/OthersFiniteMatrixObstruction.lean) | A finite-matrix obstruction |
|  | [`AxiomPool/OthersFixedReachable`](Trial/AxiomPool/OthersFixedReachable.lean) | Fixed-strategy reachable domains for mean-payoff certificates |
|  | [`AxiomPool/OthersFourSides`](Trial/AxiomPool/OthersFourSides.lean) | Four independent sides in one move |
|  | [`AxiomPool/OthersFourVoteAtOnce`](Trial/AxiomPool/OthersFourVoteAtOnce.lean) | A correlated four-sided whole-play vote |
|  | [`AxiomPool/OthersFourVotePlay`](Trial/AxiomPool/OthersFourVotePlay.lean) | Forcing results in the four-sided whole-play vote game |
|  | [`AxiomPool/OthersGaugePotential`](Trial/AxiomPool/OthersGaugePotential.lean) | Gauge normalization of mean-payoff potentials |
|  | [`AxiomPool/OthersGeneralDummy`](Trial/AxiomPool/OthersGeneralDummy.lean) | Arbitrary payoff-irrelevant sides in a finite one-move game |
|  | [`AxiomPool/OthersGlobalCertificateCharacterization`](Trial/AxiomPool/OthersGlobalCertificateCharacterization.lean) | Constant-value arenas are exactly those with matching global certificates |
|  | [`AxiomPool/OthersHistoryEnergy`](Trial/AxiomPool/OthersHistoryEnergy.lean) | Energy games against history-dependent opponents |
|  | [`AxiomPool/OthersHistoryMeanPayoff`](Trial/AxiomPool/OthersHistoryMeanPayoff.lean) | Cesàro averages along history-dependent plays |
|  | [`AxiomPool/OthersHistoryOptimality`](Trial/AxiomPool/OthersHistoryOptimality.lean) | History-independent optimality from finite memoryless determinacy |
|  | [`AxiomPool/OthersHistoryStrategySemantics`](Trial/AxiomPool/OthersHistoryStrategySemantics.lean) | Arbitrary-history strategies and a closed-walk energy certificate |
|  | [`AxiomPool/OthersIndependentVertex`](Trial/AxiomPool/OthersIndependentVertex.lean) | The pure-profile vertex principle for independent one-move opponents |
|  | [`AxiomPool/OthersInfiniteOptions`](Trial/AxiomPool/OthersInfiniteOptions.lean) | Infinitely many options: the finite attainment theorem can fail |
|  | [`AxiomPool/OthersInfiniteOptionsCompact`](Trial/AxiomPool/OthersInfiniteOptionsCompact.lean) | Infinite option sets for the readings of Section 7.3 |
|  | [`AxiomPool/OthersInfiniteOptionsMany`](Trial/AxiomPool/OthersInfiniteOptionsMany.lean) | Infinite option spaces with independent sides |
|  | [`AxiomPool/OthersInfiniteReach`](Trial/AxiomPool/OthersInfiniteReach.lean) | An infinite reachability contest |
|  | [`AxiomPool/OthersInfiniteSafety`](Trial/AxiomPool/OthersInfiniteSafety.lean) | Safety objectives on an infinite arena |
|  | [`AxiomPool/OthersIrrelevantOpponentMeanPayoff`](Trial/AxiomPool/OthersIrrelevantOpponentMeanPayoff.lean) | Mean-payoff determinacy with a payoff-and-transition-irrelevant opponent |
|  | [`AxiomPool/OthersJointProfile`](Trial/AxiomPool/OthersJointProfile.lean) | The Cesàro limit of a joint optimal memoryless profile |
|  | [`AxiomPool/OthersLocalReachablePotentials`](Trial/AxiomPool/OthersLocalReachablePotentials.lean) | Explicit one-sided path potentials on per-start strategy-reachable domains |
|  | [`AxiomPool/OthersMajority`](Trial/AxiomPool/OthersMajority.lean) | Strict-majority tables with independent binary sides |
|  | [`AxiomPool/OthersManyInfiniteReach`](Trial/AxiomPool/OthersManyInfiniteReach.lean) | Many independent sides in an infinite reachability play |
|  | [`AxiomPool/OthersManyPlay`](Trial/AxiomPool/OthersManyPlay.lean) | Finite-depth simultaneous plays with arbitrarily many sides |
|  | [`AxiomPool/OthersManySides`](Trial/AxiomPool/OthersManySides.lean) | Many independent sides in one move |
|  | [`AxiomPool/OthersManyVotePlay`](Trial/AxiomPool/OthersManyVotePlay.lean) | Whole-play vote contests with arbitrarily many sides |
|  | [`AxiomPool/OthersMeanPayoff`](Trial/AxiomPool/OthersMeanPayoff.lean) | Finite two-player mean-payoff games |
|  | [`AxiomPool/OthersMeanPayoffDeterminacy`](Trial/AxiomPool/OthersMeanPayoffDeterminacy.lean) | Finite memoryless determinacy for general mean-payoff arenas |
|  | [`AxiomPool/OthersMeanPayoffHistoryOptimality`](Trial/AxiomPool/OthersMeanPayoffHistoryOptimality.lean) |  |
|  | [`AxiomPool/OthersMemorylessMeanPayoff`](Trial/AxiomPool/OthersMemorylessMeanPayoff.lean) | Finite memoryless enumeration for mean-payoff games |
|  | [`AxiomPool/OthersOneControllerMeanPayoff`](Trial/AxiomPool/OthersOneControllerMeanPayoff.lean) | Memoryless determinacy on one-controller finite arenas |
|  | [`AxiomPool/OthersOneExceptionalMeanPayoff`](Trial/AxiomPool/OthersOneExceptionalMeanPayoff.lean) | Mean-payoff determinacy with one exceptional state |
|  | [`AxiomPool/OthersOneOwnerMeanPayoff`](Trial/AxiomPool/OthersOneOwnerMeanPayoff.lean) | One-owner finite mean-payoff arenas |
|  | [`AxiomPool/OthersOnePlayerBuchi`](Trial/AxiomPool/OthersOnePlayerBuchi.lean) | One-player Büchi objectives |
|  | [`AxiomPool/OthersOnePlayerEnergy`](Trial/AxiomPool/OthersOnePlayerEnergy.lean) | One-player energy games with memoryless strategies |
|  | [`AxiomPool/OthersOnePlayerMeanPayoff`](Trial/AxiomPool/OthersOnePlayerMeanPayoff.lean) | One-player undiscounted mean payoff on finite arenas |
|  | [`AxiomPool/OthersOneSidedCertificateCharacterization`](Trial/AxiomPool/OthersOneSidedCertificateCharacterization.lean) | One-sided global mean-payoff certificates at a threshold |
|  | [`AxiomPool/OthersParityTables`](Trial/AxiomPool/OthersParityTables.lean) | General-`k` binary parity tables |
|  | [`AxiomPool/OthersPathPotential`](Trial/AxiomPool/OthersPathPotential.lean) | Potential certificates from bounded finite-path totals |
|  | [`AxiomPool/OthersPotentialDomainAudit`](Trial/AxiomPool/OthersPotentialDomainAudit.lean) | Domain audit and arbitrary-play corollaries for mean-payoff certificates |
|  | [`AxiomPool/OthersPotentialMeanPayoff`](Trial/AxiomPool/OthersPotentialMeanPayoff.lean) | Potential certificates for undiscounted mean-payoff games |
|  | [`AxiomPool/OthersProfileEnergy`](Trial/AxiomPool/OthersProfileEnergy.lean) | Energy games under finite memoryless strategy profiles |
|  | [`AxiomPool/OthersReachableDomainAudit`](Trial/AxiomPool/OthersReachableDomainAudit.lean) | Audit: graph reachability is too large a certificate domain |
|  | [`AxiomPool/OthersReachablePathPotential`](Trial/AxiomPool/OthersReachablePathPotential.lean) | Finite-path potentials on optimal strategy-reachable domains |
|  | [`AxiomPool/OthersRestrictedArena`](Trial/AxiomPool/OthersRestrictedArena.lean) | Mean-payoff certificates on an explicitly restricted arena |
|  | [`AxiomPool/OthersRewardOnlyMeanPayoff`](Trial/AxiomPool/OthersRewardOnlyMeanPayoff.lean) | Mean-payoff determinacy for reward-only arenas |
|  | [`AxiomPool/OthersRobotBlind`](Trial/AxiomPool/OthersRobotBlind.lean) | The cautious reading when the robot does not see what the other people do |
|  | [`AxiomPool/OthersTernarySides`](Trial/AxiomPool/OthersTernarySides.lean) | Ternary agreement tables beyond three sides |
|  | [`AxiomPool/OthersThreeSides`](Trial/AxiomPool/OthersThreeSides.lean) | Three independent sides in one move |
|  | [`AxiomPool/OthersTrioPlay`](Trial/AxiomPool/OthersTrioPlay.lean) | Three-sided whole plays |
|  | [`AxiomPool/OthersTwoStateDeterminacy`](Trial/AxiomPool/OthersTwoStateDeterminacy.lean) |  |
|  | [`AxiomPool/OthersTwoStateExamples`](Trial/AxiomPool/OthersTwoStateExamples.lean) | Checked two-state examples with non-binary values |
|  | [`AxiomPool/OthersTwoStateFiniteEnumeration`](Trial/AxiomPool/OthersTwoStateFiniteEnumeration.lean) | Finite enumeration of memoryless profiles on the two-state arena |
|  | [`AxiomPool/OthersTwoStateGeneral`](Trial/AxiomPool/OthersTwoStateGeneral.lean) | General finite two-state mean-payoff games |
|  | [`AxiomPool/OthersTwoStateMeanPayoff`](Trial/AxiomPool/OthersTwoStateMeanPayoff.lean) | A two-state mean-payoff game solved by vanishing discount |
|  | [`AxiomPool/OthersTwoStateSaddle`](Trial/AxiomPool/OthersTwoStateSaddle.lean) | Finite saddle-point proof of two-state mean-payoff determinacy |
|  | [`AxiomPool/OthersUniformCycleMean`](Trial/AxiomPool/OthersUniformCycleMean.lean) | Mean-payoff games whose simple cycles have one common mean |
|  | [`AxiomPool/OthersUniformPotential`](Trial/AxiomPool/OthersUniformPotential.lean) | Uniform discounted optimality and global potentials on constant-value arenas |
|  | [`AxiomPool/OthersValueTightGlobal`](Trial/AxiomPool/OthersValueTightGlobal.lean) | State-dependent one-sided potentials on finite mean-payoff arenas |
|  | [`AxiomPool/OthersValueTightSemantics`](Trial/AxiomPool/OthersValueTightSemantics.lean) | Value-tight certificates: telescoping and a semantic obstruction |
|  | [`AxiomPool/OthersVanishingDiscount`](Trial/AxiomPool/OthersVanishingDiscount.lean) | Vanishing-discount determinacy for arbitrary finite turn-based arenas |
|  | [`AxiomPool/OthersVoteMajorityK`](Trial/AxiomPool/OthersVoteMajorityK.lean) | Majority coalitions in the whole-play vote contest with `k` voters |
|  | [`AxiomPool/OthersVoteWholePlay`](Trial/AxiomPool/OthersVoteWholePlay.lean) | Three sides in a whole play: a repeated majority vote |

### A model that is only roughly right

How far off are the metric and the robot's behaviour if the chances in the model are not quite right?

* [`HierProposal.KeepsLimits.harm_world`](Trial/Rules/RoughLimits.lean#L418): Harm in the world.
* [`HierProposal.KeepsLimits.harm_world_upto`](Trial/Rules/RoughLimits.lean#L454): Harm in the world, if the chances are right up to a factor.
* [`HierProposal.KeepsLimits.harm_against`](Trial/Rules/RoughLimits.lean#L698): Compared with anybody else.
* [`HierProposal.KeepsLimits.harm_worst_world`](Trial/Rules/RoughLimits.lean#L1010): Harm in the world, for a robot that prepares for the worst.
* [`HierProposal.KeepsLimits.harm_unknown`](Trial/Rules/RoughForecast.lean#L325): The limit on harm in a world that is not known: let one of several worlds hold, each with its weight, and let the robot's model misplace at most the chance `δ` in each step, against the forecast of somebody who knows the weights and the past.
* [`HierProposal.KeepsLimits.harm_apart`](Trial/Rules/RoughApart.lean#L549): The limit on harm holds on average over the draws, without any error: let the errors of different parts have nothing to do with each other, and let the robot's model be right on average in each step.
* [`HierProposal.KeepsLimits.harm_apart_rare`](Trial/Rules/RoughApart.lean#L699): In a single world the limit on harm is rarely missed by much more than `√n δ`: let each error misplace at most the chance `δ` in its step.
* [`Team.harm_forecast`](Trial/Rules/RoughTeam.lean#L282): Harm, for a robot whose forecast of the others is only roughly right.
* [`Team.harm_tables`](Trial/Rules/RoughTeam.lean#L950): Common tables of risks.
* [`OpenHier.KeepsLot.harm_world`](Trial/Rules/RoughAccount.lean#L210): One robot with a model that is wrong by at most `δ` in each step.
* [`Team.Affords.harm_world`](Trial/Rules/RoughAccount.lean#L301): Robots with different models that share a table of risks.
* [`Pile.own_tables_fail`](Trial/Rules/RoughTables.lean#L937): Own tables are not enough.
* [`Pile.error_attained`](Trial/Rules/RoughTables.lean#L1178): The error term cannot be improved: in a model in which the harm never happens, and which misplaces at most the chance `δ` in each step, the least chance of the harm is 0, and in the world it is `1 − (1 − δ)^n` whatever the robot does.
* [`Rough.near_fixed`](Trial/Rules/RoughRule.lean#L124): A model that is only roughly right, with a fixed behaviour of the robot: the errors of the single steps add up.
* [`Rough.near_rule`](Trial/Rules/RoughRule.lean#L423): A model that is only roughly right, with a robot that follows the rule of the note: the error stays bounded.
* [`Rough.near_rule_sharp`](Trial/Rules/RoughSharp.lean#L729): a model that is only roughly right, and a robot that follows the soft rule: the sharper bound.
* [`Rough.near_power`](Trial/Rules/RoughGrowsLeast.lean#L226): The powers of the persons and of everybody differ by at most `powerSharp` bits.
* [`Rough.error_grows`](Trial/Rules/RoughGrowsFactor.lean#L263): if the robot follows the soft rule, small errors at the edge have to grow by a factor with every move.
* [`Rough.errors_grow`](Trial/Rules/RoughGrowsLevel.lean#L978): The errors can come as close as one likes to `(1 + 2β/η)^n ε₀` bits for the long-term level and to `(1 + η ((1 + 2β/η)^n − 1)) ε₀` bits for the power, in the same two hierarchies and the same situation, although all chances and times are the same and the values at the end differ by at most `ε₀` ….
* [`Rough.bounds_iff`](Trial/Rules/RoughGrowsLeast.lean#L364): The least bounds.
* [`Rough.bound_iff`](Trial/Rules/RoughGrowsFactor.lean#L364): for `η ≥ 1` the least bound is `(1 + 2β)^n ε₀`.
* [`Rough.near_even`](Trial/Rules/RoughEven.lean#L546): If all moves of a situation take equally long, the powers differ by at most `evenPower` bits and the long-term levels by at most `g^n ε₀` bits, with `g = evenPace m` and `n` moves left.
* [`Rough.copies_grow`](Trial/Rules/RoughEvenGrows.lean#L996): With many equal actions, the errors can come as close as one likes to `g^n ε₀` bits for the long-term level and to `(1 + 2β/(g − 1) (g^n − 1)) ε₀` bits for the power, with `g = 2β/η − 1`, in the same two hierarchies, and although every move takes the time 1.
* [`Rough.evenBounds_iff`](Trial/Rules/RoughEvenGrows.lean#L1039): The least bounds if all moves of a situation take equally long.
* [`Rough.near_lasting`](Trial/Rules/RoughFixed.lean#L201): If the robot does the same in both hierarchies, the long-term levels differ by at most `ε₀ + max(n + 1/η, 1 + n/η) ε` bits in a situation of rank `n ≥ 1`, that is, with at most `n` moves left, and by at most `ε₀` bits at the edge.
* [`Rough.fixedBounds_iff`](Trial/Rules/RoughFixedGrows.lean#L898): The least bounds if the robot does the same in both hierarchies.
* [`Rough.steps_fixed`](Trial/Rules/RoughSteps.lean#L656): Errors of single steps add up if the robot does the same.
* [`Rough.steps_rule`](Trial/Rules/RoughSteps.lean#L875): Errors of single steps if the robot follows the soft rule in each hierarchy.
* [`Rough.missingBound_iff`](Trial/Rules/RoughMissingLeast.lean#L439): The bound for missing waypoints is the least one: for all positive numbers of the metric and every share `δ < 1`, a bound that depends only on them and on the number `n` of moves left holds if and only if it is at least `n log₂ (1/(1 − δ))/ζ`.
* [`Rough.misplacedBound_iff`](Trial/Rules/RoughMissingLeast.lean#L577): The bound for misplaced chance is the least one, too: for all positive numbers of the metric and every share `δ < 1`, a bound that depends only on them and on the number `n` of moves left holds if and only if it is at least `n log₂ (1/(1 − δ))/min(ζ, 1)`.
* [`Rough.rule_tendsto`](Trial/Rules/RoughRule.lean#L481): if the models get better and better, the behaviour goes to the behaviour in the right model.
* [`Rough.steady_any`](Trial/Power/RoughShift.lean#L525): if all volumes can occur, misplaced chance has a bounded effect just if `ζ = 1`.
* [`Rough.steady_large`](Trial/Power/RoughShift.lean#L497): if every volume is at least 1, misplaced chance has a bounded effect just if `ζ ≥ 1`.
* [`Rough.steady_total`](Trial/Power/RoughShift.lean#L509): if the volumes are at most 1 in total, misplaced chance has a bounded effect just if `ζ ≤ 1`.
* [`GoalFree.errors_isLUB`](Trial/GoalFree/RoughLeast.lean#L219): the least bound for the metric of order `β ≠ 0` is `((1 + (ζ−1)β)/|β|) ε` bits, for every `ε ≥ 0`.
* [`GoalFree.roughOrder_iff`](Trial/GoalFree/RoughLeast.lean#L292): The metrics without goals that have a bound for small errors in the chances.
* [`GoalFree.lotRough_family_iff`](Trial/GoalFree/RoughLots.lean#L251): The individual power from the effect of errors in a seen lot.
* [`GoalFree.shift_not_bdd`](Trial/GoalFree/RoughMissing.lean#L164): No metric with the axioms on options and on seen lots has a bound for misplaced chance, however little of it there is.
* **Read first**: A robot that assists within limits, or several of them, in a world that the model describes only roughly: `RoughWorld` (how the errors of the steps add up), `RoughLimits` (one robot), `RoughForecast` (it is not known which world holds), `RoughLearn` (a robot that learns which world it is in), `RoughApart` (errors that have nothing to do with each other), `RoughTeam` (wrong forecasts of each other, different models), `RoughTables` (an example), `RoughAccount` (robots with accounts). The metric and its own rule: `RoughNumbers` (what right up to a factor means), `RoughHier` and `RoughRule` (the complete metric and the rule of the note), `RoughSharp` (a sharper bound), `RoughBoth` (better bounds if chances and times are wrong, too), `RoughTrees` and `RoughBothLeast` (an example, and that these bounds are the least ones), `RoughGrows`, `RoughGrowsWorld`, `RoughGrowsRule`, `RoughGrowsFactor` (an example in which the errors have to grow with every move), `RoughGrowsLevel` (one for `η ≤ 1`, in which they grow faster), `RoughGrowsLeast` (the least bounds for power and long-term level), `RoughEven` (all moves of a situation take equally long), `RoughEvenGrows` (the example and the least bounds for this case), `RoughFixed` (the same behaviour in both models: a sharper bound for the long-term level), `RoughFixedGrows` (two examples and the least bounds for this case), `RoughShift` (chance in the wrong place), `RoughSteps` (errors of single steps, whatever they come from), `RoughMissing` and `RoughMissingLeast` (wrong volumes, missing waypoints, misplaced chance over a whole play, with the least bounds). For metrics without goals: `Rough` (bounds), `RoughCases` (Klyubin's empowerment has none), `RoughLeast` (the least bounds, and which metrics have one), `RoughLots` (errors in a seen lot), `RoughMissing` (misplaced chance).
* Notes: [`weighted-metric`](notes/weighted-metric.md), [`goal-free`](notes/goal-free.md), [`error-bounds`](notes/error-bounds.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/RoughLeast`](Trial/GoalFree/RoughLeast.lean) | Which metrics have a bound for small errors in the chances, and the least bound (the least bounds, and the metrics that have one) |
| version | [`GoalFree/RoughLots`](Trial/GoalFree/RoughLots.lean) | Errors in the chances of a seen lot (errors in the chances of a seen lot, and a list for the individual power) |
| verdicts | [`GoalFree/Rough`](Trial/GoalFree/Rough.lean) | Small errors in the chances, for metrics without goals (which metrics without goals have a bound for small errors in the chances) |
| verdicts | [`GoalFree/RoughCases`](Trial/GoalFree/RoughCases.lean) | Klyubin's empowerment has no bound for small errors in the chances (the mean in bits after a seen lot has no bound for small errors) |
| verdicts | [`GoalFree/RoughMissing`](Trial/GoalFree/RoughMissing.lean) | Misplaced chance, for metrics without goals (misplaced chance: no metric without goals has a bound) |
| verdicts | [`Power/RoughShift`](Trial/Power/RoughShift.lean) | Chance that the model puts in the wrong place (for which exponents and volumes misplaced chance has a bounded effect, at the last choice of a play) |
| verdicts | [`Rules/RoughAccount`](Trial/Rules/RoughAccount.lean) | Accounts in a world that the models describe only roughly (robots with accounts in a world that their models describe only roughly: the errors add up in proportion to the number of steps) |
| verdicts | [`Rules/RoughApart`](Trial/Rules/RoughApart.lean) | Errors of the robot's model that have nothing to do with each other (errors of the model that have nothing to do with each other: right on average, and a small error in a single world) |
| verdicts | [`Rules/RoughBoth`](Trial/Rules/RoughBoth.lean) | A robot that follows the rule in a model with wrong values, chances and times (better bounds for a robot that follows the soft rule if chances and times are wrong, too) |
| verdicts | [`Rules/RoughBothLeast`](Trial/Rules/RoughBothLeast.lean) | The least bounds if chances, times and end values are wrong (the bounds of `RoughBoth` are the least ones) |
| verdicts | [`Rules/RoughEven`](Trial/Rules/RoughEven.lean) | If all moves of a situation take equally long, errors grow more slowly (slower growth of the errors if all moves of a situation take equally long) |
| verdicts | [`Rules/RoughEvenGrows`](Trial/Rules/RoughEvenGrows.lean) | With many equal actions, errors can grow fast although all moves take equally long (an example with many equal actions, and the least bounds if all moves take equally long) |
| verdicts | [`Rules/RoughFewActions`](Trial/Rules/RoughFewActions.lean) | How fast errors can grow in one step if the robot has few actions: the exact constant (the exact factor by which an error can grow in one step if the robot has at most `K` actions) |
| verdicts | [`Rules/RoughFewActionsLog`](Trial/Rules/RoughFewActionsLog.lean) | Few actions: an error grows in one step by at most about half the logarithm of their number (if the robot has at most `K` actions, an error grows in one step by at most about half the logarithm of `K`, whatever `η` is) |
| verdicts | [`Rules/RoughFixed`](Trial/Rules/RoughFixed.lean) | The same behaviour in two models that are close: a sharper bound for the long-term level (a sharper bound for the error of the long-term level if the robot does the same in both models) |
| verdicts | [`Rules/RoughFixedGrows`](Trial/Rules/RoughFixedGrows.lean) | The same behaviour in two models that are close to each other: these bounds are the least ones (two examples without a choice for the robot, and the least bounds if it does the same in both models) |
| verdicts | [`Rules/RoughForecast`](Trial/Rules/RoughForecast.lean) | If it is not known which world holds, only the forecast counts (if it is not known which world holds, only the forecast counts on average) |
| verdicts | [`Rules/RoughGrowsFactor`](Trial/Rules/RoughGrowsFactor.lean) | With the soft rule, the error has to grow by a factor with every move (with the soft rule the error has to grow by a factor with every move; the least bounds) |
| verdicts | [`Rules/RoughGrowsLeast`](Trial/Rules/RoughGrowsLeast.lean) | The least bounds for the errors of power and long-term level (the least bounds for the errors of power and long-term level, for all exponents) |
| verdicts | [`Rules/RoughGrowsLevel`](Trial/Rules/RoughGrowsLevel.lean) | For a small exponent of the long-term level, errors can grow faster (for a small exponent of the long-term level its errors can grow faster than by 1 + 2β) |
| verdicts | [`Rules/RoughLearn`](Trial/Rules/RoughLearn.lean) | A robot that learns keeps its harm limit on average, not in each world (a robot that learns: the harm limit on average and in a single world) |
| verdicts | [`Rules/RoughLimits`](Trial/Rules/RoughLimits.lean) | What a robot's limits promise in the world if its model is only roughly right (what the limits of a robot promise in the world if its model is only roughly right) |
| verdicts | [`Rules/RoughMenuFixedError`](Trial/Rules/RoughMenuFixedError.lean) | Fixed-error obstruction to self-paced least menu bounds (a fixed-small-error obstruction to self-paced pointwise least menu bounds in the opposite regime) |
| verdicts | [`Rules/RoughMenuGeneralLeast`](Trial/Rules/RoughMenuGeneralLeast.lean) | General action-budget bounds from the sharp menu constant (upper budget bounds from the sharp menu constant and exact least sequences in the dominated regime) |
| verdicts | [`Rules/RoughMenuLeastPace`](Trial/Rules/RoughMenuLeastPace.lean) | The least uniform factor per move for a bounded menu, and its realization (the exact least uniform per-move factor over all edge error sizes, and the one-step menu realization) |
| verdicts | [`Rules/RoughMissing`](Trial/Rules/RoughMissing.lean) | What wrong volumes, missing waypoints and misplaced chance cost in a single step (what wrong volumes, missing waypoints and misplaced chance cost per move and over a whole play) |
| verdicts | [`Rules/RoughMissingLeast`](Trial/Rules/RoughMissingLeast.lean) | Missing waypoints and misplaced chance: the bounds cannot be better (a corridor with two doors in every hall: the bounds for missing waypoints and misplaced chance are the least ones) |
| verdicts | [`Rules/RoughRule`](Trial/Rules/RoughRule.lean) | How far off the metric and the robot are if the model is only roughly right (how far off the metric and the robot are if the model is only roughly right) |
| verdicts | [`Rules/RoughSharp`](Trial/Rules/RoughSharp.lean) | A sharper bound for a robot that follows the soft rule (a sharper bound for the errors if the robot follows the soft rule) |
| verdicts | [`Rules/RoughSteps`](Trial/Rules/RoughSteps.lean) | Errors of single steps add up, whatever they come from (errors of single steps add up, whatever they come from; the same with the soft rule) |
| verdicts | [`Rules/RoughTeam`](Trial/Rules/RoughTeam.lean) | Several robots whose forecasts of each other, or whose models, are only roughly right (several robots with limits whose forecasts of each other, or whose models, are only roughly right) |
| example | [`Rules/RoughGrowsRule`](Trial/Rules/RoughGrowsRule.lean) | What the metric and the soft rule give in the example (the metric and the soft rule in this example) |
| example | [`Rules/RoughGrowsWorld`](Trial/Rules/RoughGrowsWorld.lean) | An example: a robot that can help or turn away (a robot that can help a person or turn away) |
| example | [`Rules/RoughTables`](Trial/Rules/RoughTables.lean) | Robots with different models need common tables of risks: an example (two robots stack crates: with their own tables of risks only, small errors of their models let the harm happen almost surely, however strong the limits are) |
| example | [`Rules/RoughTrees`](Trial/Rules/RoughTrees.lean) | A world whose situations are finite trees, for errors of the model (two hierarchies whose situations are finite trees, for the least bounds if chances and end values are wrong) |
| tools | [`Power/RoughNumbers`](Trial/Power/RoughNumbers.lean) | Numbers that are right up to a factor (numbers, laws and levels that are right up to a factor) |
| tools | [`Rules/RoughGrows`](Trial/Rules/RoughGrows.lean) | Limits for the example in which errors have to grow (limits for the example in which errors have to grow) |
| tools | [`Rules/RoughHier`](Trial/Rules/RoughHier.lean) | Two hierarchies whose chances are nearly the same (two hierarchies whose chances are nearly the same: the error of each part of the metric) |
| tools | [`Rules/RoughWorld`](Trial/Rules/RoughWorld.lean) | What happens in the world if the robot's model is only roughly right (a play in a world that the model describes only roughly: how the errors of single steps add up) |
|  | [`Rules/RoughActionBudget`](Trial/Rules/RoughActionBudget.lean) | Action budgets for equal-length rough models |
|  | [`Rules/RoughActionBudgetGap`](Trial/Rules/RoughActionBudgetGap.lean) | Structural lower and upper bounds for fixed action budgets |
|  | [`Rules/RoughAdaptiveBlocks`](Trial/Rules/RoughAdaptiveBlocks.lean) | Adaptively sized blocks of history-dependent errors |
|  | [`Rules/RoughAdditiveBlocks`](Trial/Rules/RoughAdditiveBlocks.lean) | Additive errors shared within independent blocks |
|  | [`Rules/RoughApproxMenu`](Trial/Rules/RoughApproxMenu.lean) | Approximate action correspondence with an explicit mismatch |
|  | [`Rules/RoughApproximateMenuCertificate`](Trial/Rules/RoughApproximateMenuCertificate.lean) | Executable menu certificates for approximate action correspondence |
|  | [`Rules/RoughAzuma`](Trial/Rules/RoughAzuma.lean) | Azuma--Hoeffding for history-dependent finite errors |
|  | [`Rules/RoughBernstein`](Trial/Rules/RoughBernstein.lean) | Variance-sensitive exponential concentration for independent finite draws |
|  | [`Rules/RoughBlockCombinatorics`](Trial/Rules/RoughBlockCombinatorics.lean) | Finite block partitions: cardinalities, influences, and dependency rows |
|  | [`Rules/RoughBoundaryContinuity`](Trial/Rules/RoughBoundaryContinuity.lean) | Boundary continuity of the least fixed-horizon soft bounds |
|  | [`Rules/RoughBoundaryLayer`](Trial/Rules/RoughBoundaryLayer.lean) | Boundary and piecewise lemmas for the two-action scalar value |
|  | [`Rules/RoughBoundaryProfile`](Trial/Rules/RoughBoundaryProfile.lean) | Global maximum of the one-variable boundary profile |
|  | [`Rules/RoughBoundedDifferences`](Trial/Rules/RoughBoundedDifferences.lean) | The sharp bounded-differences variance bound for independent finite draws |
|  | [`Rules/RoughCapThreeBridge`](Trial/Rules/RoughCapThreeBridge.lean) | Infinitesimal–finite bridge for the three-action tilted mean |
|  | [`Rules/RoughCapThreeExponentBounds`](Trial/Rules/RoughCapThreeExponentBounds.lean) | Exponent bounds for the three-action sharp menu constant |
|  | [`Rules/RoughCapThreeExponentLimit`](Trial/Rules/RoughCapThreeExponentLimit.lean) | Exponent dependence of the two-action sharp menu constant |
|  | [`Rules/RoughCapThreeSharpBudget`](Trial/Rules/RoughCapThreeSharpBudget.lean) | Sharp universal menu constants and their budget structure |
|  | [`Rules/RoughCapThreeSymmetry`](Trial/Rules/RoughCapThreeSymmetry.lean) | Coefficient-level symmetry and normalization for three-action menus |
|  | [`Rules/RoughCapThreeVariational`](Trial/Rules/RoughCapThreeVariational.lean) | Variational structure of finite-menu coefficient sums |
|  | [`Rules/RoughCommonShock`](Trial/Rules/RoughCommonShock.lean) | A common shock over an arbitrary finite number of steps |
|  | [`Rules/RoughContinuumTables`](Trial/Rules/RoughContinuumTables.lean) | Common tables for finitely many robots on a continuum of states |
|  | [`Rules/RoughCoordinateBridge`](Trial/Rules/RoughCoordinateBridge.lean) | Coordinate bridge for the two-action scalar quantities |
|  | [`Rules/RoughCopyingBudgetObstruction`](Trial/Rules/RoughCopyingBudgetObstruction.lean) | The copying lower bounds need unbounded action menus |
|  | [`Rules/RoughCoupledStrict`](Trial/Rules/RoughCoupledStrict.lean) | Strict coupled-recurrence gaps at every horizon from two onward |
|  | [`Rules/RoughCoupledWay`](Trial/Rules/RoughCoupledWay.lean) | The coupled recurrence gives no new missing-waypoint bound |
|  | [`Rules/RoughCubicCap`](Trial/Rules/RoughCubicCap.lean) | A cubic logarithmic-mean bound and the scalar cap `5 / 4` |
|  | [`Rules/RoughCubicCapCollapse`](Trial/Rules/RoughCubicCapCollapse.lean) | Exact two-action collapse from the cubic cap `5 / 4` |
|  | [`Rules/RoughDeltaLowerBounds`](Trial/Rules/RoughDeltaLowerBounds.lean) | Quantitative separation for a one-step mismatch |
|  | [`Rules/RoughDependency`](Trial/Rules/RoughDependency.lean) | Errors with a bounded dependency graph |
|  | [`Rules/RoughDualScalar`](Trial/Rules/RoughDualScalar.lean) | A dual-coefficient bound for two-action rough models |
|  | [`Rules/RoughEqualityCases`](Trial/Rules/RoughEqualityCases.lean) | Equality cases for the finite-law range and Efron--Stein variance bounds |
|  | [`Rules/RoughErrorCalculus`](Trial/Rules/RoughErrorCalculus.lean) | Composition and accumulation of rough-model errors |
|  | [`Rules/RoughEvenBoundary`](Trial/Rules/RoughEvenBoundary.lean) | The critical line `β = η (1 + β)` and parameter monotonicity |
|  | [`Rules/RoughExactCap`](Trial/Rules/RoughExactCap.lean) | The exact two-action scalar upper bound |
|  | [`Rules/RoughExactCollapse`](Trial/Rules/RoughExactCollapse.lean) | Transfer of the exact two-action cap through the paced iteration |
|  | [`Rules/RoughExactSupremum`](Trial/Rules/RoughExactSupremum.lean) | The exact two-action scalar supremum |
|  | [`Rules/RoughExpInterval`](Trial/Rules/RoughExpInterval.lean) | Outward Taylor intervals for the real exponential |
|  | [`Rules/RoughExplicitMenuGrowth`](Trial/Rules/RoughExplicitMenuGrowth.lean) | Copy-chain growth with an explicit exact menu budget |
|  | [`Rules/RoughExponentialLib`](Trial/Rules/RoughExponentialLib.lean) | Equality-aware exponential and rational inequalities |
|  | [`Rules/RoughFiniteBudgetHorizon`](Trial/Rules/RoughFiniteBudgetHorizon.lean) | Finite-budget horizon bounds approach the unrestricted equal-length bounds |
|  | [`Rules/RoughFiniteMenu`](Trial/Rules/RoughFiniteMenu.lean) | Exact computations for the finite menu-mismatch hierarchy |
|  | [`Rules/RoughFiniteMenuCap`](Trial/Rules/RoughFiniteMenuCap.lean) | Finite-menu coefficient caps and their paced consequences |
|  | [`Rules/RoughGenericCapTransfer`](Trial/Rules/RoughGenericCapTransfer.lean) | Generic scalar-cap transfer to two-action collapse |
|  | [`Rules/RoughGenericCollapse`](Trial/Rules/RoughGenericCollapse.lean) | Transfer of an arbitrary two-action scalar cap through the paced iteration |
|  | [`Rules/RoughHigherMoments`](Trial/Rules/RoughHigherMoments.lean) | Higher moments of independent finite sums |
|  | [`Rules/RoughHigherMomentsRefined`](Trial/Rules/RoughHigherMomentsRefined.lean) | Refined fourth moments of independent finite sums |
|  | [`Rules/RoughHistoryErrors`](Trial/Rules/RoughHistoryErrors.lean) | History-dependent errors with conditional mean zero |
|  | [`Rules/RoughHorizonGrowth`](Trial/Rules/RoughHorizonGrowth.lean) | Horizon asymptotics for fixed action budgets |
|  | [`Rules/RoughHorizonOne`](Trial/Rules/RoughHorizonOne.lean) | The exact first-step two-action baseline |
|  | [`Rules/RoughLatentApart`](Trial/Rules/RoughLatentApart.lean) | Independent errors conditional on a finite latent shock |
|  | [`Rules/RoughLeastInfimum`](Trial/Rules/RoughLeastInfimum.lean) | Least equal-length error bounds as pointwise infima |
|  | [`Rules/RoughLogMeanBound`](Trial/Rules/RoughLogMeanBound.lean) | A sharp elementary upper bound for the logarithmic mean |
|  | [`Rules/RoughMatchedMenus`](Trial/Rules/RoughMatchedMenus.lean) | Approximate menu correspondence |
|  | [`Rules/RoughMcDiarmid`](Trial/Rules/RoughMcDiarmid.lean) | The direct McDiarmid exponential-moment bound |
|  | [`Rules/RoughMcDiarmidDirect`](Trial/Rules/RoughMcDiarmidDirect.lean) |  |
|  | [`Rules/RoughMcDiarmidSharpness`](Trial/Rules/RoughMcDiarmidSharpness.lean) | Sharpness of the one-coordinate McDiarmid constant `1 / 8` |
|  | [`Rules/RoughMenuCoeff`](Trial/Rules/RoughMenuCoeff.lean) |  |
|  | [`Rules/RoughMenuConditions`](Trial/Rules/RoughMenuConditions.lean) | One-sided menu inclusion is not menu matching |
|  | [`Rules/RoughMenuDerivative`](Trial/Rules/RoughMenuDerivative.lean) |  |
|  | [`Rules/RoughMenuLeastBounds`](Trial/Rules/RoughMenuLeastBounds.lean) | Least rough bounds under menu mismatch |
|  | [`Rules/RoughMenuMismatch`](Trial/Rules/RoughMenuMismatch.lean) | Rough hierarchies with different robot menus |
|  | [`Rules/RoughMenuMismatchQuantitative`](Trial/Rules/RoughMenuMismatchQuantitative.lean) | Quantitative consequences of different robot menus |
|  | [`Rules/RoughMenuNormalize`](Trial/Rules/RoughMenuNormalize.lean) | Reindexing and canonical finite menus |
|  | [`Rules/RoughMenuReachable`](Trial/Rules/RoughMenuReachable.lean) | Robot menus that differ only above a rank horizon |
|  | [`Rules/RoughMenuScaleSeparation`](Trial/Rules/RoughMenuScaleSeparation.lean) | Scaling edge values when the robot menus differ |
|  | [`Rules/RoughMisplacedCoupled`](Trial/Rules/RoughMisplacedCoupled.lean) | A coupled recurrence for one-step power and long-term errors |
|  | [`Rules/RoughMisplacedFixedHorizon`](Trial/Rules/RoughMisplacedFixedHorizon.lean) | Fixed-horizon soft bounds for misplaced chance |
|  | [`Rules/RoughMisplacedGrove`](Trial/Rules/RoughMisplacedGrove.lean) | Grove witnesses for fixed-horizon misplaced-chance bounds |
|  | [`Rules/RoughMisplacedInfimum`](Trial/Rules/RoughMisplacedInfimum.lean) | The least fixed-horizon soft misplaced-chance bound as an infimum |
|  | [`Rules/RoughMissingSoft`](Trial/Rules/RoughMissingSoft.lean) | Missing waypoints and wrong volumes under the soft rule |
|  | [`Rules/RoughNearPowerSharpness`](Trial/Rules/RoughNearPowerSharpness.lean) | `near_power` is not the least bound when chances and times can be wrong |
|  | [`Rules/RoughNormalization`](Trial/Rules/RoughNormalization.lean) | Parameter normalizations for the fixed-horizon soft missing-waypoint problem |
|  | [`Rules/RoughOneActionBounds`](Trial/Rules/RoughOneActionBounds.lean) | Exact error bounds for a one-action menu budget |
|  | [`Rules/RoughOverlappingShocks`](Trial/Rules/RoughOverlappingShocks.lean) | Independent shocks on overlapping finite sets of parts |
|  | [`Rules/RoughOverseerCounterexample`](Trial/Rules/RoughOverseerCounterexample.lean) | A small counterexample to the reverse overseer-table inequality |
|  | [`Rules/RoughOverseerDeficit`](Trial/Rules/RoughOverseerDeficit.lean) | The overseer deficit under one plan, and cell by cell |
|  | [`Rules/RoughOverseerSteering`](Trial/Rules/RoughOverseerSteering.lean) | One-step common-table bounds for the overseer |
|  | [`Rules/RoughOverseerTables`](Trial/Rules/RoughOverseerTables.lean) | Common tables for the overseer's unprevented deficit |
|  | [`Rules/RoughOwnTablesLinear`](Trial/Rules/RoughOwnTablesLinear.lean) | Own tables can defeat the linear common-table error bound |
|  | [`Rules/RoughPaceCollapse`](Trial/Rules/RoughPaceCollapse.lean) | Exact two-action bounds when power feedback dominates the scalar factor |
|  | [`Rules/RoughPacedEven`](Trial/Rules/RoughPacedEven.lean) | Equal-length error iteration with an explicit menu-wise mean bound |
|  | [`Rules/RoughPacedTwoAction`](Trial/Rules/RoughPacedTwoAction.lean) |  |
|  | [`Rules/RoughPairTilted`](Trial/Rules/RoughPairTilted.lean) | A uniform two-action estimate for the tilted mean |
|  | [`Rules/RoughPathDerivativeReduction`](Trial/Rules/RoughPathDerivativeReduction.lean) | A uniform path-derivative cap reduces to the scalar cap |
|  | [`Rules/RoughPersonLevelJensen`](Trial/Rules/RoughPersonLevelJensen.lean) | Strict Jensen gaps for the additive level |
|  | [`Rules/RoughPersonLevelJensenTables`](Trial/Rules/RoughPersonLevelJensenTables.lean) | Jensen drift interfaces for person-level tables |
|  | [`Rules/RoughPersonLevelRange`](Trial/Rules/RoughPersonLevelRange.lean) | Common level tables from a uniform range |
|  | [`Rules/RoughPersonLevelSharp`](Trial/Rules/RoughPersonLevelSharp.lean) | The sharp Jensen gap for a two-point count law |
|  | [`Rules/RoughPersonLevelTables`](Trial/Rules/RoughPersonLevelTables.lean) | Common tables for a person's level and convex power transforms |
|  | [`Rules/RoughPersonPowerAdapter`](Trial/Rules/RoughPersonPowerAdapter.lean) | Person-power tables through the bounded-terminal-value adapter |
|  | [`Rules/RoughPersonPowerTables`](Trial/Rules/RoughPersonPowerTables.lean) | Common tables for a person's count and level |
|  | [`Rules/RoughPowerLeast`](Trial/Rules/RoughPowerLeast.lean) | The least power bound when chances and times are wrong |
|  | [`Rules/RoughPowerLeastStrict`](Trial/Rules/RoughPowerLeastStrict.lean) | `powerSharp` is not the least bound for the power when chances and times are wrong |
|  | [`Rules/RoughPowerSharpAudit`](Trial/Rules/RoughPowerSharpAudit.lean) | The algebraic gap between `powerSharp` and the least bound `ruleP` |
|  | [`Rules/RoughPowerSharpCompare`](Trial/Rules/RoughPowerSharpCompare.lean) | Comparing `powerSharp` with the coupled `ruleP` bound |
|  | [`Rules/RoughPowerTables`](Trial/Rules/RoughPowerTables.lean) | Common tables for long-term power |
|  | [`Rules/RoughPowerZeroBeta`](Trial/Rules/RoughPowerZeroBeta.lean) | Sharpness of `near_power` for the uniform rule |
|  | [`Rules/RoughRandomBlocks`](Trial/Rules/RoughRandomBlocks.lean) | Random finite block partitions |
|  | [`Rules/RoughRangeVariance`](Trial/Rules/RoughRangeVariance.lean) | A dependence-robust bounded-differences range bound |
|  | [`Rules/RoughRationalTwoAction`](Trial/Rules/RoughRationalTwoAction.lean) | A rational cap for the two-action scalar coefficients |
|  | [`Rules/RoughRecurrenceCompare`](Trial/Rules/RoughRecurrenceCompare.lean) | Ordering the refined and one-sided soft-rule recurrences |
|  | [`Rules/RoughRecurrenceGap`](Trial/Rules/RoughRecurrenceGap.lean) | A strict two-move gap between the refined recurrences for missing waypoints |
|  | [`Rules/RoughRecurrenceStrict`](Trial/Rules/RoughRecurrenceStrict.lean) | Strict improvement of the refined recurrences at every positive horizon |
|  | [`Rules/RoughReductionCounterexamples`](Trial/Rules/RoughReductionCounterexamples.lean) | Certified obstructions to simple boundary reductions |
|  | [`Rules/RoughRelabel`](Trial/Rules/RoughRelabel.lean) | Relabelling the robot's action type |
|  | [`Rules/RoughRelaxationCounterexample`](Trial/Rules/RoughRelaxationCounterexample.lean) | The exponential relaxation alone is too weak for the exact cap |
|  | [`Rules/RoughRootArithmetic`](Trial/Rules/RoughRootArithmetic.lean) | Certified rational arithmetic around the exact scalar root |
|  | [`Rules/RoughRootCertificates`](Trial/Rules/RoughRootCertificates.lean) | Numerical certificates for the exact boundary maximum |
|  | [`Rules/RoughScaling`](Trial/Rules/RoughScaling.lean) | Scaling laws for the one-sided recurrence and the soft-rule scores |
|  | [`Rules/RoughSharpCap`](Trial/Rules/RoughSharpCap.lean) | A sharp rational cap for the two-action scalar coefficients |
|  | [`Rules/RoughSharpCollapse`](Trial/Rules/RoughSharpCollapse.lean) | The `9 / 7` two-action cap propagated through the paced iteration |
|  | [`Rules/RoughSharpCurvatureConverse`](Trial/Rules/RoughSharpCurvatureConverse.lean) | Converse bounds for the curvature Jensen--variance inequalities |
|  | [`Rules/RoughSharpCurvatureConvex`](Trial/Rules/RoughSharpCurvatureConvex.lean) | Quadratic perturbations with nonnegative second derivative |
|  | [`Rules/RoughSharpCurvatureGeneral`](Trial/Rules/RoughSharpCurvatureGeneral.lean) | Second-order Jensen gaps for arbitrary probability measures |
|  | [`Rules/RoughSharpCurvatureHypotheses`](Trial/Rules/RoughSharpCurvatureHypotheses.lean) | Hypothesis closure for second-order Jensen gaps |
|  | [`Rules/RoughSharpCurvatureIntegrability`](Trial/Rules/RoughSharpCurvatureIntegrability.lean) | Integrability infrastructure for the second-order Taylor remainder |
|  | [`Rules/RoughSharpCurvatureLogConverse`](Trial/Rules/RoughSharpCurvatureLogConverse.lean) | Necessity of the sharp logarithmic variance constants |
|  | [`Rules/RoughSharpCurvaturePeano`](Trial/Rules/RoughSharpCurvaturePeano.lean) | Integral Taylor remainders for Jensen gaps |
|  | [`Rules/RoughSharpCurvaturePeanoConverse`](Trial/Rules/RoughSharpCurvaturePeanoConverse.lean) | Recovery and quadratic rigidity for curvature Jensen gaps |
|  | [`Rules/RoughSharpCurvaturePeanoKernel`](Trial/Rules/RoughSharpCurvaturePeanoKernel.lean) | Standalone Peano-kernel calculus |
|  | [`Rules/RoughSharpCurvatureSharpness`](Trial/Rules/RoughSharpCurvatureSharpness.lean) | Sharpness of the logarithmic variance constants on two-point laws |
|  | [`Rules/RoughSharpCurvatureTwoPoint`](Trial/Rules/RoughSharpCurvatureTwoPoint.lean) | Converse curvature bounds from Jensen--variance inequalities |
|  | [`Rules/RoughSharpCurvatureVariance`](Trial/Rules/RoughSharpCurvatureVariance.lean) | Centered variance as a raw second moment |
|  | [`Rules/RoughSharpJensenAdapter`](Trial/Rules/RoughSharpJensenAdapter.lean) | Finite-law adapters for arbitrary-measure Jensen theorems |
|  | [`Rules/RoughSharpJensenApproximation`](Trial/Rules/RoughSharpJensenApproximation.lean) | Sharp logarithmic Jensen bounds by simple-function approximation |
|  | [`Rules/RoughSharpJensenArbitraryMeasure`](Trial/Rules/RoughSharpJensenArbitraryMeasure.lean) | Sharp logarithmic Jensen bounds for arbitrary probability measures on `ℝ` |
|  | [`Rules/RoughSharpJensenEndpointRatio`](Trial/Rules/RoughSharpJensenEndpointRatio.lean) | Exact ratio and small-spread asymptotics for endpoint laws |
|  | [`Rules/RoughSharpJensenEquality`](Trial/Rules/RoughSharpJensenEquality.lean) | Equality and endpoint cases for the sharp logarithmic Jensen gap |
|  | [`Rules/RoughSharpJensenFixedMean`](Trial/Rules/RoughSharpJensenFixedMean.lean) | The fixed-mean sharp logarithmic chord bound |
|  | [`Rules/RoughSharpJensenFunctional`](Trial/Rules/RoughSharpJensenFunctional.lean) | Scaling, secant monotonicity, and the removable ratio singularity |
|  | [`Rules/RoughSharpJensenLevelITransfer`](Trial/Rules/RoughSharpJensenLevelITransfer.lean) | Level-I transfer for every real scaling parameter |
|  | [`Rules/RoughSharpJensenMeasure`](Trial/Rules/RoughSharpJensenMeasure.lean) | Finite-support laws as Mathlib probability measures |
|  | [`Rules/RoughSharpJensenMeasureEquality`](Trial/Rules/RoughSharpJensenMeasureEquality.lean) | Equality and strictness in logarithmic Jensen's inequality |
|  | [`Rules/RoughSharpJensenMeasureVariance`](Trial/Rules/RoughSharpJensenMeasureVariance.lean) | Variance bounds for the logarithmic Jensen gap of an arbitrary measure |
|  | [`Rules/RoughSharpJensenMinimality`](Trial/Rules/RoughSharpJensenMinimality.lean) | Minimality of the sharp uniform drift constants |
|  | [`Rules/RoughSharpJensenMixtureStability`](Trial/Rules/RoughSharpJensenMixtureStability.lean) | Mixture decomposition and a counterexample to interior-mass lower bounds |
|  | [`Rules/RoughSharpJensenOneSided`](Trial/Rules/RoughSharpJensenOneSided.lean) | One-sided quantitative variance bounds for the logarithmic Jensen gap |
|  | [`Rules/RoughSharpJensenOneSidedEquality`](Trial/Rules/RoughSharpJensenOneSidedEquality.lean) | One-sided equality and strictness for the logarithmic Jensen gap |
|  | [`Rules/RoughSharpJensenRatio`](Trial/Rules/RoughSharpJensenRatio.lean) | Ratio normalization and signs for the sharp logarithmic Jensen gap |
|  | [`Rules/RoughSharpJensenRemainder`](Trial/Rules/RoughSharpJensenRemainder.lean) |  |
|  | [`Rules/RoughSharpJensenScalar`](Trial/Rules/RoughSharpJensenScalar.lean) | Scalar lemmas for the sharp logarithmic chord bound |
|  | [`Rules/RoughSharpJensenStability`](Trial/Rules/RoughSharpJensenStability.lean) | Quantitative stability for arbitrary probability measures |
|  | [`Rules/RoughSharpJensenTwoPointStability`](Trial/Rules/RoughSharpJensenTwoPointStability.lean) | Exact two-point stability for the logarithmic Jensen gap |
|  | [`Rules/RoughSharpJensenUniformSharpness`](Trial/Rules/RoughSharpJensenUniformSharpness.lean) | Small-spread sharpness for non-atomic uniform laws |
|  | [`Rules/RoughSharpJensenUniversal`](Trial/Rules/RoughSharpJensenUniversal.lean) | The sharp Jensen gap for an arbitrary finite-support law |
|  | [`Rules/RoughSharpJensenVariance`](Trial/Rules/RoughSharpJensenVariance.lean) | Quantitative variance bounds for the logarithmic Jensen gap |
|  | [`Rules/RoughSharpJensenVarianceApprox`](Trial/Rules/RoughSharpJensenVarianceApprox.lean) | Variance bounds by finite simple-function approximation |
|  | [`Rules/RoughSharpJensenVarianceAudit`](Trial/Rules/RoughSharpJensenVarianceAudit.lean) | Audit helpers for variance bounds over arbitrary probability measures |
|  | [`Rules/RoughSharpJensenVarianceBridge`](Trial/Rules/RoughSharpJensenVarianceBridge.lean) | Variance bounds through the finite-law measure bridge |
|  | [`Rules/RoughSharpJensenZeroEndpoint`](Trial/Rules/RoughSharpJensenZeroEndpoint.lean) | Zero-endpoint counterexamples for one-sided logarithmic variance bounds |
|  | [`Rules/RoughSharpVariance`](Trial/Rules/RoughSharpVariance.lean) | Sharpness and scope of bounded-differences variance bounds |
|  | [`Rules/RoughSharpnessLowerBound`](Trial/Rules/RoughSharpnessLowerBound.lean) | Certified lower bounds for the two-action scalar supremum |
|  | [`Rules/RoughSoftMissingInfimum`](Trial/Rules/RoughSoftMissingInfimum.lean) | The least fixed-horizon soft missing-waypoint bound as an infimum |
|  | [`Rules/RoughSoftMissingZeroBeta`](Trial/Rules/RoughSoftMissingZeroBeta.lean) | Missing waypoints and misplaced chance under the uniform soft rule |
|  | [`Rules/RoughSoftPolicyBounds`](Trial/Rules/RoughSoftPolicyBounds.lean) | Additive policy-error bounds from the refined soft-rule recurrences |
|  | [`Rules/RoughSoftRuleSharp`](Trial/Rules/RoughSoftRuleSharp.lean) | The exact uniform soft-rule probability bound |
|  | [`Rules/RoughSoftStructural`](Trial/Rules/RoughSoftStructural.lean) | Fixed-horizon soft missing-waypoint bounds: degenerate cases and comparative statics |
|  | [`Rules/RoughStrictCap`](Trial/Rules/RoughStrictCap.lean) | Strictness of the `6/5` scalar cap |
|  | [`Rules/RoughStripCertificate`](Trial/Rules/RoughStripCertificate.lean) | A rational tangent/Bernstein certificate for the bounded strip |
|  | [`Rules/RoughStructuralMenus`](Trial/Rules/RoughStructuralMenus.lean) | Structural reductions and obstructions for finite rough menus |
|  | [`Rules/RoughSupremumAssembly`](Trial/Rules/RoughSupremumAssembly.lean) | Set-level assembly of the exact two-action supremum |
|  | [`Rules/RoughSymmetrisation`](Trial/Rules/RoughSymmetrisation.lean) | Symmetrisation by two independent finite draws |
|  | [`Rules/RoughTightRecurrence`](Trial/Rules/RoughTightRecurrence.lean) | A tighter growth recurrence for the soft rule |
|  | [`Rules/RoughTiltOnlyHigh`](Trial/Rules/RoughTiltOnlyHigh.lean) | The exact least high-regime pace depending only on the tilt |
|  | [`Rules/RoughTripleBounds`](Trial/Rules/RoughTripleBounds.lean) | Three-action coefficient bounds |
|  | [`Rules/RoughTripleMenu`](Trial/Rules/RoughTripleMenu.lean) | A three-action menu beyond the exact two-action cap |
|  | [`Rules/RoughTwoActionScalar`](Trial/Rules/RoughTwoActionScalar.lean) | Two-action tilted means: a finite perturbation estimate |
|  | [`Rules/RoughTwoActionTilted`](Trial/Rules/RoughTwoActionTilted.lean) |  |
|  | [`Rules/RoughUniformTwoAction`](Trial/Rules/RoughUniformTwoAction.lean) | A uniform two-action bound from the paced iteration layer |
|  | [`Rules/RoughUnitSoftBounds`](Trial/Rules/RoughUnitSoftBounds.lean) | Soft-rule bounds on one-action hierarchies, for arbitrary softness |
|  | [`Rules/RoughZeroBetaMissing`](Trial/Rules/RoughZeroBetaMissing.lean) | Missing waypoints and misplaced chance under the uniform soft rule |

### Births, deaths, and which human lives which life

Who is counted if people are born or die, and does it matter which human lives which life?

* [`Births.numbers_iff`](Trial/Power/BirthsNumbers.lean#L319): Births and deaths decide only by which number the sum is divided.
* [`Births.mean_iff`](Trial/Power/BirthsNumbersLists.lean#L250): The list for the mean: the common axioms (P1), (P3), (P4), (P2) for equal numbers; and, on groups of different sizes, that equals have their power as the value.
* [`Births.critical_iff`](Trial/Power/BirthsCritical.lean#L359): The versions with a critical level, by axioms.
* [`Births.any_all_iff`](Trial/Power/BirthsAnyLists.lean#L38): An earlier death changes nothing, and own values suffice: everybody counts, at every place and seen from every evaluation, in the way of the metric of one moment.
* [`Births.any_there_iff`](Trial/Power/BirthsAnyLists.lean#L61): Who never lives again changes nothing, and own values suffice: who lives there counts, in the way of the metric of one moment.
* [`Births.any_now_iff`](Trial/Power/BirthsAnyLists.lean#L87): Who never lives again changes nothing, and neither does an earlier death: who lives now counts, at all later places, in the way of the metric of one moment.
* [`Births.any_not_order`](Trial/Power/BirthsAnyOrder.lean#L262): Absent, death and the order contradict each other, for every metric of one moment in which a common gain counts in full: who lives in no situation from now on changes nothing, an earlier death changes nothing before it, and the earlier and the later robot rank alike.
* [`Births.mean_over_time`](Trial/Power/BirthsAnyLists.lean#L253): The mean over time: with the list for the mean at one moment, each two of the three demands leave exactly the mean over everybody, over who lives there, or over who lives now; and all three contradict each other.
* [`Births.any_whole_all_iff`](Trial/Power/BirthsAnyWhole.lean#L494): Reach, death and own values leave: everybody counts.
* [`Births.any_whole_there_iff`](Trial/Power/BirthsAnyWhole.lean#L533): Reach, absent and own values leave: who lives there counts.
* [`Births.any_whole_now_iff`](Trial/Power/BirthsAnyWhole.lean#L563): Absent, unborn and death leave: who lives now counts, at all later places.
* [`Births.any_not_whole`](Trial/Power/BirthsAnyWhole.lean#L578): Absent, death and own values contradict each other, for every metric that is a given one where everybody always lives and in which a common gain counts in full.
* [`Births.whole_all_iff`](Trial/Power/BirthsWholeLists.lean#L132): Only what can still come about matters, an earlier death of somebody who lives now changes nothing now, and the metric's own values suffice: exactly the metric that counts everybody at all times.
* [`Births.whole_there_iff`](Trial/Power/BirthsWholeLists.lean#L167): Only what can still come about matters, who lives in no situation from now on does not count, and the metric's own values suffice: exactly the metric that counts those who live where the powers are added up.
* [`Births.whole_now_iff`](Trial/Power/BirthsWholeLists.lean#L199): Who lives in no situation from now on does not count, nor does who is still to be born, and an earlier death of somebody who lives now changes nothing now: exactly the metric that counts those who live at the evaluation, at all later places.
* [`Births.not_whole`](Trial/Power/BirthsWholeLists.lean#L231): The contradiction, for every metric that may look at whole lives: no such metric meets the axioms at one moment together with these three, that who lives in no situation from now on does not count, that an earlier death of somebody who lives now changes nothing now, and that the metric's own later ….
* [`Births.RanksBy.noSadistic_iff`](Trial/Power/BirthsMomentTable.lean#L331): No sadistic conclusion for `b > 0`: exactly for `k = 2^(−ξ b)`.
* [`Lives.aggOf_swap_iff`](Trial/Power/WeightedLives.lean#L390): When two players may exchange their powers in the weighted metric: if the powers differ, exactly when the players stand for the same number of humans.
* [`Births.kindsNumbers_iff`](Trial/Power/BirthsKindsNumbersForm.lean#L251): Kinds of players and groups of the same numbers: weights and one divisor are all that is left open.
* [`Births.HasKindDivisor.separable_iff`](Trial/Power/BirthsKindsNumbersLists.lean#L32): A further player changes no comparison of any two groups exactly if the divisor is constant.
* [`Births.term_not_three`](Trial/Power/BirthsCriticalTimeLists.lean#L237): All three demands contradict each other, as they do for powers.
* [`Births.value_lists`](Trial/Power/BirthsCriticalTimeValues.lean#L178): Which rules the demands on the values leave: each two leave exactly one, with the amount `k` of those who live at both moments, and all three contradict each other.
* [`Births.level_there_iff`](Trial/Power/BirthsLevelLists.lean#L197): Who never lives again changes nothing, and own values suffice: who lives there counts.
* [`Births.level_small_iff`](Trial/Power/BirthsLevelLists.lean#L413): Small changes near the level count in proportion exactly if the losses are added up: the exponent over time is the one across humans, and a surplus counts as much as a shortfall.
* [`Births.weigh_copies`](Trial/Power/BirthsLevelLists.lean#L488): A soft rule that reads only the losses sees only their signs, if copies change nothing.
* [`Births.RankEqual.repugnant_of_addition`](Trial/Power/BirthsConflicts.lean#L245): First conflict.
* [`Births.RankEqual.repugnant_of_noSadistic`](Trial/Power/BirthsConflicts.lean#L262): Second conflict.
* [`Births.RankEqual.arrhenius`](Trial/Power/BirthsConflicts.lean#L515): Arrhenius's theorem for these rankings.
* [`Births.RanksBy.demands`](Trial/Power/BirthsDemands.lean#L220): The verdicts for a level, first part.
* [`Births.RanksPower.demands`](Trial/Power/BirthsDemandsPower.lean#L291): The verdicts for a power of the number, first part.
* [`Births.level_family`](Trial/Power/BirthsFamilies.lean#L322): The family with a level.
* [`Births.power_family`](Trial/Power/BirthsFamilies.lean#L591): The family with a power of the number.
* [`Births.both_families`](Trial/Power/BirthsFamilies.lean#L727): Only the total meets both demands.
* [`Births.range_repugnant`](Trial/Power/BirthsRange.lean#L164): The repugnant conclusion above `b` is avoided exactly if `b` is below the upper end.
* [`Births.range_sadistic`](Trial/Power/BirthsRange.lean#L190): The sadistic conclusion at `b > 0` is avoided exactly if `b` is in the range.
* [`Births.asym_verdicts`](Trial/Power/BirthsTimeViews.lean#L85): The axioms over time for the asymmetry.
* [`Births.asym_births`](Trial/Power/BirthsTimeViews.lean#L127): Births to come under the asymmetry: they are never a gain, and they change nothing if all who are born have at least `b` wherever they live.
* [`Births.must_iff`](Trial/Power/BirthsTimeViews.lean#L281): The recursion says what it should: the human is sure to live under every policy of the robot.
* [`Births.arrhenius_every`](Trial/Power/BirthsEvery.lean#L337): Arrhenius's impossibility theorem for every way to compare groups, person by person: no reflexive and transitive relation meets dominance of equality, no elitism, no extreme priority, weak non-sadism and weak quality addition.
* [`Births.PersonNoRepugnant.neighbours_outrank`](Trial/Power/BirthsEvery.lean#L481): Without the repugnant conclusion numbers do not make up for a small difference of power: if the comparison is complete, meets dominance of equality and avoids the repugnant conclusion above `b`, then there are two powers above `b` that differ by at most `ε`, however small it is, of which the higher ….
* [`Births.threshold_price`](Trial/Power/BirthsThreshold.lean#L396): Every view with a threshold pays: if a reflexive and transitive comparison says that beside every group some number of equals is at least as good as any number of persons who have less than `T > b`, then it fails dominance of equality, no elitism, no extreme priority or weak non-sadism.
* [`Births.asymAxioms_iff`](Trial/Power/BirthsViewLists.lean#L463): The list for the asymmetry leaves exactly the asymmetry: the terms `ω · asymTerm ξ b`.
* [`Births.chanceAxioms_iff`](Trial/Power/BirthsViewLists.lean#L340): The list with weights leaves exactly one value: every player adds the weight times what a player of the reference kind adds.
* [`Births.ahead_conflict`](Trial/Power/BirthsAhead.lean#L182): The conflicts for one moment reach the births to come: a metric that ranks groups alike before and after they are born has the repugnant or the sadistic conclusion for births to come, and it fails weak non-sadism or weak quality addition for them.
* [`Births.ahead_price`](Trial/Power/BirthsAhead.lean#L205): The price of avoiding both conclusions for births to come: the metric ranks some groups in another way before than after they are born.
* [`Births.range_anywhere`](Trial/Power/BirthsRangeRule.lean#L44): Two such steps lead anywhere: first enough persons are born with a power inside the range, and from there every group is allowed.
* [`Births.rangeOdds_level`](Trial/Power/BirthsRangeRule.lean#L158): Such a robot follows the soft rule for one level of the range, so nothing is left of the range.
* **Read first**: `BirthsMoment` (one moment), `BirthsNumbers` (what the axioms without births leave open), `BirthsNumbersTable`, `BirthsCritical`, `BirthsConflicts` (what holds for every ranking), `BirthsDemands…`, `BirthsFamilies…`, `BirthsEvery` and `BirthsSlight` and `BirthsThreshold` (any way to compare groups, numbers or not), `BirthsRange` and `BirthsRangeRule` (a range of levels, and what a robot can do with it); `BirthsTime` (over time), `BirthsTimeViews` (two more views), `BirthsViewLists` (lists of axioms for these views), `BirthsAhead` (what the conditions for one moment ask for births to come), `BirthsTimeHier` (on hierarchies); `BirthsKinds` (players of several kinds), `BirthsSeen…` (which rules over time the axioms leave, if a metric sees who lives now and there), `BirthsAny…` (the same for any metric of one moment, for example the mean), `BirthsWhole…` (for sums, if the metric may look at whole lives; `BirthsWholeTable` has the verdicts on eight rules); `Newborn` and `GeneralBirths` state further axioms on who is counted; `WeightedLives` for players that stand for several humans. `BirthsKindsNumbers…`: several kinds of players with a divisor; `BirthsCriticalTime…`: a critical level over time, as rankings, for `η = ξ`; `BirthsSigned`, `BirthsLevelForm`, `BirthsLevelLists`: for all exponents.
* Notes: [`entities`](notes/entities.md), [`axiom-pool`](notes/axiom-pool.md), [`population-axioms`](notes/population-axioms.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/BirthsAnyLists`](Trial/Power/BirthsAnyLists.lean) | Births and deaths over time: the lists, for any metric of one moment (the lists for the three rules over time, for any metric of one moment; the mean) |
| version | [`Power/BirthsAnyOrder`](Trial/Power/BirthsAnyOrder.lean) | Births and deaths over time: the order of later situations, for any metric of one moment (the axiom on the order of later situations; a contradiction with fewer demands) |
| version | [`Power/BirthsAnyWhole`](Trial/Power/BirthsAnyWhole.lean) | Births and deaths over time: metrics that look at whole lives, whatever one does at one moment (the lists for the three rules, for metrics that look at whole lives, for any metric of one moment) |
| version | [`Power/BirthsCritical`](Trial/Power/BirthsCritical.lean) | The versions with a critical level, by axioms on a ranking (the versions with a critical level, by axioms on a ranking) |
| version | [`Power/BirthsCriticalTime`](Trial/Power/BirthsCriticalTime.lean) | Births and deaths over time with a critical level: rankings of courses of events (definitions: rankings over time with a critical level; first facts and the example) |
| version | [`Power/BirthsCriticalTimeLists`](Trial/Power/BirthsCriticalTimeLists.lean) | Births and deaths over time with a critical level: which rules the demands leave (the lists for the three rules, as rankings with a critical level; verdicts on births and deaths) |
| version | [`Power/BirthsCriticalTimeValues`](Trial/Power/BirthsCriticalTimeValues.lean) | Births and deaths over time with a critical level: demands on the values (the same lists for demands on the values) |
| version | [`Power/BirthsFamilies`](Trial/Power/BirthsFamilies.lean) | Two families of rankings, each with one number (two families of rankings, each with one number, by axioms; only the total is in both) |
| version | [`Power/BirthsKinds`](Trial/Power/BirthsKinds.lean) | Groups with players of several kinds (groups with players of several kinds: exactly one weight for each kind) |
| version | [`Power/BirthsKindsNumbers`](Trial/Power/BirthsKindsNumbers.lean) | Groups with players of several kinds, and a divisor: the axioms (definitions: groups with players of several kinds, and a divisor; the formula meets the axioms) |
| version | [`Power/BirthsKindsNumbersForm`](Trial/Power/BirthsKindsNumbersForm.lean) | Groups with players of several kinds, and a divisor: what the axioms leave (weights for the kinds and one divisor that reads the numbers of all kinds, by axioms) |
| version | [`Power/BirthsKindsNumbersLists`](Trial/Power/BirthsKindsNumbersLists.lean) | Groups with players of several kinds, and a divisor: who counts, and when the divisor is constant (the lists for the three rules over time, with a divisor; when the divisor is constant) |
| version | [`Power/BirthsLevelForm`](Trial/Power/BirthsLevelForm.lean) | A critical level and how losses count over time (a critical level over time: copies of all humans leave a power on each side of the level) |
| version | [`Power/BirthsLevelLists`](Trial/Power/BirthsLevelLists.lean) | Births and deaths over time with a critical level, for all exponents (the lists for the three rules with a critical level, for all exponents; what happens near the level) |
| version | [`Power/BirthsMeansForm`](Trial/Power/BirthsMeansForm.lean) | The form of all means over groups of people (all means over groups of people, by axioms) |
| version | [`Power/BirthsMoment`](Trial/Power/BirthsMoment.lean) | Births and deaths at one moment, who is counted (definitions of the versions and axioms; one impossibility theorem on the critical level) |
| version | [`Power/BirthsNumbers`](Trial/Power/BirthsNumbers.lean) | What births and deaths leave open: one function of the number of humans (the axioms without a comparison of different numbers leave one function of the number of humans) |
| version | [`Power/BirthsNumbersLists`](Trial/Power/BirthsNumbersLists.lean) | The lists for the total and for the mean, and what no divisor can do (the lists for the total and for the mean) |
| version | [`Power/BirthsRange`](Trial/Power/BirthsRange.lean) | A range of levels: groups that cannot be compared (a range of critical levels as a relation: groups that cannot be compared; the demands as conditions on the two ends) |
| version | [`Power/BirthsRangeRule`](Trial/Power/BirthsRangeRule.lean) | What a robot can do with a range of levels (what a robot can do with a range of critical levels: only avoid what is worse for all, choose by odds, or have a limit for each end) |
| version | [`Power/BirthsSeen`](Trial/Power/BirthsSeen.lean) | Births and deaths over time: how much who counts, by what is seen of a life (metrics that see whether a human lives now and there; the axioms over time) |
| version | [`Power/BirthsSeenLists`](Trial/Power/BirthsSeenLists.lean) | Births and deaths over time: three axioms, each two of which single out one rule (the lists for the rules (A), (B) and (C) over time) |
| version | [`Power/BirthsSigned`](Trial/Power/BirthsSigned.lean) | Births and deaths over time, when the loss of a group can have any sign (the lists for the three rules, for losses of any sign) |
| version | [`Power/BirthsTime`](Trial/Power/BirthsTime.lean) | Births and deaths over time, who is counted (definitions of the rules of counting and the axioms; first facts on all rules) |
| version | [`Power/BirthsTimeViews`](Trial/Power/BirthsTimeViews.lean) | Two more views on who counts over time (two more views on who counts over time: the asymmetry, and those who will live whatever the robot does) |
| version | [`Power/BirthsViewLists`](Trial/Power/BirthsViewLists.lean) | Lists of axioms that leave exactly one view on who counts over time (lists of axioms that leave exactly the asymmetry, the necessitarian or the actualist view; persons who count with a weight) |
| version | [`Power/BirthsWhole`](Trial/Power/BirthsWhole.lean) | Births and deaths over time: metrics that may look at the whole life (metrics that may look at the whole life; the axioms for them) |
| version | [`Power/BirthsWholeLists`](Trial/Power/BirthsWholeLists.lean) | Births and deaths over time: three rules, for metrics that may look at the whole life (the lists for the three rules, for whole lives) |
| link | [`Power/BirthsTimeHier`](Trial/Power/BirthsTimeHier.lean) | Births and deaths over time, on hierarchies (every course of events occurs in a hierarchy, so the counterexamples hold there too) |
| link | [`Power/WeightedLivesOrder`](Trial/Power/WeightedLivesOrder.lean) | Two orders of aggregation, with the numbers of humans (people first or moments first: the same for equal exponents; verdicts on anonymity) |
| verdicts | [`AxiomPool/GeneralBirths`](Trial/AxiomPool/GeneralBirths.lean) | The pool of axioms in general: births and deaths with time and chance (axioms of BirthsMoment, stated over time and with chance) |
| verdicts | [`AxiomPool/Newborn`](Trial/AxiomPool/Newborn.lean) | The pool of axioms: births, deaths and trades with those who come later (who is counted: six axioms, four rules) |
| verdicts | [`Power/BirthsAhead`](Trial/Power/BirthsAhead.lean) | Births to come: what the conditions for one moment ask of a metric over time (births to come: a metric that ranks groups alike before and after they are born inherits the conflicts of one moment) |
| verdicts | [`Power/BirthsAny`](Trial/Power/BirthsAny.lean) | Births and deaths over time, whatever one does at one moment (each axiom over time as an identity at one moment, for any metric with common gains) |
| verdicts | [`Power/BirthsConflicts`](Trial/Power/BirthsConflicts.lean) | Three conflicts between axioms on numbers of humans (three conflicts of population ethics that hold for every ranking of groups with RankEqual) |
| verdicts | [`Power/BirthsCriticalTimeDemands`](Trial/Power/BirthsCriticalTimeDemands.lean) | Births and deaths over time with a critical level: what the demands ask of the terms (each demand on the ranking as a condition on the terms; powers as a case) |
| verdicts | [`Power/BirthsDemands`](Trial/Power/BirthsDemands.lean) | More demands on numbers of humans, and the verdicts for a level (further demands on numbers of humans, and the verdicts for the total and a critical level) |
| verdicts | [`Power/BirthsDemandsPower`](Trial/Power/BirthsDemandsPower.lean) | The verdicts for a power of the number as the divisor (the same demands for the mean and for powers of the number as the divisor) |
| verdicts | [`Power/BirthsEvery`](Trial/Power/BirthsEvery.lean) | The conflicts for every way to compare groups, numbers or not (Arrhenius's impossibility theorem for every transitive way to compare groups, numbers or not; without the repugnant conclusion one of two neighbouring powers outranks the other) |
| verdicts | [`Power/BirthsKindsNumbersSeen`](Trial/Power/BirthsKindsNumbersSeen.lean) | Births and deaths over time: the weights and the divisor (each demand over time as a condition on the weights and the divisor) |
| verdicts | [`Power/BirthsMomentMean`](Trial/Power/BirthsMomentMean.lean) | Births and deaths at one moment, the verdicts for the mean |
| verdicts | [`Power/BirthsMomentTable`](Trial/Power/BirthsMomentTable.lean) | Births and deaths at one moment, the verdicts for total, critical level and "all" (the lemmas behind the tables in BirthsMomentVerdicts) |
| verdicts | [`Power/BirthsMomentVerdicts`](Trial/Power/BirthsMomentVerdicts.lean) | Births and deaths at one moment, the tables of the four versions |
| verdicts | [`Power/BirthsNumbersTable`](Trial/Power/BirthsNumbersTable.lean) | What the axioms on births ask of the divisor (what each axiom on births asks of this function) |
| verdicts | [`Power/BirthsSeenAxioms`](Trial/Power/BirthsSeenAxioms.lean) | Births and deaths over time: each axiom is a condition on the weights (each axiom over time as a condition on the weights) |
| verdicts | [`Power/BirthsSlight`](Trial/Power/BirthsSlight.lean) | Arrhenius's theorem with slight differences only (Arrhenius's impossibility theorem if two of the conditions are asked for slight differences only) |
| verdicts | [`Power/BirthsThreshold`](Trial/Power/BirthsThreshold.lean) | Views with a threshold (views on which enough persons above a threshold outrank any number below it: what they keep and what they give up) |
| verdicts | [`Power/BirthsTimeVerdicts`](Trial/Power/BirthsTimeVerdicts.lean) | Births and deaths over time, the verdict table |
| verdicts | [`Power/BirthsWholeAxioms`](Trial/Power/BirthsWholeAxioms.lean) | Births and deaths over time, whole lives: each axiom is a condition on the weights (each axiom as a condition on the weights of whole lives) |
| verdicts | [`Power/BirthsWholeTable`](Trial/Power/BirthsWholeTable.lean) | Births and deaths over time, whole lives: verdicts on eight rules, and no axiom too many (eight rules on who is counted; no axiom of the lists can be left out) |
| verdicts | [`Power/WeightedLives`](Trial/Power/WeightedLives.lean) | Which human lives which life, for players that stand for several humans (two readings of the axiom; the one for humans is equivalent to the split of a player) |
| needed | [`Power/BirthsFamiliesNot`](Trial/Power/BirthsFamiliesNot.lean) | No axiom of the two lists can be dropped (each axiom of the two lists of BirthsFamilies is needed) |
| tools | [`Power/BirthsAnyKinds`](Trial/Power/BirthsAnyKinds.lean) | Groups with players of several kinds: which kinds count, for any metric (which kinds of players count, for any metric of groups; for the other BirthsAny files) |
| tools | [`Power/BirthsKindsNumbersAffine`](Trial/Power/BirthsKindsNumbersAffine.lean) | Groups with players of several kinds, and a divisor: what a list of players adds (for BirthsKindsNumbersForm) |
| tools | [`Power/BirthsKindsNumbersCore`](Trial/Power/BirthsKindsNumbersCore.lean) | Groups with players of several kinds, and a divisor: the proof in terms of powerlessness (for BirthsKindsNumbersForm) |
| tools | [`Power/BirthsKindsNumbersWeights`](Trial/Power/BirthsKindsNumbersWeights.lean) | Groups with players of several kinds, and a divisor: the weights and the divisor (for BirthsKindsNumbersForm) |
| tools | [`Power/BirthsMeans`](Trial/Power/BirthsMeans.lean) | Means over groups of people (means over groups of people, first facts; for BirthsMeansForm) |
| tools | [`Power/BirthsMeansScale`](Trial/Power/BirthsMeansScale.lean) | Only the shares of the numbers count (only the shares of the numbers count, without continuity; for BirthsMeansForm) |
|  | [`Power/BirthsCountedAgg`](Trial/Power/BirthsCountedAgg.lean) | Aggregate power with situation-dependent effective weights |
|  | [`Power/BirthsCountedAggTime`](Trial/Power/BirthsCountedAggTime.lean) | Over-time aggregate power with situation-dependent effective weights |
|  | [`Power/BirthsCountedAggTimeDivisor`](Trial/Power/BirthsCountedAggTimeDivisor.lean) | Varying divisors in the aggregate and value-level over-time recursions |
|  | [`Power/BirthsCountedComparison`](Trial/Power/BirthsCountedComparison.lean) | Comparing counted lacks with different weights and divisors |
|  | [`Power/BirthsCountedCutOwnClassification`](Trial/Power/BirthsCountedCutOwnClassification.lean) | Exact `CutOwn` classification for one positive player |
|  | [`Power/BirthsCountedDemands`](Trial/Power/BirthsCountedDemands.lean) | Situation-dependent counting with a power-of-numbers divisor |
|  | [`Power/BirthsCountedDiagonalCut`](Trial/Power/BirthsCountedDiagonalCut.lean) | A diagonal divisor separating common order from the own-values cut |
|  | [`Power/BirthsCountedDivisorClassification`](Trial/Power/BirthsCountedDivisorClassification.lean) | What the over-time order and cut axioms can classify |
|  | [`Power/BirthsCountedDivisorScale`](Trial/Power/BirthsCountedDivisorScale.lean) | Evaluation-only divisor scaling with situation-dependent weights |
|  | [`Power/BirthsCountedDummyClassification`](Trial/Power/BirthsCountedDummyClassification.lean) | Exact classification of dummy invariance under a varying divisor |
|  | [`Power/BirthsCountedExtension`](Trial/Power/BirthsCountedExtension.lean) | Zero-weight extensions and the divisor |
|  | [`Power/BirthsCountedExtensionDivisor`](Trial/Power/BirthsCountedExtensionDivisor.lean) | Dummy invariance after a zero-weight extension |
|  | [`Power/BirthsCountedGeneralWeight`](Trial/Power/BirthsCountedGeneralWeight.lean) | Varying divisors with general effective weights |
|  | [`Power/BirthsCountedLevel`](Trial/Power/BirthsCountedLevel.lean) | Critical levels with situation-dependent effective weights |
|  | [`Power/BirthsCountedLifeClassification`](Trial/Power/BirthsCountedLifeClassification.lean) | Exact divisor criteria for life invariance over time |
|  | [`Power/BirthsCountedLifeVerdicts`](Trial/Power/BirthsCountedLifeVerdicts.lean) | Absent, dead, and unborn humans with a varying divisor |
|  | [`Power/BirthsCountedMean`](Trial/Power/BirthsCountedMean.lean) | The mean list for situation-dependent effective weights |
|  | [`Power/BirthsCountedMeanDivisor`](Trial/Power/BirthsCountedMeanDivisor.lean) | The mean list with a situation-dependent divisor |
|  | [`Power/BirthsCountedScaled`](Trial/Power/BirthsCountedScaled.lean) | Evaluation-scaled divisors in the over-time counting axioms |
|  | [`Power/BirthsCountedSeenDeath`](Trial/Power/BirthsCountedSeenDeath.lean) | The `deathSame` seen-table line for counted power with a divisor |
|  | [`Power/BirthsCountedSeenDeathVarying`](Trial/Power/BirthsCountedSeenDeathVarying.lean) | The counted `deathSame` axiom with a varying divisor |
|  | [`Power/BirthsCountedTime`](Trial/Power/BirthsCountedTime.lean) | Long-term power with situation-dependent effective weights |
|  | [`Power/BirthsCountedTimeDivisor`](Trial/Power/BirthsCountedTimeDivisor.lean) | Situation-dependent divisors in the over-time counting axioms |
|  | [`Power/BirthsSignedBound`](Trial/Power/BirthsSignedBound.lean) | Bounds for the signed power when the numbers change by a factor |

## Power without goals

### One choice with finitely many outcomes

Which axioms that name no goal leave exactly the individual power of the note?

* **Main theorem** [`GoalFree.goalFree_iff`](SafeAgents/GoalFree/Unique.lean#L116): the characterisation: the five axioms hold exactly for the metrics `power ζ r` with `ζ ≥ 1`, `r ≥ 0`.
* [`GoalFree.TakesSpread.fails`](Trial/GoalFree/KnownMeasures.lean#L262): A measure that takes chance for choice fails three of the five axioms, on every scale: a change of the outcome that nobody steers raises it, a lot that is seen raises it even if both results are alike, and a fair lot in the place of a choice costs nothing.
* [`GoalFree.AxiomLotLoss.of_scale`](Trial/GoalFree/KnownMeasures.lean#L90): where the other four axioms hold and options add up, a change of the scale does not help with the fifth one: if on some scale a lot in the place of a choice always costs the same, then so it does on the scale of the measure.
* [`GoalFree.meanTime_iff`](Trial/GoalFree/VersionsMeanTime.lean#L205): the list with average delays singles out the metric without discounting.
* **Read first**: `Situations` states the five axioms, `Unique` has the theorem. `Needed` and `NeededPlans` show which axioms are needed; `Differences` has axioms on which this metric and Klyubin's empowerment part. `KnownMeasures` has a table of other measures in use and the axioms they meet; its last rows are in `KnownPlans` and `KnownGoals`. `VersionsMeanTime`: delays averaged by volumes.
* Notes: [`goal-free`](notes/goal-free.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`GoalFree/Differences`](SafeAgents/GoalFree/Differences.lean) | Power without goals: axioms on which the two metrics part |
| R (3) | [`GoalFree/Options`](SafeAgents/GoalFree/Options.lean) | Numbers of options: what a choice and a lot do to them |
| R (22) | [`GoalFree/Situations`](SafeAgents/GoalFree/Situations.lean) | Power without goals: situations, and five axioms on them |
| P | [`GoalFree/Complete`](SafeAgents/GoalFree/Complete.lean) | The complete metric without goals |
| P | [`GoalFree/OptionsMean`](SafeAgents/GoalFree/OptionsMean.lean) | Counting options in the arithmetic mean: the individual power |
| P | [`GoalFree/Own`](SafeAgents/GoalFree/Own.lean) | Power without goals: the note's metric and the five axioms |
| P | [`GoalFree/SituationsOk`](SafeAgents/GoalFree/SituationsOk.lean) | Power without goals: the constructions give situations |
| P | [`GoalFree/Unique`](SafeAgents/GoalFree/Unique.lean) | Power without goals: five axioms, and one family of metrics |
| P | [`GoalFree/UniqueAbove`](SafeAgents/GoalFree/UniqueAbove.lean) | Power without goals: no metric on the list counts more than the note |
| P | [`GoalFree/UniqueBelow`](SafeAgents/GoalFree/UniqueBelow.lean) | Power without goals: no metric on the list counts less than the note |
| P | [`GoalFree/UniqueCount`](SafeAgents/GoalFree/UniqueCount.lean) | Power without goals: lots, choices and sure outcomes |
| P | [`GoalFree/UniqueForm`](SafeAgents/GoalFree/UniqueForm.lean) | Power without goals: the count behind a metric |
| P | [`GoalFree/UniqueScale`](SafeAgents/GoalFree/UniqueScale.lean) | Power without goals: the scale of a seen lot is linear or exponential |
| P | [`GoalFree/UniqueSteps`](SafeAgents/GoalFree/UniqueSteps.lean) | Power without goals: comparisons, sure outcomes, the scale |
| P | [`GoalFree/UniqueTold`](SafeAgents/GoalFree/UniqueTold.lean) | Power without goals: to be told more adds at most a fixed amount |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/VersionsMeanTime`](Trial/GoalFree/VersionsMeanTime.lean) | Average times when outcomes blur (times averaged by volumes: only no discounting is left) |
| version | [`GoalFree/VersionsSinglePlans`](Trial/GoalFree/VersionsSinglePlans.lean) | One plan against one plan: sure times (single plans in the place of lots of plans, sure times) |
| verdicts | [`GoalFree/KnownGoals`](Trial/GoalFree/KnownGoals.lean) | Power without goals: the best chance, averaged over all goals (the best chance averaged over all goals, against the five axioms) |
| verdicts | [`GoalFree/KnownMeasures`](Trial/GoalFree/KnownMeasures.lean) | Power without goals: known measures and the five axioms (the entropy of the outcome, the number of outcomes in reach, the capacities of all orders) |
| verdicts | [`GoalFree/KnownPlans`](Trial/GoalFree/KnownPlans.lean) | Power without goals: measures that read how the plans are written down (measures that change if a plan is written down twice) |
| needed | [`GoalFree/Needed`](Trial/GoalFree/Needed.lean) | Power without goals: which axioms cannot be left out (four of the five axioms) |
| needed | [`GoalFree/NeededPlans`](Trial/GoalFree/NeededPlans.lean) | Power without goals: that further plans do not lower power cannot be left out (the fifth axiom; the others are in GoalFree/Needed) |
| needed | [`GoalFree/SeparatePlans`](Trial/GoalFree/SeparatePlans.lean) | Plans whose outcomes do not overlap: five axioms that do not imply the one on seen lots (zero-error power: five axioms on situations do not imply the one on seen lots) |
| example | [`GoalFree/OnePlan`](Trial/GoalFree/OnePlan.lean) | A single plan with an uncertain outcome, and two plans that end in even lots (negative values of both metrics for a single uncertain plan) |
| tools | [`GoalFree/VersionsMeanTimeSteps`](Trial/GoalFree/VersionsMeanTimeSteps.lean) | Average times when outcomes blur: the axioms and the main step (for VersionsMeanTime) |

### Klyubin's empowerment and its regularised version

Which axioms hold exactly for a channel capacity, and how does it compare with individual power?

* **Main theorem** [`GoalFree.klyubin_iff`](SafeAgents/GoalFree/Bits.lean#L125): the six axioms hold exactly for Klyubin's empowerment.
* **Main theorem** [`GoalFree.regAxioms_iff`](SafeAgents/GoalFree/RegUnique.lean#L210): the list holds exactly for the regularised versions with `ζ ≥ 1` and `r ≥ 0`.
* **Main theorem** [`GoalFree.regKlyubin_le`](SafeAgents/GoalFree/Regularised.lean#L149): The entropy-regularised version of Klyubin's empowerment is at most `ζ` times the individual power, in every situation: with volumes, delays and any number of plans.
* [`GoalFree.betterOne_iff`](Trial/GoalFree/VersionsBetterOneAbove.lean#L374): only the best plan counts: the list with the better of two situations leaves just the worth of the best plan.
* [`GoalFree.menuAxioms_iff`](Trial/GoalFree/AllOrders.lean#L206): the metrics on menus alone, with a mean on any increasing scale after a seen lot, are the capacities of all orders: those of the orders `0 < α < ∞`, among them Klyubin's empowerment with `α = 1`, and for `α = ∞` individual power with `ζ = 1` and without a discount.
* **Read first**: `Information` (the capacity of a menu), `Capacity`, `BitsBasics` (six axioms) and `Bits` (they hold for Klyubin's empowerment only); `Regularised`, `RegularisedAxioms`, `RegUnique` for the regularised version. `VersionsBetterOne…`: the better of two situations in the place of the sum. `AllOrders…`: with any scale after a seen lot the capacities of all orders are left.
* Notes: [`goal-free`](notes/goal-free.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (2) | [`GoalFree/BitsBasics`](SafeAgents/GoalFree/BitsBasics.lean) | Power without goals, in bits: six axioms, and menus alone |
| R (1) | [`GoalFree/Capacity`](SafeAgents/GoalFree/Capacity.lean) | Power without goals: Klyubin's empowerment and the five axioms |
| R (1) | [`GoalFree/Floor`](SafeAgents/GoalFree/Floor.lean) | How far `regKlyubin ζ r` and `ζ` times the individual power can be apart |
| R (4) | [`GoalFree/Information`](SafeAgents/GoalFree/Information.lean) | Klyubin's empowerment of a menu |
| R (1) | [`GoalFree/PlanCapacity`](SafeAgents/GoalFree/PlanCapacity.lean) | The capacity of a menu whose plans have a worth of their own |
| R (2) | [`GoalFree/Regularised`](SafeAgents/GoalFree/Regularised.lean) | The entropy-regularised version of Klyubin's empowerment |
| P | [`GoalFree/Bits`](SafeAgents/GoalFree/Bits.lean) | Power without goals, in bits: six axioms, and one metric |
| P | [`GoalFree/BitsAbove`](SafeAgents/GoalFree/BitsAbove.lean) | Power without goals, in bits: at most Klyubin's empowerment |
| P | [`GoalFree/BitsBelow`](SafeAgents/GoalFree/BitsBelow.lean) | Power without goals, in bits: at least Klyubin's empowerment |
| P | [`GoalFree/BitsChoice`](SafeAgents/GoalFree/BitsChoice.lean) | Power without goals, in bits: free choices among sure outcomes |
| P | [`GoalFree/BitsRatio`](SafeAgents/GoalFree/BitsRatio.lean) | Power without goals, in bits: means of powers of a ratio of laws |
| P | [`GoalFree/BitsSpread`](SafeAgents/GoalFree/BitsSpread.lean) | Power without goals, in bits: a way to draw the plan so that it stands out |
| P | [`GoalFree/RegAbove`](SafeAgents/GoalFree/RegAbove.lean) | The regularised version: an upper bound of power |
| P | [`GoalFree/RegBasics`](SafeAgents/GoalFree/RegBasics.lean) | The list of the regularised version: sure outcomes and free choices |
| P | [`GoalFree/RegBelow`](SafeAgents/GoalFree/RegBelow.lean) | The regularised version: a lower bound of power |
| P | [`GoalFree/RegCopies`](SafeAgents/GoalFree/RegCopies.lean) | The regularised version: the same situation many times |
| P | [`GoalFree/RegDraws`](SafeAgents/GoalFree/RegDraws.lean) | The regularised version: a menu imitated by draws |
| P | [`GoalFree/RegLots`](SafeAgents/GoalFree/RegLots.lean) | The regularised version: a seen lot between two situations |
| P | [`GoalFree/RegUnique`](SafeAgents/GoalFree/RegUnique.lean) | Power without goals: five axioms, and the regularised versions |
| P | [`GoalFree/RegWords`](SafeAgents/GoalFree/RegWords.lean) | The regularised version: the power of a code |
| P | [`GoalFree/RegularisedAxioms`](SafeAgents/GoalFree/RegularisedAxioms.lean) | The entropy-regularised version of Klyubin's empowerment meets its list |
| P | [`GoalFree/RegularisedLots`](SafeAgents/GoalFree/RegularisedLots.lean) | The entropy-regularised version of Klyubin's empowerment: lots and choices |
| tools | [`GoalFree/Guess`](SafeAgents/GoalFree/Guess.lean) | Lower bounds of mutual information from the chance to guess right (Fano, Gibbs) (for Floor, Revelation and others) |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/AllOrders`](Trial/GoalFree/AllOrders.lean) | Menus alone, with any scale after a seen lot: the capacities of all orders are what is left (on menus alone, with any scale after a seen lot, the capacities of all orders are left) |
| version | [`GoalFree/VersionsBetterOne`](Trial/GoalFree/VersionsBetterOne.lean) | The better of two situations (the better of two situations in the place of the sum; uniqueness: VersionsBetterOneAbove) |
| version | [`GoalFree/VersionsBetterOneAbove`](Trial/GoalFree/VersionsBetterOneAbove.lean) | The better of two situations: only the best plan counts (characterisation of the worth of the best plan) |
| link | [`GoalFree/CapacityOrders`](Trial/GoalFree/CapacityOrders.lean) | The capacities of the orders `α` of information theory (for ζ = 1 the metrics between empowerment and individual power are capacities of orders above 1) |
| verdicts | [`GoalFree/RegularisedMore`](Trial/GoalFree/RegularisedMore.lean) | The entropy-regularised version of Klyubin's empowerment: further axioms |
| needed | [`GoalFree/BitsNeeded`](Trial/GoalFree/BitsNeeded.lean) | Power without goals, in bits: which axioms cannot be left out (four of the six axioms) |
| needed | [`GoalFree/BitsNeededNoise`](Trial/GoalFree/BitsNeededNoise.lean) | Power without goals, in bits: the axiom on changes that nobody steers is needed |
| needed | [`GoalFree/BitsNeededPlans`](Trial/GoalFree/BitsNeededPlans.lean) | Power without goals, in bits: the axiom on further plans is needed, and so all six are (with the final theorem for all six) |
| tools | [`GoalFree/AllOrdersBasics`](Trial/GoalFree/AllOrdersBasics.lean) | Menus alone, with any scale after a seen lot: the list and first consequences (for AllOrders: the list and what follows at once) |
| tools | [`GoalFree/VersionsBetterOneDraws`](Trial/GoalFree/VersionsBetterOneDraws.lean) | The better of two situations: candidates that are drawn at random (for VersionsBetterOneAbove) |
| tools | [`GoalFree/VersionsBetterOnePlan`](Trial/GoalFree/VersionsBetterOnePlan.lean) | The better of two situations: what one plan is worth (the value of one plan; for VersionsBetterOneAbove) |
| tools | [`GoalFree/VersionsBetterOneSure`](Trial/GoalFree/VersionsBetterOneSure.lean) | The better of two situations: sure outcomes (sure outcomes and free choices; for VersionsBetterOneAbove) |

### The family between the two metrics

What lies between the regularised version and individual power, and which list of axioms holds for all of it?

* **Main theorem** [`GoalFree.family_iff`](SafeAgents/GoalFree/Family.lean#L301): The list holds exactly for the family.
* [`GoalFree.everyOrder_iff`](Trial/GoalFree/EveryOrderIff.lean#L281): The five axioms on options with any increasing scale after a seen lot, where the chances matter, leave one metric for each order up to 1 and each admissible pair of the two other numbers.
* [`GoalFree.optionMetrics_cases`](Trial/GoalFree/OnlyPossibleIff.lean#L155): all metrics that meet the axioms on options and take some mean after a seen lot.
* [`GoalFree.coinAtLeast_family_iff`](Trial/GoalFree/VersionsCoinAtLeast.lean#L345): the list of the family together with this version of the coin axiom: it holds exactly for the metrics of the family with `β < 1`.
* [`GoalFree.mixPower_meets`](Trial/GoalFree/VersionsMix.lean#L44): the mix keeps the axioms that ask for one inequality or for a sum.
* **Read first**: `Between` (the metrics), `Family` (one list for all orders `β`), `HitOrMiss` (an example with numbers). `Mean…` and `Order…` are lemmas on means of an order. `EveryOrder…`: one list for all orders up to 1, orders below 0 among them; `LowPower…` has the metrics of these orders and the proof that there are no others. `OnlyPossible…`: the case that this list leaves out, where only counts which outcomes are possible. `VersionsCoinAtLeast`: a coin costs at least the unit; `VersionsMix`: mixtures of the two ends.
* Notes: [`goal-free`](notes/goal-free.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (3) | [`GoalFree/Between`](SafeAgents/GoalFree/Between.lean) | Metrics between Klyubin's empowerment and individual power |
| R (2) | [`GoalFree/Family`](SafeAgents/GoalFree/Family.lean) | One list of axioms for the whole family |
| P | [`GoalFree/BetweenEnds`](SafeAgents/GoalFree/BetweenEnds.lean) | The two ends of the family between Klyubin's empowerment and power |
| P | [`GoalFree/BetweenFirst`](SafeAgents/GoalFree/BetweenFirst.lean) | The first-order condition for the family of metrics |
| P | [`GoalFree/BetweenOrder`](SafeAgents/GoalFree/BetweenOrder.lean) | The metrics between Klyubin's empowerment and power grow with their order |
| P | [`GoalFree/MeanAbove`](SafeAgents/GoalFree/MeanAbove.lean) | The mean of order β: a bound from one comparison measure |
| P | [`GoalFree/MeanBelow`](SafeAgents/GoalFree/MeanBelow.lean) | The mean of order β: at least the options of the metric between the two |
| P | [`GoalFree/MeanCentre`](SafeAgents/GoalFree/MeanCentre.lean) | The mean of order β: no more options than the metric between the two |
| P | [`GoalFree/MeanCover`](SafeAgents/GoalFree/MeanCover.lean) | Disjoint sets of one size inside the sets of a family |
| P | [`GoalFree/MeanLots`](SafeAgents/GoalFree/MeanLots.lean) | Seen lots under a mean of order β |
| P | [`GoalFree/MeanOrder`](SafeAgents/GoalFree/MeanOrder.lean) | Which orders the mean after a seen lot can have |
| P | [`GoalFree/MeanTypes`](SafeAgents/GoalFree/MeanTypes.lean) | The mean of order β: outcomes of finitely many types |
| P | [`GoalFree/MeanUnique`](SafeAgents/GoalFree/MeanUnique.lean) | The axioms with the mean of order β single out one family |
| P | [`GoalFree/MeanWords`](SafeAgents/GoalFree/MeanWords.lean) | The mean of order β: disjoint sets of outcomes as the words of a code |
| P | [`GoalFree/OrderMeans`](SafeAgents/GoalFree/OrderMeans.lean) | Means of an order, and laws made from laws |
| P | [`GoalFree/Orders`](SafeAgents/GoalFree/Orders.lean) | Sums with a mean over the plans |
| P | [`GoalFree/OrdersChoice`](SafeAgents/GoalFree/OrdersChoice.lean) | Sums with a mean over the plans, over a choice |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/EveryOrderIff`](Trial/GoalFree/EveryOrderIff.lean) | The five axioms on options with any scale after a seen lot: one metric for every order up to 1 (one list for the metrics of all orders up to 1, also below 0; GoalFree/Family has the orders from 0 to 1) |
| version | [`GoalFree/LowPower`](Trial/GoalFree/LowPower.lean) | Metrics that take a mean of an order below 0 (further metrics that meet the common axioms, orders below 0) |
| version | [`GoalFree/LowPowerUnique`](Trial/GoalFree/LowPowerUnique.lean) | A mean of negative order after a seen lot leaves only `lowPower`; no order is above 1 (for each order below 0 there are no other metrics; no order is above 1) |
| version | [`GoalFree/OnlyPossibleIff`](Trial/GoalFree/OnlyPossibleIff.lean) | Metrics for which only counts what is possible: all of them lie between two (metrics for which only counts what is possible: a least and a greatest one, and all metrics of the axioms on options) |
| version | [`GoalFree/OnlyPossibleOther`](Trial/GoalFree/OnlyPossibleOther.lean) | Metrics for which only counts what is possible: the family does not contain all of them (a second family of these metrics, not contained in the first; the metrics are not ordered) |
| version | [`GoalFree/OnlyPossibleValues`](Trial/GoalFree/OnlyPossibleValues.lean) | Metrics for which only counts what is possible: all values between the two bounds are taken (metrics for which only counts what is possible: a family from the least to the greatest one; all values between them are taken) |
| version | [`GoalFree/VersionsCoinAtLeast`](Trial/GoalFree/VersionsCoinAtLeast.lean) | A coin in the place of a choice costs at least the unit (a coin costs at least the unit: the family without its upper end) |
| version | [`GoalFree/VersionsMix`](Trial/GoalFree/VersionsMix.lean) | The two ends of the family, mixed with fixed weights (the two ends of the family mixed with fixed weights: what holds, what fails) |
| link | [`GoalFree/Bent`](Trial/GoalFree/Bent.lean) | Individual power as Klyubin's empowerment with chances changed at a price (the case of order 1; BetweenBent has the whole family and uses this file) |
| link | [`GoalFree/BetweenBent`](Trial/GoalFree/BetweenBent.lean) | The whole family as Klyubin's empowerment with chances changed at a price (each metric of the family is the regularised empowerment with a price for luck) |
| link | [`GoalFree/OnlyPossibleLimit`](Trial/GoalFree/OnlyPossibleLimit.lean) | Metrics for which only counts what is possible: the least one is a limit (the least of these metrics is the limit of the metrics of its order) |
| verdicts | [`GoalFree/LotStrict`](Trial/GoalFree/LotStrict.lean) | When a lot is drawn, power falls on average (strict version of a verdict in GoalFree/Family: when exactly the average falls) |
| verdicts | [`GoalFree/LowPowerLots`](Trial/GoalFree/LowPowerLots.lean) | Metrics of an order below 0: a lot that is seen raises power on average (for orders below 0 a lot that is seen raises power on average) |
| verdicts | [`GoalFree/OrderLoss`](Trial/GoalFree/OrderLoss.lean) | Means of any order: which order, and what a lot costs (a metric takes the mean of one order only; for orders but 0 and 1 the cost of a lot varies) |
| example | [`GoalFree/HitOrMiss`](Trial/GoalFree/HitOrMiss.lean) | Many plans that mostly fail: one example for all the metrics without goals (1024 plans that mostly fail: the values of all metrics of the family follow from the axioms) |
| example | [`GoalFree/OnlyPossibleDiffer`](Trial/GoalFree/OnlyPossibleDiffer.lean) | Metrics for which only counts what is possible: the two metrics differ (three plans and three outcomes where two metrics with the same powers of sure outcomes differ) |
| tools | [`GoalFree/EveryOrder`](Trial/GoalFree/EveryOrder.lean) | Metrics for which only what is possible counts (for EveryOrderIff: metrics for which only what is possible counts) |
| tools | [`GoalFree/LowPowerAbove`](Trial/GoalFree/LowPowerAbove.lean) | A mean of negative order after a seen lot: power is at most that of `lowPower` (for LowPowerUnique: not more power) |
| tools | [`GoalFree/LowPowerBelow`](Trial/GoalFree/LowPowerBelow.lean) | A mean of negative order after a seen lot: power is at least that of `lowPower` (for LowPowerUnique: not less power) |
| tools | [`GoalFree/LowPowerCore`](Trial/GoalFree/LowPowerCore.lean) | A mean of negative order after a seen lot: a bound of the loss from below, up to factors (for LowPowerAbove: the bound up to factors) |
| tools | [`GoalFree/LowPowerParts`](Trial/GoalFree/LowPowerParts.lean) | A mean of negative order after a seen lot: parts of a situation, and menus with bounded chances (for LowPowerCore: parts of a situation, and menus with bounded chances) |
| tools | [`GoalFree/LowPowerSlots`](Trial/GoalFree/LowPowerSlots.lean) | A mean of negative order after a seen lot: plans drawn by means of slots (for LowPowerBelow: plans drawn by means of slots) |
| tools | [`GoalFree/LowPowerTilt`](Trial/GoalFree/LowPowerTilt.lean) | A mean of negative order after a seen lot: a part of a law with a bounded ratio (for LowPowerCore: a part of a law with a bounded ratio) |
| tools | [`GoalFree/LowPowerUnused`](Trial/GoalFree/LowPowerUnused.lean) | A mean of negative order after a seen lot, with volumes and delays: outcomes that need no reading (for the LowPower files: outcomes that need no reading) |
| tools | [`GoalFree/OnlyPossible`](Trial/GoalFree/OnlyPossible.lean) | Metrics for which only counts what is possible: weights on the outcomes (for OnlyPossibleIff: metrics from admissible weights on the outcomes) |
| tools | [`GoalFree/OnlyPossibleAbove`](Trial/GoalFree/OnlyPossibleAbove.lean) | Metrics for which only counts what is possible: an upper bound (for OnlyPossibleIff: the upper bound) |
| tools | [`GoalFree/OnlyPossibleBelow`](Trial/GoalFree/OnlyPossibleBelow.lean) | Metrics for which only counts what is possible: a lower bound (for OnlyPossibleIff: the lower bound) |
| tools | [`GoalFree/OnlyPossibleCosts`](Trial/GoalFree/OnlyPossibleCosts.lean) | Metrics for which only counts what is possible: weights and costs (for OnlyPossibleValues: weights from costs of the outcomes with an exponent) |
| tools | [`GoalFree/OnlyPossibleMixed`](Trial/GoalFree/OnlyPossibleMixed.lean) | Metrics for which only counts what is possible: a further rule from each rule (for OnlyPossibleOther: a further rule for the weights from each rule) |
| tools | [`GoalFree/OnlyPossibleTwo`](Trial/GoalFree/OnlyPossibleTwo.lean) | Metrics for which only counts what is possible: two rules for the weights (for OnlyPossibleIff: the two rules for the weights) |
| tools | [`GoalFree/OrdersBelow`](Trial/GoalFree/OrdersBelow.lean) | Sums with a mean of an order below 1 over the plans (for LowPower) |
| tools | [`GoalFree/VersionsMixLots`](Trial/GoalFree/VersionsMixLots.lean) | A lot between a free choice and one sure outcome (for VersionsMix) |
|  | [`GoalFree/OnlyPossibleBinary`](Trial/GoalFree/OnlyPossibleBinary.lean) | Binary rigidity of the only-possible metrics |
|  | [`GoalFree/OnlyPossibleBlocks`](Trial/GoalFree/OnlyPossibleBlocks.lean) | The blocks of the three-outcome, three-plan example |
|  | [`GoalFree/OnlyPossibleBoundary`](Trial/GoalFree/OnlyPossibleBoundary.lean) | Direct substitution at the boundary of `lowPower` |
|  | [`GoalFree/OnlyPossibleComparisons`](Trial/GoalFree/OnlyPossibleComparisons.lean) | Comparisons of the two only-possible families on `threeWays` |
|  | [`GoalFree/OnlyPossibleDouble`](Trial/GoalFree/OnlyPossibleDouble.lean) | Invariance under doubling outcomes |
|  | [`GoalFree/OnlyPossibleMixedEndpoint`](Trial/GoalFree/OnlyPossibleMixedEndpoint.lean) | The order-one mixed family is the greatest metric |
|  | [`GoalFree/OnlyPossibleMono`](Trial/GoalFree/OnlyPossibleMono.lean) | Parameter monotonicity of the mixed only-possible family |
|  | [`GoalFree/OnlyPossiblePlanBlock`](Trial/GoalFree/OnlyPossiblePlanBlock.lean) | Metrics for which only counts what is possible: the binary case is rigid |
|  | [`GoalFree/OnlyPossibleTimeScale`](Trial/GoalFree/OnlyPossibleTimeScale.lean) | Normalising the delay rate of an only-possible metric |
|  | [`GoalFree/OnlyPossibleUpward`](Trial/GoalFree/OnlyPossibleUpward.lean) | Upward closure of admissible-weight rules |
|  | [`GoalFree/OnlyPossibleWeightAxioms`](Trial/GoalFree/OnlyPossibleWeightAxioms.lean) | Two weight axioms that select the endpoint metrics |

### Several rounds, and how well a goal can be read from behaviour

How do the metrics of a whole play compare with the predictability of a goal?

* **Main theorem** [`GoalFree.game_chain`](SafeAgents/GoalFree/RevealingGame.lean#L544): the chain of the paper, up to the individual power that counts courses.
* [`GoalFree.actsFixed_le`](Trial/GoalFree/VersionsActsFixed.lean#L80): a metric that does not fall when plans are added is at most as large as with strategies.
* [`GoalFree.klyubin_endMenu_le`](Trial/GoalFree/VersionsEndState.lean#L60): if only the end counts, Klyubin's empowerment is at most as large as for whole courses.
* [`GoalFree.coinBits_le_klyubin`](Trial/GoalFree/VersionsOverlap.lean#L299): the bound holds for Klyubin's empowerment, too, for every choice of goals and of ways to pursue them.
* **Read first**: `Rounds`, `RoundsCapacity`, then `RevealingGame`. `VersionsActsFixed`, `VersionsEndState`: acts fixed in advance, and only the last state counts; `VersionsOverlap`: goals that overlap.
* Notes: [`goal-free`](notes/goal-free.md), [`revealing-goals`](notes/revealing-goals.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (2) | [`GoalFree/RevealingGame`](SafeAgents/GoalFree/RevealingGame.lean) | The capacity of the goal-revelation paper is the one of the whole play |
| R (1) | [`GoalFree/Rounds`](SafeAgents/GoalFree/Rounds.lean) | Power without goals: several rounds |
| R (1) | [`GoalFree/RoundsCapacity`](SafeAgents/GoalFree/RoundsCapacity.lean) | Klyubin's empowerment over several rounds, also entropy-regularised |
| P | [`GoalFree/RevealingPlay`](SafeAgents/GoalFree/RevealingPlay.lean) | Plays of the goal-revelation paper: the first round, and a formula for directed information |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/VersionsActsFixed`](Trial/GoalFree/VersionsActsFixed.lean) | Acts that are fixed in advance (acts fixed in advance; with an example that tells the two metrics apart) |
| version | [`GoalFree/VersionsEndState`](Trial/GoalFree/VersionsEndState.lean) | Only the state at the end counts (only the state at the end counts, with and without fixed acts) |
| version | [`GoalFree/VersionsOverlap`](Trial/GoalFree/VersionsOverlap.lean) | Goals that may overlap: how much the course tells about the goal (goals that overlap: a lower bound for how well a goal can be read) |
| link | [`GoalFree/RevealingPower`](Trial/GoalFree/RevealingPower.lean) | The individual power of the goal-revelation paper is the metric with random times |
| link | [`GoalFree/Revelation`](Trial/GoalFree/Revelation.lean) | How well the outcome predicts the goal (bounds from the goal-revelation paper, for situations) |
| example | [`GoalFree/RemarksPlans`](Trial/GoalFree/RemarksPlans.lean) | Small examples about plans, coins and states (two counts where chance decides, single states as goals, numbers of two examples) |
| example | [`GoalFree/VersionsEndStateExamples`](Trial/GoalFree/VersionsEndStateExamples.lean) | Only the state at the end counts: two examples (for VersionsEndState) |
| example | [`GoalFree/VersionsOverlapSharp`](Trial/GoalFree/VersionsOverlapSharp.lean) | Goals that may overlap: the bound is reached (the bound of VersionsOverlap is reached) |
|  | [`GoalFree/RevealChain`](Trial/GoalFree/RevealChain.lean) | A deterministic play comparing the two counts |
|  | [`GoalFree/RevealCherry`](Trial/GoalFree/RevealCherry.lean) |  |
|  | [`GoalFree/RevealCompare`](Trial/GoalFree/RevealCompare.lean) | Comparing optimized RevealingGoals power with prospect and journey counts |
|  | [`GoalFree/RevealTrajCherry`](Trial/GoalFree/RevealTrajCherry.lean) | `HumanModel.trajCount` and RevealingGoals on the stochastic cherry |
|  | [`GoalFree/RevealTrajEmbedding`](Trial/GoalFree/RevealTrajEmbedding.lean) | Embedding RevealingGoals goals into the HumanModel trajectory count |
|  | [`GoalFree/RevealTrajVariational`](Trial/GoalFree/RevealTrajVariational.lean) | Variational comparison of RevealingGoals power with a trajectory count |

### Random times, plans that may fail, any number of plans

Do the characterisations hold where outcomes come at random times or not at all?

* [`GoalFree.prospectAxioms_existsUnique`](SafeAgents/GoalFree/ProspectsUnique.lean#L407): The characterisation, for exactly one pair of numbers.
* [`GoalFree.prospectOptionAxioms_existsUnique`](Trial/GoalFree/ProspectsFamilyIff.lean#L210): The characterisation, for exactly one triple of numbers.
* [`GoalFree.noLotAxioms_iff`](Trial/GoalFree/NoLotsFamily.lean#L62): On prospects the axiom on seen lots follows from the other five axioms.
* [`GoalFree.prospectShared_iff_single`](Trial/GoalFree/VersionsSinglePlansRandom.lean#L336): The four shared axioms with lots and with single plans say the same.
* [`GoalFree.laterFactor_iff`](Trial/GoalFree/VersionsHandOver.lean#L135): With a factor other than 1 only constants are left.
* **Read first**: `Prospects` contains the situations with sure delays as a special case; `ProspectsUnique` has the characterisation, `ProspectsFamily…` the one of the whole family; `NoLots…` shows that one of its six axioms follows from the others (start with `NoLotsFamily`).
* Notes: [`goal-free`](notes/goal-free.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (19) | [`GoalFree/Prospects`](SafeAgents/GoalFree/Prospects.lean) | Power without goals: random times, plans that may fail, any number of plans |
| R (1) | [`GoalFree/ProspectsCount`](SafeAgents/GoalFree/ProspectsCount.lean) | The count behind a metric on prospects: names, merging, seen lots |
| R (1) | [`GoalFree/ProspectsPeople`](SafeAgents/GoalFree/ProspectsPeople.lean) | Several persons and the long run, with random times |
| R (1) | [`GoalFree/ProspectsRounds`](SafeAgents/GoalFree/ProspectsRounds.lean) | Several rounds with random times |
| P | [`GoalFree/ProspectsBounds`](SafeAgents/GoalFree/ProspectsBounds.lean) | Tools for bounds of the power of a prospect whose outcomes come within a given time |
| P | [`GoalFree/ProspectsFixed`](SafeAgents/GoalFree/ProspectsFixed.lean) | Situations among the prospects |
| P | [`GoalFree/ProspectsLoss`](SafeAgents/GoalFree/ProspectsLoss.lean) | What a plan that may come to nothing costs, and choices among such plans |
| P | [`GoalFree/ProspectsOwn`](SafeAgents/GoalFree/ProspectsOwn.lean) | The note's metric meets the five axioms on prospects |
| P | [`GoalFree/ProspectsRepeat`](SafeAgents/GoalFree/ProspectsRepeat.lean) | A prospect again and again: factors that do not matter |
| P | [`GoalFree/ProspectsSandwich`](SafeAgents/GoalFree/ProspectsSandwich.lean) | The count of a prospect between two multiples of the note's count |
| P | [`GoalFree/ProspectsUnique`](SafeAgents/GoalFree/ProspectsUnique.lean) | The five axioms on prospects force the note's metric, also for random times |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/NoLotsFamily`](Trial/GoalFree/NoLotsFamily.lean) | On prospects the axiom on seen lots follows from the other axioms (the whole family on prospects from five axioms; the one on seen lots follows) |
| version | [`GoalFree/ProspectsFamily`](Trial/GoalFree/ProspectsFamily.lean) | Metrics between Klyubin's empowerment and individual power, for random times (definitions; the characterisation is in ProspectsFamilyIff) |
| version | [`GoalFree/ProspectsFamilyIff`](Trial/GoalFree/ProspectsFamilyIff.lean) | The characterisation of the family of metrics for random times (list of the whole family, on the larger domain with random times) |
| version | [`GoalFree/ProspectsFamilyList`](Trial/GoalFree/ProspectsFamilyList.lean) | The family of metrics for random times meets its list of axioms (the easier half of the characterisation in ProspectsFamilyIff) |
| version | [`GoalFree/ProspectsFamilyPeople`](Trial/GoalFree/ProspectsFamilyPeople.lean) | Several persons and the long run, with the family of metrics on prospects |
| version | [`GoalFree/VersionsHandOver`](Trial/GoalFree/VersionsHandOver.lean) | What comes later counts less by a fixed factor (a fixed factor for what comes later) |
| version | [`GoalFree/VersionsSinglePlansRandom`](Trial/GoalFree/VersionsSinglePlansRandom.lean) | One plan against one plan: random times and any number of plans (single plans in the place of lots of plans, random times) |
| link | [`GoalFree/ProspectsFamilyOrder`](Trial/GoalFree/ProspectsFamilyOrder.lean) | How the family of metrics on prospects depends on its order (the metrics grow with their order and tend to the individual power) |
| verdicts | [`GoalFree/ProspectsFamilyLoss`](Trial/GoalFree/ProspectsFamilyLoss.lean) | What failing and waiting cost in the family of metrics (consequences of the axioms: formulas for a chance to fail and a random wait) |
| needed | [`GoalFree/ProspectsBits`](Trial/GoalFree/ProspectsBits.lean) | No metric meets the axioms of the regularised empowerment once plans may come to nothing (impossibility result; ProspectsFamily uses its lemmas) |
| needed | [`GoalFree/ProspectsFamilyNeeded`](Trial/GoalFree/ProspectsFamilyNeeded.lean) | Which axioms of the family on prospects cannot be left out (five of the six axioms) |
| needed | [`GoalFree/ProspectsNeeded`](Trial/GoalFree/ProspectsNeeded.lean) | Power without goals, with random times: three axioms that cannot be left out (three of the five axioms; the one on further plans: ProspectsNeededPlans) |
| needed | [`GoalFree/ProspectsNeededList`](Trial/GoalFree/ProspectsNeededList.lean) | A list without redundant axioms, for groups with prospects and for moves with random times (also: three of the twenty conditions follow from the others) |
| needed | [`GoalFree/ProspectsNeededPeople`](Trial/GoalFree/ProspectsNeededPeople.lean) | No axiom on several persons can be left out, for prospects (for every metric for one human under which unrelated outlooks add up) |
| needed | [`GoalFree/ProspectsNeededPlans`](Trial/GoalFree/ProspectsNeededPlans.lean) | Power without goals, random times: that further plans do not lower power is needed |
| tools | [`GoalFree/NoLotsAbove`](Trial/GoalFree/NoLotsAbove.lean) | Prospects without the axiom on seen lots: a bound from above by random rooms (for NoLotsFamily: random rooms) |
| tools | [`GoalFree/NoLotsAgree`](Trial/GoalFree/NoLotsAgree.lean) | Prospects without the axiom on seen lots: random times, and any number of plans (for NoLotsFamily: random times and any number of plans) |
| tools | [`GoalFree/NoLotsBasics`](Trial/GoalFree/NoLotsBasics.lean) | Prospects without the axiom on seen lots: the list, and a general comparison (for NoLotsFamily: the list of five axioms and a general comparison) |
| tools | [`GoalFree/NoLotsBelow`](Trial/GoalFree/NoLotsBelow.lean) | Prospects without the axiom on seen lots: a bound from below by a random code book (for NoLotsFamily: a random code book) |
| tools | [`GoalFree/NoLotsLevels`](Trial/GoalFree/NoLotsLevels.lean) | Prospects without the axiom on seen lots: the bound from above without a constant (for NoLotsFamily: the bound from above without a constant) |
| tools | [`GoalFree/NoLotsNumbers`](Trial/GoalFree/NoLotsNumbers.lean) | Prospects without the axiom on seen lots: the three numbers of a metric (for NoLotsFamily: the three numbers of a metric) |
| tools | [`GoalFree/NoLotsSlots`](Trial/GoalFree/NoLotsSlots.lean) | Prospects without the axiom on seen lots: random times, in slots (for NoLotsFamily: random times in slots) |
| tools | [`GoalFree/NoLotsTypes`](Trial/GoalFree/NoLotsTypes.lean) | Prospects without the axiom on seen lots: the bound from below without a constant (for NoLotsFamily: the bound from below without a constant) |
| tools | [`GoalFree/NoLotsValue`](Trial/GoalFree/NoLotsValue.lean) | Prospects without the axiom on seen lots: finitely many plans, and fixed times (for NoLotsFamily: finitely many plans and fixed times) |
| tools | [`GoalFree/ProspectsAgree`](Trial/GoalFree/ProspectsAgree.lean) | Metrics that agree on situations agree for random times (main step of the characterisation in ProspectsFamilyIff) |
| tools | [`GoalFree/ProspectsFamilyAxioms`](Trial/GoalFree/ProspectsFamilyAxioms.lean) | The sums of the metrics between Klyubin's empowerment and individual power (for ProspectsFamilyList) |
| tools | [`GoalFree/ProspectsFamilyLimits`](Trial/GoalFree/ProspectsFamilyLimits.lean) | The family of metrics for random times, and times without a bound (for ProspectsFamilyIff) |
| tools | [`GoalFree/ProspectsNet`](Trial/GoalFree/ProspectsNet.lean) | Prospects with fixed times are close to situations (for ProspectsAgree) |
| tools | [`GoalFree/ProspectsRows`](Trial/GoalFree/ProspectsRows.lean) | Sums over rows of chances that need not add up to 1 (for ProspectsFamily) |
| tools | [`GoalFree/ProspectsSlots`](Trial/GoalFree/ProspectsSlots.lean) | Prospects whose outcomes are split by slots of time (for ProspectsAgree) |
| tools | [`GoalFree/VersionsSampling`](Trial/GoalFree/VersionsSampling.lean) | Any lot among plans is nearly an even lot among a fixed number of them (for VersionsSinglePlansRandom) |

### Any set of outcomes

What remains if the outcomes form any measurable space?

* [`GoalFree.wideAxioms_existsUnique`](Trial/GoalFree/WideForm.lean#L617): And for one pair of numbers only.
* [`GoalFree.bounded_existsUnique`](Trial/GoalFree/WideIff.lean#L371): … and for exactly one choice of the two numbers.
* **Read first**: `Wide`, `WideForm`, `WideFinite` (finitely many outcomes as a special case), `WideBeyond` (where the five axioms are not enough).
* Notes: [`goal-free`](notes/goal-free.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/Wide`](Trial/GoalFree/Wide.lean) | Power without goals for any set of outcomes: definitions, and a list of six axioms (outcomes in any measurable space: definitions and the list with six axioms) |
| version | [`GoalFree/WideFive`](Trial/GoalFree/WideFive.lean) | Power without goals for any set of outcomes: the note's metric meets the five axioms (the five axioms asked of any outcomes; the easier half of WideIff) |
| version | [`GoalFree/WideForm`](Trial/GoalFree/WideForm.lean) | Power without goals for any set of outcomes: six axioms single out the note's metric (characterisation with a sixth axiom, on all prospects with any outcomes) |
| version | [`GoalFree/WideIff`](Trial/GoalFree/WideIff.lean) | Any set of outcomes: five axioms suffice for finite volume and bounded densities (characterisation with five axioms, for finite volume and bounded densities) |
| needed | [`GoalFree/WideBeyond`](Trial/GoalFree/WideBeyond.lean) | Power without goals: where five axioms are not enough (both conditions of WideIff (finite volume, bounded densities) are needed) |
| example | [`GoalFree/RemarksWide`](Trial/GoalFree/RemarksWide.lean) | The five axioms on wide prospects do not keep infinite power out (infinite power meets the five axioms on wide prospects) |
| example | [`GoalFree/WideExample`](Trial/GoalFree/WideExample.lean) | Power without goals: placing a marker on a line (the power is log₂(1/error) + (1/ζ) log₂(length)) |
| tools | [`GoalFree/WideBounded`](Trial/GoalFree/WideBounded.lean) | Power without goals: wide prospects with a finite volume and bounded densities (the class of prospects on which WideIff holds) |
| tools | [`GoalFree/WideCells`](Trial/GoalFree/WideCells.lean) | Power without goals: finite descriptions of a space of outcomes (for Wide and WideForm) |
| tools | [`GoalFree/WideFinite`](Trial/GoalFree/WideFinite.lean) | Power without goals: finite prospects among the wide ones (for WideIff: the theorem for finitely many outcomes applies there) |
| tools | [`GoalFree/WideNoise`](Trial/GoalFree/WideNoise.lean) | Power without goals: a change of the outcome that nobody steers, for any number of outcomes (the first of the five axioms for the metric, used by WideFive) |
| tools | [`GoalFree/WideNow`](Trial/GoalFree/WideNow.lean) | Power without goals: prospects with one plan and without a wait (for WideUpper) |
| tools | [`GoalFree/WideOps`](Trial/GoalFree/WideOps.lean) | Power without goals: the constructions for any number of outcomes (definitions of the constructions that the axioms speak of) |
| tools | [`GoalFree/WideUpper`](Trial/GoalFree/WideUpper.lean) | Power without goals: no more power than the metric (the harder half of the characterisation in WideIff) |
| tools | [`GoalFree/WideWaits`](Trial/GoalFree/WideWaits.lean) | Power without goals: random times split off the outcome (for WideUpper) |

### Several persons, hierarchies, the complete metric

Do axioms that name no goal leave exactly the complete metric of the note, on every hierarchy?

* **Main theorem** [`hier_iff_unique`](SafeAgents/GoalFree/HierComplete.lean#L464): The characterisation with exactly one choice of the numbers.
* **Read first**: `People` (several persons), `HierOutlook` (what a person has before them in a hierarchy), `HierComplete` (the theorem).
* Notes: [`goal-free`](notes/goal-free.md), [`hierarchy-metric`](notes/hierarchy-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (7) | [`GoalFree/HierComplete`](SafeAgents/GoalFree/HierComplete.lean) | The complete metric on hierarchies of models, characterised without goals |
| R (6) | [`GoalFree/HierOutlook`](SafeAgents/GoalFree/HierOutlook.lean) | The outlook of a player in a hierarchy of models |
| R (1) | [`GoalFree/Outlook`](SafeAgents/GoalFree/Outlook.lean) | What one person has before them, in general |
| R (8) | [`GoalFree/People`](SafeAgents/GoalFree/People.lean) | Several persons, each with a situation of their own |
| P | [`GoalFree/PeopleForm`](SafeAgents/GoalFree/PeopleForm.lean) | The power of all, characterised without goals |
| P | [`GoalFree/PeopleMetrics`](SafeAgents/GoalFree/PeopleMetrics.lean) | The power of all for the three lists on one human |
| verdicts | [`GoalFree/CommonLot`](SafeAgents/GoalFree/CommonLot.lean) | A lot that everybody sees (what the draw of a public lot does to the power of all, for metrics of every order) |
| verdicts | [`GoalFree/Veil`](SafeAgents/GoalFree/Veil.lean) | Chance for one human and inequality between humans (the veil axiom holds exactly if the mean after a lot has the order −ξ) |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`GoalFree/HierEndless`](Trial/GoalFree/HierEndless.lean) | The axioms without goals where plays may never end (characterisation without goals for plays that may never end) |
| version | [`GoalFree/HierEndlessUnique`](Trial/GoalFree/HierEndlessUnique.lean) | The axioms without goals where plays may never end: one choice of the six numbers (the same with exactly one choice of the numbers) |
| version | [`GoalFree/VersionsSinglePlansWhole`](Trial/GoalFree/VersionsSinglePlansWhole.lean) | The whole metric, with a comparison of single plans (single plans in the place of lots of plans, the whole metric) |
| needed | [`GoalFree/HierNeeded`](Trial/GoalFree/HierNeeded.lean) | Nothing can be left out of the shorter list for the characterisation on hierarchies (final theorem for the seventeen conditions) |
| needed | [`GoalFree/PeopleNeededLists`](Trial/GoalFree/PeopleNeededLists.lean) | No axiom on several persons can be left out, for each of three lists for one human (people_needed: for every metric for one human under which unrelated outlooks add up) |

## A pool of candidate axioms

### One choice: outcomes, volumes, channels, options

Which axioms from the literature on choice and information hold for the metric of the note, and for which numbers?

* **Read first**: `Menus` first; each file starts with a table of its axioms and verdicts.
* Notes: [`axiom-pool`](notes/axiom-pool.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`AxiomPool/Channels`](SafeAgents/AxiomPool/Channels.lean) | The pool of axioms without goals: outcomes seen through a channel |
| R (1) | [`AxiomPool/ChannelsLoss`](SafeAgents/AxiomPool/ChannelsLoss.lean) | The pool of axioms without goals: lost outcomes and noise |
| R (1) | [`AxiomPool/ChannelsNumbers`](SafeAgents/AxiomPool/ChannelsNumbers.lean) | The pool of axioms without goals: numbers of outcomes and of options |
| R (8) | [`AxiomPool/Menus`](SafeAgents/AxiomPool/Menus.lean) | The pool of axioms: what one person can bring about |
| R (1) | [`AxiomPool/Volumes`](SafeAgents/AxiomPool/Volumes.lean) | The pool of axioms: volumes behind a channel |
| verdicts | [`AxiomPool/ChannelsMeaning`](SafeAgents/AxiomPool/ChannelsMeaning.lean) | The pool of axioms without goals: power read as information, guesses or goals attained (one round, information, guesses, goals attained; several rounds: GeneralRoundsNumbers) |
| verdicts | [`AxiomPool/ChannelsSplit`](SafeAgents/AxiomPool/ChannelsSplit.lean) | The pool of axioms without goals: outcomes split by lot, and names (one round; several rounds: GeneralRoundsSplit) |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`AxiomPool/ShortList`](Trial/AxiomPool/ShortList.lean) | A short list of axioms that singles out the formula for one round (characterisation of the note's formula for one round, by four axioms) |
| version | [`AxiomPool/ShortListMenus`](Trial/AxiomPool/ShortListMenus.lean) | A short list of axioms that names no goal (characterisation of the ranking of menus, by three axioms; also: each is needed) |
| verdicts | [`AxiomPool/ChannelsCoordinates`](Trial/AxiomPool/ChannelsCoordinates.lean) | The pool of axioms without goals: a continuum of outcomes in other coordinates (for a continuum of outcomes; with an example where the volumes do not go along) |
| verdicts | [`AxiomPool/ChannelsEnds`](Trial/AxiomPool/ChannelsEnds.lean) | The pool of axioms without goals: does only the end count? (the note's metric also counts what lies on the way) |
| verdicts | [`AxiomPool/ChannelsMixtures`](Trial/AxiomPool/ChannelsMixtures.lean) | The pool of axioms without goals: chance, seen and unseen (one round; one of its axioms for several rounds: GeneralRoundsChange) |
| verdicts | [`AxiomPool/Options`](Trial/AxiomPool/Options.lean) | The pool of axioms: freedom of choice, more options (one axiom gives seven others) |
| verdicts | [`AxiomPool/OptionsActs`](Trial/AxiomPool/OptionsActs.lean) | The pool of axioms: whether the own act counts (two versions of the note's metric side by side) |
| verdicts | [`AxiomPool/OptionsActsMore`](Trial/AxiomPool/OptionsActsMore.lean) | Goals that read the own act: prevention, a common chance of failure, joint waypoints |
| verdicts | [`AxiomPool/OptionsApart`](Trial/AxiomPool/OptionsApart.lean) | The pool of axioms: options that are drawn apart |
| verdicts | [`AxiomPool/OptionsChance`](Trial/AxiomPool/OptionsChance.lean) | The pool of axioms: no choice, luck, and chance before a choice |
| verdicts | [`AxiomPool/OptionsDifference`](Trial/AxiomPool/OptionsDifference.lean) | When the note's metric counts only what the choice changes (sharpens a verdict of OptionsWidths to an exact condition) |
| verdicts | [`AxiomPool/OptionsGoals`](Trial/AxiomPool/OptionsGoals.lean) | The pool of axioms: options and the goals behind them |
| verdicts | [`AxiomPool/OptionsNamed`](Trial/AxiomPool/OptionsNamed.lean) | The pool of axioms: options whose own act is a part of the waypoint (the default of the note; the other Options files treat goals on the landing only) |
| verdicts | [`AxiomPool/OptionsNamedMore`](Trial/AxiomPool/OptionsNamedMore.lean) | The pool of axioms: more on options whose own act is a part of the waypoint |
| verdicts | [`AxiomPool/OptionsPrevent`](Trial/AxiomPool/OptionsPrevent.lean) | To attain and to prevent, with volumes and times (extends a verdict of OptionsWidths to outcomes with volumes and times) |
| verdicts | [`AxiomPool/OptionsRedundant`](Trial/AxiomPool/OptionsRedundant.lean) | The pool of axioms: options that make each other redundant |
| verdicts | [`AxiomPool/OptionsWidths`](Trial/AxiomPool/OptionsWidths.lean) | The pool of axioms: prevention, best options, and what a choice changes (OptionsPrevent and OptionsDifference extend two of the verdicts) |
| needed | [`AxiomPool/ShortListNeeded`](Trial/AxiomPool/ShortListNeeded.lean) | The short list of axioms for one round: each is needed, and a fifth one gives `ζ > 1` (also: a fifth axiom gives the range of the exponent above 1) |
| tools | [`AxiomPool/OptionsLemmas`](Trial/AxiomPool/OptionsLemmas.lean) | The pool of axioms: freedom of choice, lemmas |

### Several decisions in a row

The same for games of several rounds.

* **Read first**: `Trees` and `Rounds` first. `GeneralRounds…` states the axioms of one round for games of several rounds; those for one round follow (`onOneRound`).
* Notes: [`axiom-pool`](notes/axiom-pool.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`AxiomPool/Trees`](SafeAgents/AxiomPool/Trees.lean) | The pool of axioms: several decisions in a row |
| verdicts | [`AxiomPool/GeneralRoundsNumbers`](SafeAgents/AxiomPool/GeneralRoundsNumbers.lean) | The pool of axioms without goals: numbers of ends and of ways in a game (states axioms of ChannelsNumbers and ChannelsMeaning for several rounds) |
| verdicts | [`AxiomPool/Rewriting`](SafeAgents/AxiomPool/Rewriting.lean) | The pool of axioms: rewriting a game, and symmetric positions |
| verdicts | [`AxiomPool/Rounds`](SafeAgents/AxiomPool/Rounds.lean) | The pool of axioms: several rounds, recursion and horizon |
| verdicts | [`AxiomPool/RoundsAfter`](SafeAgents/AxiomPool/RoundsAfter.lean) | The pool of axioms: one game after another |
| verdicts | [`AxiomPool/RoundsTogether`](SafeAgents/AxiomPool/RoundsTogether.lean) | The pool of axioms: two games at the same time, over several rounds |
| tools | [`AxiomPool/GeneralRounds`](SafeAgents/AxiomPool/GeneralRounds.lean) | The pool of axioms without goals: from one round to several (carries verdicts between one round and several) |
| tools | [`AxiomPool/RoundsPlans`](SafeAgents/AxiomPool/RoundsPlans.lean) | The pool of axioms: plans for several rounds (defines metrics that read goals and options only) |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| verdicts | [`AxiomPool/GeneralRoundsChange`](Trial/AxiomPool/GeneralRoundsChange.lean) | The pool of axioms without goals: a small change of the chances of a game (states an axiom of ChannelsMixtures for several rounds) |
| verdicts | [`AxiomPool/GeneralRoundsChannels`](Trial/AxiomPool/GeneralRoundsChannels.lean) | The pool of axioms without goals: channels in a game of several rounds (states axioms of Channels and ChannelsLoss for several rounds) |
| verdicts | [`AxiomPool/GeneralRoundsEnds`](Trial/AxiomPool/GeneralRoundsEnds.lean) | The pool of axioms without goals: a metric that counts complete plays (compares this version with the note's metric on the axioms of GeneralRoundsNumbers) |
| verdicts | [`AxiomPool/GeneralRoundsSplit`](Trial/AxiomPool/GeneralRoundsSplit.lean) | The pool of axioms without goals: split and separate landings in a game (states axioms of ChannelsSplit and ChannelsNumbers for several rounds) |
| verdicts | [`AxiomPool/RoundsBehaviour`](Trial/AxiomPool/RoundsBehaviour.lean) | The pool of axioms: how the person would act |
| verdicts | [`AxiomPool/RoundsCopies`](Trial/AxiomPool/RoundsCopies.lean) | The pool of axioms: copies of states, and records of choices |
| verdicts | [`AxiomPool/RoundsSeeing`](Trial/AxiomPool/RoundsSeeing.lean) | The pool of axioms: seeing what chance did |
| verdicts | [`AxiomPool/RoundsTime`](Trial/AxiomPool/RoundsTime.lean) | The pool of axioms: waiting |

### Several people, time and chance

Which axioms on equity, on time and on risk hold for which order of aggregation?

* **Read first**: `Orders` states the three orders of aggregation. `GeneralLives`, `GeneralTimes`, `GeneralStretches` and `GeneralStretchLaws` state axioms for every prospect with chance; the ones for sure courses (`Transfers`, `Trades`, `Stretches`, `OverTime`, …) follow. The axioms on births stand under “Births, deaths, and which human lives which life”.
* Notes: [`axiom-pool`](notes/axiom-pool.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`AxiomPool/Orders`](Trial/AxiomPool/Orders.lean) | The pool of axioms: humans, time and chance, in three orders (definitions: three orders side by side, the note's metric is one of them) |
| link | [`AxiomPool/Agree`](Trial/AxiomPool/Agree.lean) | When the three orders agree, and two inequalities (two orders agree if their two exponents are equal) |
| link | [`AxiomPool/OrdersCompared`](Trial/AxiomPool/OrdersCompared.lean) | The three orders of adding up, compared (which order gives more power, by the exponents) |
| verdicts | [`AxiomPool/AcrossHumans`](Trial/AxiomPool/AcrossHumans.lean) | Own long-term power, humans who are not concerned, and numbers |
| verdicts | [`AxiomPool/AddBits`](Trial/AxiomPool/AddBits.lean) | A metric that adds up bits (another metric, which fails axioms that hold for all three orders) |
| verdicts | [`AxiomPool/Chance`](Trial/AxiomPool/Chance.lean) | The pool of axioms: lotteries, fair coins, and first verdicts for the three orders |
| verdicts | [`AxiomPool/ChanceFates`](Trial/AxiomPool/ChanceFates.lean) | The pool of axioms: common fates, equal worlds, groups side by side |
| verdicts | [`AxiomPool/ChanceHumans`](Trial/AxiomPool/ChanceHumans.lean) | The pool of axioms: chance and several humans |
| verdicts | [`AxiomPool/FutureLives`](Trial/AxiomPool/FutureLives.lean) | The pool of axioms: equity for the future, for the orders that begin with lives |
| verdicts | [`AxiomPool/FutureRates`](Trial/AxiomPool/FutureRates.lean) | The pool of axioms: the future and own rates of discounting (sure courses of events; with chance: GeneralStretches) |
| verdicts | [`AxiomPool/GeneralLives`](Trial/AxiomPool/GeneralLives.lean) | The pool of axioms in general: whole lives with chance (four earlier axioms with chance; the earlier ones follow) |
| verdicts | [`AxiomPool/GeneralStretchLaws`](Trial/AxiomPool/GeneralStretchLaws.lean) | The pool of axioms in general: stretches of time by chance (axioms of Stretches and GeneralStretches for random stretches) |
| verdicts | [`AxiomPool/GeneralStretches`](Trial/AxiomPool/GeneralStretches.lean) | The pool of axioms in general: stretches of time and the future, with chance (axioms of Stretches and FutureRates with chance; the earlier ones follow) |
| verdicts | [`AxiomPool/GeneralTimes`](Trial/AxiomPool/GeneralTimes.lean) | The pool of axioms in general: time, with chance (axioms of OverTime and Recursion with chance; the earlier ones follow) |
| verdicts | [`AxiomPool/KeepOpen`](Trial/AxiomPool/KeepOpen.lean) | The pool of axioms: keeping options open (compares two actions of the robot, for several humans) |
| verdicts | [`AxiomPool/LaterLives`](Trial/AxiomPool/LaterLives.lean) | Power now and later, and lives that begin later |
| verdicts | [`AxiomPool/OverTime`](Trial/AxiomPool/OverTime.lean) | The pool of axioms: a common past, and times at which two worlds agree (sure courses of events; with chance: GeneralTimes, GeneralLives) |
| verdicts | [`AxiomPool/OwnTrade`](Trial/AxiomPool/OwnTrade.lean) | Moving power within one's own life |
| verdicts | [`AxiomPool/Recursion`](Trial/AxiomPool/Recursion.lean) | Axioms on recursion and on a stable ranking over time, for courses of events with chance (states the axioms; the table is proved in RecursionVerdicts) |
| verdicts | [`AxiomPool/RecursionVerdicts`](Trial/AxiomPool/RecursionVerdicts.lean) | The pool of axioms: courses of events with chance, verdicts (proves the table in Recursion) |
| verdicts | [`AxiomPool/Stretches`](Trial/AxiomPool/Stretches.lean) | The pool of axioms: stretches of time (sure courses of events; with chance: GeneralStretches) |
| verdicts | [`AxiomPool/Trades`](Trial/AxiomPool/Trades.lean) | Trades: who pays with later power for present power |
| verdicts | [`AxiomPool/TradesChance`](Trial/AxiomPool/TradesChance.lean) | Trades where only chance makes a difference (the case that TradesLives leaves open) |
| verdicts | [`AxiomPool/TradesLives`](Trial/AxiomPool/TradesLives.lean) | Trades, for the orders that go through the lives |
| verdicts | [`AxiomPool/Transfers`](Trial/AxiomPool/Transfers.lean) | Transfers of power between humans |
| verdicts | [`AxiomPool/TransfersLives`](Trial/AxiomPool/TransfersLives.lean) | Transfers of own long-term power |
| example | [`AxiomPool/RemarksLives`](Trial/AxiomPool/RemarksLives.lean) | Small facts about lives, about what the others do, and about a large exponent (two persons who change places, a belief in matching pennies, a limit over time) |
| tools | [`AxiomPool/ChanceLemmas`](Trial/AxiomPool/ChanceLemmas.lean) | The pool of axioms: tools for the axioms on chance and time |
| tools | [`AxiomPool/Compare`](Trial/AxiomPool/Compare.lean) | Tools on the three orders: one human alone, and more power in one situation |
| tools | [`AxiomPool/RecursionLemmas`](Trial/AxiomPool/RecursionLemmas.lean) | The pool of axioms: tools for the axioms on courses of events with chance (for Recursion) |
| tools | [`AxiomPool/TwoWorlds`](Trial/AxiomPool/TwoWorlds.lean) | Two small worlds in which the orders can be told apart (the counterexamples of Trades and KeepOpen) |

## Rules of the robot

### Families of rules, from axioms

Which axioms leave a soft rule with penalties for a decline of long-term power or of steerability?

* **Main theorem** [`Constrained.severalForm_iff_unique`](SafeAgents/Rules/SeveralFormIff.lean#L267): The axioms hold exactly for the rules of the form, each with exactly one choice of its numbers.
* [`bestClass_iff`](Trial/Rules/VersionsLuceForm.lean#L317): Luce's theorem without the demand that every action keeps a chance: with at least three actions, the rules that read neither names nor places and obey the choice axiom are exactly those that use only the best class of data present, with Luce weights inside it.
* [`shareForm_iff`](Trial/Rules/VersionsCopiesForm.lean#L220): The rules in which copies share one probability, with at least three actions.
* [`Constrained.signForm_iff_unique`](Trial/Rules/VersionsSigns.lean#L293): With continuity in the place of ‘better in everything is at least as probable’ all real numbers remain, for at least three actions and finitely many constraints.
* **Read first**: `ConstrainedFamily` (what is read at one state), `SeveralForm` (several constraints at once), `SeveralFormIff` (the theorem); `PlayBounds` goes from one choice to a whole play.
* Notes: [`constrained-rules`](notes/constrained-rules.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (3) | [`Rules/ConstrainedFamily`](SafeAgents/Rules/ConstrainedFamily.lean) | Rules constrained by long-term power: the family, and what is read at one state |
| R (2) | [`Rules/PlayBounds`](SafeAgents/Rules/PlayBounds.lean) | From one choice to a whole play |
| R (6) | [`Rules/SeveralForm`](SafeAgents/Rules/SeveralForm.lean) | Several constraints at once: the form of the rule |
| P | [`Rules/ConstrainedAxioms`](SafeAgents/Rules/ConstrainedAxioms.lean) | Candidate axioms on rules constrained by long-term power |
| P | [`Rules/ConstrainedFacts`](SafeAgents/Rules/ConstrainedFacts.lean) | Facts about the family of rules constrained by long-term power |
| P | [`Rules/ConstrainedForm`](SafeAgents/Rules/ConstrainedForm.lean) | The exponential form with a separate shortfall term, at a given reference |
| P | [`Rules/ConstrainedGuarantee`](SafeAgents/Rules/ConstrainedGuarantee.lean) | What the constrained rule guarantees for long-term power, at one state |
| P | [`Rules/FixedPoint`](SafeAgents/Rules/FixedPoint.lean) | Fixed points of rules on menus |
| P | [`Rules/LinearOn`](SafeAgents/Rules/LinearOn.lean) | Linear systems on a finite set of situations |
| P | [`Rules/SeveralFormIff`](SafeAgents/Rules/SeveralFormIff.lean) | Several constraints at once: converse, unique numbers, independence |
| P | [`Rules/SeveralGuarantee`](SafeAgents/Rules/SeveralGuarantee.lean) | Several constraints: how much the rule can lose at one choice |
| version | [`Rules/SeveralExact`](SafeAgents/Rules/SeveralExact.lean) | Several constraints, some of which ask for a level and not for more: converse, unique numbers (some levels are to be met and not exceeded) |
| version | [`Rules/SeveralVersions`](SafeAgents/Rules/SeveralVersions.lean) | Several constraints near the critical level: what excludes what, and two versions (also: three axioms exclude each other, any two are possible) |
| verdicts | [`Rules/SeveralMargin`](SafeAgents/Rules/SeveralMargin.lean) | Several constraints: how their weights may depend on the margin above the critical level (for each axiom the exact condition on the weights) |
| needed | [`Rules/ConstrainedFormIndep`](SafeAgents/Rules/ConstrainedFormIndep.lean) | The characterisation of the form as an equivalence, and which axioms it needs (also the characterisation as an equivalence; one constraint, several: SeveralFormIff) |
| tools | [`Rules/ConstrainedNumbers`](SafeAgents/Rules/ConstrainedNumbers.lean) | Weight, penalty and net score at high and at low references |
|  | [`Rules/ConstrainedFormNames`](SafeAgents/Rules/ConstrainedFormNames.lean) | That names do not matter follows from the other axioms of the form |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/SeveralOrderForm`](Trial/Rules/SeveralOrderForm.lean) | The rule whose penalty stays finite near the critical level, characterised (also: none of the three axioms follows from the others) |
| version | [`Rules/SeveralPlay`](Trial/Rules/SeveralPlay.lean) | Several constraints over a whole play (what the rule with several constraints guarantees over a play) |
| version | [`Rules/VersionsCopies`](Trial/Rules/VersionsCopies.lean) | A copy of an action takes nothing from the others (a copy of an action takes nothing from the others; what this excludes) |
| version | [`Rules/VersionsCopiesForm`](Trial/Rules/VersionsCopiesForm.lean) | Which rules let copies share one probability (its characterisation) |
| version | [`Rules/VersionsCopiesShare`](Trial/Rules/VersionsCopiesShare.lean) | The rule in which copies share one probability (the rule in which copies share one probability) |
| version | [`Rules/VersionsLuce`](Trial/Rules/VersionsLuce.lean) | Rules that may leave an action out: the best class present, with weights inside it (Luce's axioms without "every action keeps a chance": definitions) |
| version | [`Rules/VersionsLuceForm`](Trial/Rules/VersionsLuceForm.lean) | Luce's theorem without the demand that every action keeps a chance (the same: exactly the rules that use the best class present) |
| version | [`Rules/VersionsSigns`](Trial/Rules/VersionsSigns.lean) | Continuity in the place of ‘better in everything is at least as probable’ (numbers of any sign in the rule with several limits) |
| version | [`Rules/VersionsSignsStrict`](Trial/Rules/VersionsSignsStrict.lean) | Strictly better, strictly more probable (three strict forms of "better in everything") |
| verdicts | [`Rules/SeveralOrder`](Trial/Rules/SeveralOrder.lean) | Rules for which only the share of the margin that an action leaves counts (for each axiom the exact condition; the characterisation is in SeveralOrderForm) |
| needed | [`Rules/ConstrainedPriority`](Trial/Rules/ConstrainedPriority.lean) | Strict priority of long-term power, continuity, and assistance (priority in three strengths, and which of them exclude continuity) |
| needed | [`Rules/ConstrainedShape`](Trial/Rules/ConstrainedShape.lean) | Fourteen axioms on rules constrained by long-term power do not force the exponential form (a claim fails: a rule with d + d² in place of the shortfall d meets the axioms too) |
| needed | [`Rules/SeveralPriority`](Trial/Rules/SeveralPriority.lean) | Several constraints: one strictly before another (strict priority, continuity and an effect of the second constraint exclude each other) |
| needed | [`Rules/SeveralRepeat`](Trial/Rules/SeveralRepeat.lean) | No protection for ever without a memory (the condition in SeveralPlay for protection for ever cannot simply be dropped) |
| example | [`Rules/VersionsSignsNames`](Trial/Rules/VersionsSignsNames.lean) | A factor for each action (without equal chances for equal data the names may count) |
| example | [`Rules/VersionsThreshold`](Trial/Rules/VersionsThreshold.lean) | Rules with a threshold leave actions out, and they obey the choice axiom (the rule with a threshold as one case) |

### What long-term power is compared with

A decline from which level: the present one, the one at the start, the greatest that some action leaves?

* [`Constrained.step_iff`](Trial/Rules/RefAxiomsTime.lean#L120): Theorem (carried references without a unit).
* [`Constrained.present_iff`](Trial/Rules/RefAxiomsTime.lean#L287): The present level: a carried reference is never below and never above the present level exactly if it is, after any steps, the last level.
* **Read first**: `ReferenceVersions` and `RefAxioms` state versions and axioms; `ReferenceRound` and `ReferenceWhole` use them in one round and in a whole model. `ConstrainedVerdicts…` say which axioms each version of the reference meets; `ConstrainedExist`, `ConstrainedDoor`, `ConstrainedExclusion` and `ConstrainedContinuity` treat the robot’s own long-term power as the reference.
* Notes: [`constrained-rules`](notes/constrained-rules.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (3) | [`Rules/ReferenceRound`](SafeAgents/Rules/ReferenceRound.lean) | The choice at a state of a Round model |
| R (1) | [`Rules/ReferenceWhole`](SafeAgents/Rules/ReferenceWhole.lean) | Rules at one state, followed in a whole model |
| P | [`Rules/ReferenceDecline`](SafeAgents/Rules/ReferenceDecline.lean) | The expected decline of long-term power over a whole play |
| P | [`Rules/ReferenceRoundLocal`](SafeAgents/Rules/ReferenceRoundLocal.lean) | The metric at later states does not read the choice at a state |
| P | [`Rules/ReferenceVersions`](SafeAgents/Rules/ReferenceVersions.lean) | Versions of the reference of a rule constrained by long-term power |
| P | [`Rules/ReferenceWholeInduction`](SafeAgents/Rules/ReferenceWholeInduction.lean) | Backward induction for a rule at one state |
| P | [`Rules/ReferenceWholeLP`](SafeAgents/Rules/ReferenceWholeLP.lean) | The paper's metric in whole models |
| version | [`Rules/ConstrainedExist`](SafeAgents/Rules/ConstrainedExist.lean) | The rule whose reference is its own long-term power: a solution exists (also: with a hard constraint there may be no solution) |
| version | [`Rules/ReferenceStart`](SafeAgents/Rules/ReferenceStart.lean) | Versions of the reference that read the long-term power at the start state (two versions: the start value as the reference, or as the scale of the penalty) |
| version | [`Rules/ReferenceWholeVersions`](SafeAgents/Rules/ReferenceWholeVersions.lean) | The versions of the reference in whole models (existence for all versions, uniqueness for six) |
| verdicts | [`Rules/ConstrainedVerdictsFamily`](SafeAgents/Rules/ConstrainedVerdictsFamily.lean) | Verdicts that hold for every version of the reference |
| verdicts | [`Rules/ConstrainedVerdictsYes`](SafeAgents/Rules/ConstrainedVerdictsYes.lean) | Which axioms each version of the reference meets (its header has the table of all verdicts) |
| needed | [`Rules/ConstrainedExclusion`](SafeAgents/Rules/ConstrainedExclusion.lean) | No reference is both the true long-term power and independent of the robot's choice (axioms that exclude each other) |
| example | [`Rules/ConstrainedDoor`](SafeAgents/Rules/ConstrainedDoor.lean) | An example at a door: the rule that refers to its own long-term power has three solutions (worked numbers: three solutions, so this rule is not determined there) |
| tools | [`Rules/ReferenceFacts`](SafeAgents/Rules/ReferenceFacts.lean) | Lemmas on the versions of the reference: names, common shifts, continuity |
| tools | [`Rules/ReferenceWholeCont`](SafeAgents/Rules/ReferenceWholeCont.lean) | Long-term power depends continuously on the whole behaviour |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/RefAxiomsDecline`](Trial/Rules/RefAxiomsDecline.lean) | The total decline with any reference (for every reference; ReferenceDecline has the own version and the soft maximum) |
| version | [`Rules/RefAxiomsGroups`](Trial/Rules/RefAxiomsGroups.lean) | The soft mean as a reference, characterised by groups that keep their size |
| version | [`Rules/RefAxiomsImagined`](Trial/Rules/RefAxiomsImagined.lean) | The present level under a choice for long-term power alone, characterised as a reference |
| version | [`Rules/RefAxiomsLevel`](Trial/Rules/RefAxiomsLevel.lean) | The level that was set earlier, characterised as a reference |
| version | [`Rules/RefAxiomsOwn`](Trial/Rules/RefAxiomsOwn.lean) | The own versions of the reference, characterised (the greatest and the least solution of "reference = present level that results") |
| version | [`Rules/RefAxiomsTime`](Trial/Rules/RefAxiomsTime.lean) | References that are carried over time, and the start value (also characterises the present level, the highest and the lowest level so far) |
| version | [`Rules/RefAxiomsTwoSteps`](Trial/Rules/RefAxiomsTwoSteps.lean) | The soft maximum as a reference, characterised by a choice in two steps |
| version | [`Rules/ReferenceStartExist`](Trial/Rules/ReferenceStartExist.lean) | The versions that read the start state have a solution: one equation for one number (for both versions of ReferenceStart) |
| verdicts | [`Rules/ConstrainedDecline`](Trial/Rules/ConstrainedDecline.lean) | Two more axioms on the constrained rule: lost levels and expected declines |
| verdicts | [`Rules/ConstrainedVerdictsNo`](Trial/Rules/ConstrainedVerdictsNo.lean) | Which axioms each version of the reference fails |
| verdicts | [`Rules/ConstrainedVerdictsNoFun`](Trial/Rules/ConstrainedVerdictsNoFun.lean) | Which axioms the references that are given by a function fail |
| verdicts | [`Rules/RefAxiomsFollow`](Trial/Rules/RefAxiomsFollow.lean) | Axioms that fail for every reference that is the present level under some choice (for a whole class: power only and every true reference belong to it) |
| verdicts | [`Rules/RefAxiomsSeparate`](Trial/Rules/RefAxiomsSeparate.lean) | References for two separate choices made at once: which ones add up (states a further axiom, (R26), and says which references meet it) |
| verdicts | [`Rules/RefAxiomsVerdicts`](Trial/Rules/RefAxiomsVerdicts.lean) | Verdicts on references: soft maximum, soft mean, the level set earlier |
| verdicts | [`Rules/RefAxiomsVerdictsOwn`](Trial/Rules/RefAxiomsVerdictsOwn.lean) | Verdicts on references: the own versions and power only |
| verdicts | [`Rules/ReferenceStartVerdicts`](Trial/Rules/ReferenceStartVerdicts.lean) | Verdicts on the start version of the reference in whole models ((K2) to (K5) fail on whole models) |
| needed | [`Rules/ConstrainedContinuity`](Trial/Rules/ConstrainedContinuity.lean) | If the reference is people's true long-term power, the rule cannot be continuous (two axioms exclude each other) |
| needed | [`Rules/RefAxiomsExclusion`](Trial/Rules/RefAxiomsExclusion.lean) | Which axioms on a reference exclude each other |
| needed | [`Rules/RefAxiomsGateStays`](Trial/Rules/RefAxiomsGateStays.lean) | The bound on the total decline needs a term for how low the reference lies: an example (a term in the bound of RefAxiomsDecline cannot be left out) |
| needed | [`Rules/RefAxiomsGroupsIndep`](Trial/Rules/RefAxiomsGroupsIndep.lean) | The axioms of the soft mean are independent of each other |
| needed | [`Rules/RefAxiomsIndep`](Trial/Rules/RefAxiomsIndep.lean) | The axioms for the own versions and for power only: which are needed |
| needed | [`Rules/RefAxiomsSeparateMore`](Trial/Rules/RefAxiomsSeparateMore.lean) | More references for which separate choices add up ((R26) with (R1) to (R5′) does not single out the soft means) |
| needed | [`Rules/RefAxiomsTwoStepsIndep`](Trial/Rules/RefAxiomsTwoStepsIndep.lean) | The two-step axioms are independent of each other: four examples (RefAxiomsWild joins these four examples with two more) |
| needed | [`Rules/RefAxiomsWild`](Trial/Rules/RefAxiomsWild.lean) | The axioms that characterise the soft maximum as a reference are independent of each other (for the soft maximum as a reference (RefAxiomsTwoSteps)) |
| needed | [`Rules/ReferenceRoundDoorThree`](Trial/Rules/ReferenceRoundDoorThree.lean) | A reference that is the level that results can have three values, in a model in rounds (the version `own` does not determine the behaviour, in a model with the paper's metric) |
| needed | [`Rules/ReferenceStartDoor`](Trial/Rules/ReferenceStartDoor.lean) | The versions in the whole model of the door (the start version does not determine the behaviour: at least three solutions) |
| example | [`Rules/RefAxiomsGate`](Trial/Rules/RefAxiomsGate.lean) | Example model: the robot leaves 1, 3 or 4 places open, with the paper's metric (the model that RefAxiomsGateStays uses) |
| example | [`Rules/ReferenceRoundDoor`](Trial/Rules/ReferenceRoundDoor.lean) | The door as a model of the Round domain (the model that ReferenceRoundDoorThree uses) |
| tools | [`Rules/ConstrainedCounter`](Trial/Rules/ConstrainedCounter.lean) | Counterexamples for rules constrained by long-term power, on two and three actions (the choice points behind the verdicts in ConstrainedVerdictsNo) |
| tools | [`Rules/RefAxioms`](Trial/Rules/RefAxioms.lean) | Axioms on the reference of a rule constrained by long-term power (states the axioms (R1) to (R20) on references; the files RefAxioms… build on them) |
| tools | [`Rules/RefAxiomsForm`](Trial/Rules/RefAxiomsForm.lean) | Means of several levels that shift with them: the form (real numbers only; used for the soft mean as a reference) |
| tools | [`Rules/RefAxiomsJoin`](Trial/Rules/RefAxiomsJoin.lean) | Joining two levels: soft maximum, maximum, and their mirror images (the real-number core of the proof in RefAxiomsTwoSteps) |
| tools | [`Rules/RefAxiomsMap`](Trial/Rules/RefAxiomsMap.lean) | References that read levels only, as functions of the menu and the levels |
| tools | [`Rules/RefAxiomsOneMenu`](Trial/Rules/RefAxiomsOneMenu.lean) | Groups that keep their size: the reference on one menu (second part of the proof in RefAxiomsGroups) |
| tools | [`Rules/RefAxiomsSoftMax`](Trial/Rules/RefAxiomsSoftMax.lean) | The soft maximum, the best and the worst action meet the two-step axioms (first part of the proof in RefAxiomsTwoSteps) |
| tools | [`Rules/RefAxiomsSoftMean`](Trial/Rules/RefAxiomsSoftMean.lean) | The soft mean and the plain mean as references (first part of the proof in RefAxiomsGroups; defines the soft mean for every sharpness) |
| tools | [`Rules/ReferenceIdle`](Trial/Rules/ReferenceIdle.lean) | States at which the robot's action has no effect |

### Own-reference fixed points and their homotopies

Where is the robot's own long-term power a fixed point of its choice, and how does that fixed point move with the strength and the parameters?

* **Read first**: The stock chain instance and its own-reference fixed point (`StockOwn*`, `StockChain`), the constrained family `Par` files, the steerability switch files (`Switch*`), the candidate policy files (`FunctionalRules`, `SoftmaxHomotopy`, `Round*`, `CandidatePolicyHomotopy`), and the abstract selection and completed-graph tools (`AbstractFixedPointSelection`, `ParameterHomotopyEngine`).
* Notes: [`own-reference-homotopy`](notes/own-reference-homotopy.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
|  | [`Power/OwnReference/AbstractFixedPointSelection`](Trial/Power/OwnReference/AbstractFixedPointSelection.lean) | Continuous selections of unique fixed points |
|  | [`Power/OwnReference/AggregationComparativeStatics`](Trial/Power/OwnReference/AggregationComparativeStatics.lean) | Comparative statics for scalar own-reference aggregations |
|  | [`Power/OwnReference/AggregationDominance`](Trial/Power/OwnReference/AggregationDominance.lean) | Dominated overseers collapse the max and min aggregations |
|  | [`Power/OwnReference/AggregationSigmoidSumLaws`](Trial/Power/OwnReference/AggregationSigmoidSumLaws.lean) |  |
|  | [`Power/OwnReference/AntitoneParameterProjection`](Trial/Power/OwnReference/AntitoneParameterProjection.lean) | Projection of an antitone-parameter zero set |
|  | [`Power/OwnReference/AnyAggregationBranch`](Trial/Power/OwnReference/AnyAggregationBranch.lean) | Connected own-reference branch for the "one is enough" aggregation |
|  | [`Power/OwnReference/AnyAggregationContinuity`](Trial/Power/OwnReference/AnyAggregationContinuity.lean) | One-sided continuity of extreme own-reference fixed points |
|  | [`Power/OwnReference/AnyAggregationExtrema`](Trial/Power/OwnReference/AnyAggregationExtrema.lean) | Extremal fixed points for the "one is enough" aggregation |
|  | [`Power/OwnReference/AnyAggregationFibres`](Trial/Power/OwnReference/AnyAggregationFibres.lean) | Fibre classification for the "one is enough" own-reference equation |
|  | [`Power/OwnReference/CandidatePolicyHomotopy`](Trial/Power/OwnReference/CandidatePolicyHomotopy.lean) | Connected strength graphs of candidate policies |
|  | [`Power/OwnReference/CompactExhaustion`](Trial/Power/OwnReference/CompactExhaustion.lean) | Compact exhaustion of connected fixed-point components |
|  | [`Power/OwnReference/CrossTupleFixedPointEnvelopeInter`](Trial/Power/OwnReference/CrossTupleFixedPointEnvelopeInter.lean) | Refined cross-tuple trapping intervals |
|  | [`Power/OwnReference/DualAggregation`](Trial/Power/OwnReference/DualAggregation.lean) | The min-of-two-affines dual of the "one is enough" aggregation |
|  | [`Power/OwnReference/DualAggregationBranches`](Trial/Power/OwnReference/DualAggregationBranches.lean) | Fibres and connected branches for the min-of-two-affines dual |
|  | [`Power/OwnReference/DualAggregationContinuity`](Trial/Power/OwnReference/DualAggregationContinuity.lean) | One-sided continuity of extreme fixed points for the dual aggregation |
|  | [`Power/OwnReference/EightyOneHundredNineteenthsBridge`](Trial/Power/OwnReference/EightyOneHundredNineteenthsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `80/119` |
|  | [`Power/OwnReference/ExplicitBoundaryLossRatioSharpness`](Trial/Power/OwnReference/ExplicitBoundaryLossRatioSharpness.lean) | An explicit asymptotic sharpness witness on the loss-ratio boundary |
|  | [`Power/OwnReference/ExplicitLossRatioSharpnessOneThird`](Trial/Power/OwnReference/ExplicitLossRatioSharpnessOneThird.lean) | An explicit asymptotic sharpness witness in the strict `c < S` regime |
|  | [`Power/OwnReference/ExplicitLossRatioSharpnessOneThirdThirteenTwentyFourths`](Trial/Power/OwnReference/ExplicitLossRatioSharpnessOneThirdThirteenTwentyFourths.lean) | A rational sharpness witness at `S = 1/3`, `c = 13/24` |
|  | [`Power/OwnReference/ExplicitLossRatioTightness`](Trial/Power/OwnReference/ExplicitLossRatioTightness.lean) | Explicit tightness witnesses in the limiting loss-ratio regime |
|  | [`Power/OwnReference/ExplicitParameterNonUnitTuples`](Trial/Power/OwnReference/ExplicitParameterNonUnitTuples.lean) | Explicit rational own-reference slices with non-unit exponents |
|  | [`Power/OwnReference/ExplicitStockLossRatioSharpnessTwoThree`](Trial/Power/OwnReference/ExplicitStockLossRatioSharpnessTwoThree.lean) | An actual stock-slice sharpness witness at `γh = 2`, `ζ = η = 3` |
|  | [`Power/OwnReference/FifteenFortySeventhsBridge`](Trial/Power/OwnReference/FifteenFortySeventhsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `15/47` |
|  | [`Power/OwnReference/FiveFortyFirstsBridge`](Trial/Power/OwnReference/FiveFortyFirstsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `5/41` |
|  | [`Power/OwnReference/FoldEqualityRefinements`](Trial/Power/OwnReference/FoldEqualityRefinements.lean) | Equality and sign refinements for the own-reference fold normal form |
|  | [`Power/OwnReference/FoldMobiusConjugacy`](Trial/Power/OwnReference/FoldMobiusConjugacy.lean) | Complementary conjugacy and scaling laws for the fold argument maps |
|  | [`Power/OwnReference/FoldMobiusCrossRatio`](Trial/Power/OwnReference/FoldMobiusCrossRatio.lean) | Cross-ratio conjugacy, reciprocal-parameter duality and exact iterates of the fold-threshold argument maps |
|  | [`Power/OwnReference/FoldMobiusElevenOneHundredFiftySixths`](Trial/Power/OwnReference/FoldMobiusElevenOneHundredFiftySixths.lean) | Exact fold-Möbius iterates at `L = 11/156` |
|  | [`Power/OwnReference/FoldMobiusExactIterates`](Trial/Power/OwnReference/FoldMobiusExactIterates.lean) | Exact iterates of two rational fold argument maps |
|  | [`Power/OwnReference/FoldMobiusFifteenEightyEighthsFiveTwelfths`](Trial/Power/OwnReference/FoldMobiusFifteenEightyEighthsFiveTwelfths.lean) | Exact iterates of the fold argument maps at fresh rational parameters |
|  | [`Power/OwnReference/FoldMobiusFiveFortySecondsSixFiftyFifths`](Trial/Power/OwnReference/FoldMobiusFiveFortySecondsSixFiftyFifths.lean) | Exact iterates of the fold argument maps at `L = 5/42` and `L = 6/55` |
|  | [`Power/OwnReference/FoldMobiusFiveSixtySixths`](Trial/Power/OwnReference/FoldMobiusFiveSixtySixths.lean) | Exact iterates of the fold argument map at `L = 5/66` |
|  | [`Power/OwnReference/FoldMobiusFourteenNinetyNinths`](Trial/Power/OwnReference/FoldMobiusFourteenNinetyNinths.lean) | Exact fold-Möbius iterates at `L = 14/99` |
|  | [`Power/OwnReference/FoldMobiusFreshRationalExtras`](Trial/Power/OwnReference/FoldMobiusFreshRationalExtras.lean) | Further exact iterates of the fold argument maps |
|  | [`Power/OwnReference/FoldMobiusFreshRationalIterates`](Trial/Power/OwnReference/FoldMobiusFreshRationalIterates.lean) | Exact iterates of the fold argument maps at fresh rational parameters |
|  | [`Power/OwnReference/FoldMobiusLoci`](Trial/Power/OwnReference/FoldMobiusLoci.lean) | Composition, inversion and fixed-point loci of the fold-threshold argument maps |
|  | [`Power/OwnReference/FoldMobiusNineOneHundredTenthsNineFiftySixths`](Trial/Power/OwnReference/FoldMobiusNineOneHundredTenthsNineFiftySixths.lean) | Exact fold-Möbius iterates at `L = 9/110` and `L = 9/56` |
|  | [`Power/OwnReference/FoldMobiusSevenSeventySecondsEighteenThirtyFifths`](Trial/Power/OwnReference/FoldMobiusSevenSeventySecondsEighteenThirtyFifths.lean) | Exact iterates of the fold argument maps at `L = 7/72` and `L = 18/35` |
|  | [`Power/OwnReference/FoldMobiusSixNinetyFirsts`](Trial/Power/OwnReference/FoldMobiusSixNinetyFirsts.lean) | Exact fold-Möbius iterates at `L = 6/91` |
|  | [`Power/OwnReference/FoldMobiusSixThirtyFifthsFourTwentyFirsts`](Trial/Power/OwnReference/FoldMobiusSixThirtyFifthsFourTwentyFirsts.lean) | Fresh exact iterates of the fold argument maps at `L = 6/35` and `L = 4/21` |
|  | [`Power/OwnReference/FoldMobiusSixThirtyFifthsIterates`](Trial/Power/OwnReference/FoldMobiusSixThirtyFifthsIterates.lean) | Exact iterates of the upper fold argument map at `L = 6/35` |
|  | [`Power/OwnReference/FoldMobiusTenSixtyThirdsSixth`](Trial/Power/OwnReference/FoldMobiusTenSixtyThirdsSixth.lean) | Exact iterates of the upper fold argument map at `L = 10/63` |
|  | [`Power/OwnReference/FoldMobiusThirteenTwoHundredTenths`](Trial/Power/OwnReference/FoldMobiusThirteenTwoHundredTenths.lean) | Exact fold-Möbius iterates at `L = 13/210` |
|  | [`Power/OwnReference/FoldMobiusThreeTwentyEighthsThreeTenths`](Trial/Power/OwnReference/FoldMobiusThreeTwentyEighthsThreeTenths.lean) | Exact iterates of the fold argument maps at `L = 3/28` and `L = 3/10` |
|  | [`Power/OwnReference/FoldMobiusThreeTwentyEighthsTwoThirds`](Trial/Power/OwnReference/FoldMobiusThreeTwentyEighthsTwoThirds.lean) | Exact iterates of the upper fold argument map at `L = 3/28` |
|  | [`Power/OwnReference/FoldMobiusTwelveSeventySeventhsFourteenFifteenths`](Trial/Power/OwnReference/FoldMobiusTwelveSeventySeventhsFourteenFifteenths.lean) | Exact iterates of the fold argument maps at fresh rational parameters |
|  | [`Power/OwnReference/FoldMobiusTwoFifteenthsIterates`](Trial/Power/OwnReference/FoldMobiusTwoFifteenthsIterates.lean) | Exact iterates of the upper fold argument map at `L = 2/15` |
|  | [`Power/OwnReference/FoldNormalForm`](Trial/Power/OwnReference/FoldNormalForm.lean) | Local normal form of the own-reference fold quadratic |
|  | [`Power/OwnReference/FoldSensitivityDerivativeBounds`](Trial/Power/OwnReference/FoldSensitivityDerivativeBounds.lean) | Derivative bounds for the fold-threshold characterisation |
|  | [`Power/OwnReference/FoldThresholdGapBounds`](Trial/Power/OwnReference/FoldThresholdGapBounds.lean) | Quantitative gap comparison for the two fold thresholds |
|  | [`Power/OwnReference/FoldThresholdGapPeakAudit`](Trial/Power/OwnReference/FoldThresholdGapPeakAudit.lean) | Peak laws and a rational counterexample for the fold-threshold separation |
|  | [`Power/OwnReference/FoldThresholdGapThreePeakAudit`](Trial/Power/OwnReference/FoldThresholdGapThreePeakAudit.lean) | The fold-threshold gap at the rational peak `γh = 3` |
|  | [`Power/OwnReference/FoldThresholdLipschitzBox`](Trial/Power/OwnReference/FoldThresholdLipschitzBox.lean) | Lipschitz fold-threshold maps on an explicit compact parameter box |
|  | [`Power/OwnReference/FoldThresholdMobiusAlgebra`](Trial/Power/OwnReference/FoldThresholdMobiusAlgebra.lean) | Möbius algebra of the fold-threshold maps |
|  | [`Power/OwnReference/FoldThresholdMobiusComposition`](Trial/Power/OwnReference/FoldThresholdMobiusComposition.lean) | Additional composition and fixed-locus laws for the fold Möbius maps |
|  | [`Power/OwnReference/FoldThresholdQuarter`](Trial/Power/OwnReference/FoldThresholdQuarter.lean) | A rational fold-threshold witness at `γh = 1/4` |
|  | [`Power/OwnReference/FoldThresholdThreeFourteenths`](Trial/Power/OwnReference/FoldThresholdThreeFourteenths.lean) | Exact fold-threshold separation on a rational parameter region |
|  | [`Power/OwnReference/FoldThresholdUniformParameterBox`](Trial/Power/OwnReference/FoldThresholdUniformParameterBox.lean) | Uniform second-order fold bounds on a parameter box |
|  | [`Power/OwnReference/FoldThresholdUniformParameterBoxRates`](Trial/Power/OwnReference/FoldThresholdUniformParameterBoxRates.lean) | Uniform first-order fold-threshold rates on a parameter box |
|  | [`Power/OwnReference/FortyEightSeventyNinthsBridge`](Trial/Power/OwnReference/FortyEightSeventyNinthsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `48/79` |
|  | [`Power/OwnReference/FortyOneHundredFiftyFirstsBridge`](Trial/Power/OwnReference/FortyOneHundredFiftyFirstsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `40/151` |
|  | [`Power/OwnReference/FortySeventyThirdsBridge`](Trial/Power/OwnReference/FortySeventyThirdsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `40/73` |
|  | [`Power/OwnReference/FreshEtaThreeFoldCounterexamples`](Trial/Power/OwnReference/FreshEtaThreeFoldCounterexamples.lean) | Fresh rational fold-threshold counterexamples at `η = 3` |
|  | [`Power/OwnReference/FreshFoldConditionalCounterexamples`](Trial/Power/OwnReference/FreshFoldConditionalCounterexamples.lean) | Fresh conditional laws and rational counterexamples in fold-threshold dynamics |
|  | [`Power/OwnReference/FunctionalRules`](Trial/Power/OwnReference/FunctionalRules.lean) | Homotopy of explicit two-action functional rules |
|  | [`Power/OwnReference/GeneralContinuation`](Trial/Power/OwnReference/GeneralContinuation.lean) | General local continuation and branch regularity |
|  | [`Power/OwnReference/LossRatioEqualityRefinements`](Trial/Power/OwnReference/LossRatioEqualityRefinements.lean) | Equality and strictness refinements for the own-reference loss ratio |
|  | [`Power/OwnReference/LossRatioExplicitSharpness`](Trial/Power/OwnReference/LossRatioExplicitSharpness.lean) | An explicit tightness witness for the exact uniform loss-ratio bound |
|  | [`Power/OwnReference/LossRatioExplicitSharpnessEight`](Trial/Power/OwnReference/LossRatioExplicitSharpnessEight.lean) | An explicit sharp loss-ratio witness in the `γh = 8` unit slice |
|  | [`Power/OwnReference/LossRatioExplicitSharpnessFiveEighths`](Trial/Power/OwnReference/LossRatioExplicitSharpnessFiveEighths.lean) | A finite-attainment sharpness witness for the uniform loss ratio |
|  | [`Power/OwnReference/LossRatioExplicitSharpnessTwoFifths`](Trial/Power/OwnReference/LossRatioExplicitSharpnessTwoFifths.lean) | A rational sharpness witness at `S = 2/5`, `c = 4/5` |
|  | [`Power/OwnReference/LossRatioExplicitSharpnessTwoThirds`](Trial/Power/OwnReference/LossRatioExplicitSharpnessTwoThirds.lean) | Equality refinements and a rational sharpness witness for the loss ratio |
|  | [`Power/OwnReference/MiddleCubicAllOrderStatics`](Trial/Power/OwnReference/MiddleCubicAllOrderStatics.lean) | All-order statics of the middle-cubic critical points |
|  | [`Power/OwnReference/MiddleCubicCriticalGapBounds`](Trial/Power/OwnReference/MiddleCubicCriticalGapBounds.lean) | Quantitative critical-point gap bounds for a monic cubic |
|  | [`Power/OwnReference/MiddleCubicCriticalPointSharpLocation`](Trial/Power/OwnReference/MiddleCubicCriticalPointSharpLocation.lean) | Sharp location of the critical points of a monic cubic |
|  | [`Power/OwnReference/MiddleCubicFourthOrderStatics`](Trial/Power/OwnReference/MiddleCubicFourthOrderStatics.lean) | Fourth-order statics of the middle-cubic critical points |
|  | [`Power/OwnReference/MiddleCubicGapRatioDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioDerivatives.lean) | Derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioEighteenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioEighteenthDerivatives.lean) | Eighteenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioEighthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioEighthDerivatives.lean) | Eighth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioEleventhDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioEleventhDerivatives.lean) | Eleventh-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioFifteenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioFifteenthDerivatives.lean) | Fifteenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioFifthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioFifthDerivatives.lean) | Fifth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioFourteenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioFourteenthDerivatives.lean) | Fourteenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioFourthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioFourthDerivatives.lean) | Fourth-order derivative statics and refined rational convexity intervals for the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioHigherDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioHigherDerivatives.lean) | Higher derivatives and refined convexity of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioMonotonicity`](Trial/Power/OwnReference/MiddleCubicGapRatioMonotonicity.lean) | Monotonicity, invariance and threshold laws for the middle-cubic gap ratio |
|  | [`Power/OwnReference/MiddleCubicGapRatioNineteenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioNineteenthDerivatives.lean) | Nineteenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioNinthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioNinthDerivatives.lean) | Ninth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioRefinements`](Trial/Power/OwnReference/MiddleCubicGapRatioRefinements.lean) | Gap-ratio refinements and fresh rational witnesses for middle-cubic critical points |
|  | [`Power/OwnReference/MiddleCubicGapRatioSeventeenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioSeventeenthDerivatives.lean) | Seventeenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioSeventhDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioSeventhDerivatives.lean) | Seventh-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioSixteenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioSixteenthDerivatives.lean) | Sixteenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioSixthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioSixthDerivatives.lean) | Sixth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioTenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioTenthDerivatives.lean) | Tenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioThirteenthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioThirteenthDerivatives.lean) | Thirteenth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicGapRatioTwelfthDerivatives`](Trial/Power/OwnReference/MiddleCubicGapRatioTwelfthDerivatives.lean) | Twelfth-order derivative statics of the normalized middle-cubic critical gap |
|  | [`Power/OwnReference/MiddleCubicLinearCoefficientStatics`](Trial/Power/OwnReference/MiddleCubicLinearCoefficientStatics.lean) | Ordered-root statics in the linear coefficient |
|  | [`Power/OwnReference/MiddleCubicNearUpperCertificates`](Trial/Power/OwnReference/MiddleCubicNearUpperCertificates.lean) | A rational near-upper sharpness certificate for middle-cubic bounds |
|  | [`Power/OwnReference/MiddleCubicNearUpperFamilyCertificates`](Trial/Power/OwnReference/MiddleCubicNearUpperFamilyCertificates.lean) | A rational family approaching the upper middle-cubic sharpness bounds |
|  | [`Power/OwnReference/MiddleCubicThirdOrderStatics`](Trial/Power/OwnReference/MiddleCubicThirdOrderStatics.lean) | Third-order statics of the middle-cubic critical points |
|  | [`Power/OwnReference/MonotoneParameterProjection`](Trial/Power/OwnReference/MonotoneParameterProjection.lean) | Projection of a monotone-parameter zero set |
|  | [`Power/OwnReference/NineOneHundredThirtySeventhsBridge`](Trial/Power/OwnReference/NineOneHundredThirtySeventhsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `9/137` |
|  | [`Power/OwnReference/NineteenSeventyNinthsBridge`](Trial/Power/OwnReference/NineteenSeventyNinthsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `19/79` |
|  | [`Power/OwnReference/OwnReferenceLowerPlateauExact`](Trial/Power/OwnReference/OwnReferenceLowerPlateauExact.lean) | The exact lower plateau of the own-reference update |
|  | [`Power/OwnReference/OwnReferencePlanBridge`](Trial/Power/OwnReference/OwnReferencePlanBridge.lean) | Bridge from the stock own-reference to the two-rates optimal round plan |
|  | [`Power/OwnReference/OwnReferencePlateauAudit`](Trial/Power/OwnReference/OwnReferencePlateauAudit.lean) | Strict middle-regime dynamics and an explicit rational plateau |
|  | [`Power/OwnReference/OwnReferencePlateauCurvatureAudit`](Trial/Power/OwnReference/OwnReferencePlateauCurvatureAudit.lean) | Curvature counterexamples on the rational own-reference plateau |
|  | [`Power/OwnReference/OwnReferencePlateauExactOnset`](Trial/Power/OwnReference/OwnReferencePlateauExactOnset.lean) | The exact onset of the rational own-reference plateau |
|  | [`Power/OwnReference/OwnReferenceScaleComposition`](Trial/Power/OwnReference/OwnReferenceScaleComposition.lean) | Composition and fold invariance of the own-reference parameter rescaling |
|  | [`Power/OwnReference/ParAggregationBranchConsequences`](Trial/Power/OwnReference/ParAggregationBranchConsequences.lean) | Fixed-point localization and strict extrema for the explicit `Par` branches |
|  | [`Power/OwnReference/ParAggregationCrossClassRegimes`](Trial/Power/OwnReference/ParAggregationCrossClassRegimes.lean) | Cross-class constant regimes at the middle `Par` reference |
|  | [`Power/OwnReference/ParAggregationGlobalRegimes`](Trial/Power/OwnReference/ParAggregationGlobalRegimes.lean) | Global constant regimes under strict endpoint dominance |
|  | [`Power/OwnReference/ParAggregationGlobalSeparation`](Trial/Power/OwnReference/ParAggregationGlobalSeparation.lean) | Strict `Par`-reference separation from the global constant regime |
|  | [`Power/OwnReference/ParAggregationRigidity`](Trial/Power/OwnReference/ParAggregationRigidity.lean) | Totalised aggregation rigidity and remaining `Par` cross-branch comparisons |
|  | [`Power/OwnReference/ParAggregationSigmoidSumLaws`](Trial/Power/OwnReference/ParAggregationSigmoidSumLaws.lean) | Sigmoid-sum laws for totalised aggregations and explicit `Par` laws |
|  | [`Power/OwnReference/ParBranchCollapseRefinements`](Trial/Power/OwnReference/ParBranchCollapseRefinements.lean) | Penalty-branch gaps and uniqueness after aggregation collapse |
|  | [`Power/OwnReference/ParBranchDifferenceRefinements`](Trial/Power/OwnReference/ParBranchDifferenceRefinements.lean) | Exact difference thresholds for the explicit `Par` references |
|  | [`Power/OwnReference/ParBranchOrder`](Trial/Power/OwnReference/ParBranchOrder.lean) | Ordering of the explicit constrained branches and residual zero-strength laws |
|  | [`Power/OwnReference/ParBranchOrderRefinements`](Trial/Power/OwnReference/ParBranchOrderRefinements.lean) | Cross-branch order and symmetry refinements for the explicit `Par` references |
|  | [`Power/OwnReference/ParContinuity`](Trial/Power/OwnReference/ParContinuity.lean) | Continuity of the constrained family `Par` in its numeric parameters |
|  | [`Power/OwnReference/ParCrossBranchFalseLaws`](Trial/Power/OwnReference/ParCrossBranchFalseLaws.lean) | Complementary cross-branch laws for the explicit `Par` references |
|  | [`Power/OwnReference/ParCrossBranchSymmetry`](Trial/Power/OwnReference/ParCrossBranchSymmetry.lean) | Mixed-branch symmetry laws for the explicit `Par` references |
|  | [`Power/OwnReference/ParCrossLawPositiveStrength`](Trial/Power/OwnReference/ParCrossLawPositiveStrength.lean) | Positive-strength cross-law consequences at the middle Par power branch |
|  | [`Power/OwnReference/ParCurvedEighthOrderRates`](Trial/Power/OwnReference/ParCurvedEighthOrderRates.lean) | Eighth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedEleventhOrderRates`](Trial/Power/OwnReference/ParCurvedEleventhOrderRates.lean) | Eleventh-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedFifteenthOrderRates`](Trial/Power/OwnReference/ParCurvedFifteenthOrderRates.lean) | Fifteenth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedFifthOrderDefectRates`](Trial/Power/OwnReference/ParCurvedFifthOrderDefectRates.lean) | Fifth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedFourteenthOrderRates`](Trial/Power/OwnReference/ParCurvedFourteenthOrderRates.lean) | Fourteenth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedFourthOrderDefectRates`](Trial/Power/OwnReference/ParCurvedFourthOrderDefectRates.lean) | Fourth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedNinthOrderRates`](Trial/Power/OwnReference/ParCurvedNinthOrderRates.lean) | Ninth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedSecondOrderDefectRates`](Trial/Power/OwnReference/ParCurvedSecondOrderDefectRates.lean) | Second-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedSeventeenthOrderRates`](Trial/Power/OwnReference/ParCurvedSeventeenthOrderRates.lean) | Seventeenth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedSeventhOrderRates`](Trial/Power/OwnReference/ParCurvedSeventhOrderRates.lean) | Seventh-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedSixteenthOrderRates`](Trial/Power/OwnReference/ParCurvedSixteenthOrderRates.lean) | Sixteenth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedSixthOrderDefectRates`](Trial/Power/OwnReference/ParCurvedSixthOrderDefectRates.lean) | Sixth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedTenthOrderRates`](Trial/Power/OwnReference/ParCurvedTenthOrderRates.lean) | Tenth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedThirdOrderDefectRates`](Trial/Power/OwnReference/ParCurvedThirdOrderDefectRates.lean) | Third-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedThirteenthOrderRates`](Trial/Power/OwnReference/ParCurvedThirteenthOrderRates.lean) | Thirteenth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParCurvedTwelfthOrderRates`](Trial/Power/OwnReference/ParCurvedTwelfthOrderRates.lean) | Twelfth-order defect rates along curved two-action `Par` paths |
|  | [`Power/OwnReference/ParDriftedCurvedRefinements`](Trial/Power/OwnReference/ParDriftedCurvedRefinements.lean) | Drifted and curved two-action `Par` strength paths |
|  | [`Power/OwnReference/ParFiniteComponentBase`](Trial/Power/OwnReference/ParFiniteComponentBase.lean) | A nondegenerate bounded component in an explicit `Par` family |
|  | [`Power/OwnReference/ParFiniteComponentExample`](Trial/Power/OwnReference/ParFiniteComponentExample.lean) | A nondegenerate bounded zero-based component in an explicit `Par` family |
|  | [`Power/OwnReference/ParGeneralOwnCompactness`](Trial/Power/OwnReference/ParGeneralOwnCompactness.lean) | Compact bounded own-reference graphs and the completed `jumpPar` component |
|  | [`Power/OwnReference/ParGeneralOwnHomotopy`](Trial/Power/OwnReference/ParGeneralOwnHomotopy.lean) | General own-reference strength homotopies and a least-branch jump |
|  | [`Power/OwnReference/ParGeneralOwnProjection`](Trial/Power/OwnReference/ParGeneralOwnProjection.lean) | Closed projections for general own-reference graphs |
|  | [`Power/OwnReference/ParGeneralOwnSelection`](Trial/Power/OwnReference/ParGeneralOwnSelection.lean) | Connected branches and selection obstructions for general own-reference graphs |
|  | [`Power/OwnReference/ParHomotopy`](Trial/Power/OwnReference/ParHomotopy.lean) | Homotopy facts for the constrained family `Par` |
|  | [`Power/OwnReference/ParJumpLimits`](Trial/Power/OwnReference/ParJumpLimits.lean) | Large-scale limits in the explicit own-reference jump family |
|  | [`Power/OwnReference/ParLimits`](Trial/Power/OwnReference/ParLimits.lean) | Limits of the constrained family `Par` |
|  | [`Power/OwnReference/ParMiddleOwnBranch`](Trial/Power/OwnReference/ParMiddleOwnBranch.lean) | Further explicit OWN-reference branches for the constrained family |
|  | [`Power/OwnReference/ParMonotonicity`](Trial/Power/OwnReference/ParMonotonicity.lean) | Comparative statics of the constrained family in the reference |
|  | [`Power/OwnReference/ParNegativeLimits`](Trial/Power/OwnReference/ParNegativeLimits.lean) | Negative-infinite-strength limits of finite Boltzmann and constrained laws |
|  | [`Power/OwnReference/ParOwnBranch`](Trial/Power/OwnReference/ParOwnBranch.lean) | Explicit OWN-reference branches for the constrained family |
|  | [`Power/OwnReference/ParOwnLawSumComparison`](Trial/Power/OwnReference/ParOwnLawSumComparison.lean) | Sum comparisons for own-reference laws on the explicit `Par` branches |
|  | [`Power/OwnReference/ParPenalisedLawSumComparison`](Trial/Power/OwnReference/ParPenalisedLawSumComparison.lean) | Further sum comparisons on the explicit `Par` branches |
|  | [`Power/OwnReference/ParPenaltyBranchFineStructure`](Trial/Power/OwnReference/ParPenaltyBranchFineStructure.lean) | Fine structure of the explicit `Par` penalty branches |
|  | [`Power/OwnReference/ParPenaltyBranchStrengthStatics`](Trial/Power/OwnReference/ParPenaltyBranchStrengthStatics.lean) | Strength statics and separation of the explicit `Par` branches |
|  | [`Power/OwnReference/ParPenaltyOwnContinuity`](Trial/Power/OwnReference/ParPenaltyOwnContinuity.lean) | Continuity of finite Boltzmann laws and own references in penalty coefficients |
|  | [`Power/OwnReference/ParPenaltyPowerComparison`](Trial/Power/OwnReference/ParPenaltyPowerComparison.lean) | Finite-strength power-law comparisons on the active-penalty branches |
|  | [`Power/OwnReference/ParPowerLawComparison`](Trial/Power/OwnReference/ParPowerLawComparison.lean) | Finite-strength comparison of the pure-power and constrained laws |
|  | [`Power/OwnReference/ParRayAllOrderRates`](Trial/Power/OwnReference/ParRayAllOrderRates.lean) | All-order asymptotics for the two-action constrained law |
|  | [`Power/OwnReference/ParRayAllOrderRayBounds`](Trial/Power/OwnReference/ParRayAllOrderRayBounds.lean) | All-order exponential asymptotics on two-action constrained strength rays |
|  | [`Power/OwnReference/ParRayCurvedRemainderRates`](Trial/Power/OwnReference/ParRayCurvedRemainderRates.lean) | Curved two-action `Par` remainder rates and all-order drift expansions |
|  | [`Power/OwnReference/ParRayDriftedCurvedPaths`](Trial/Power/OwnReference/ParRayDriftedCurvedPaths.lean) | Drifted and curved two-action `Par` strength paths |
|  | [`Power/OwnReference/ParRayFourthOrderRates`](Trial/Power/OwnReference/ParRayFourthOrderRates.lean) | Fourth-order defect asymptotics on constrained-family strength rays |
|  | [`Power/OwnReference/ParRayLimits`](Trial/Power/OwnReference/ParRayLimits.lean) | Joint strength limits along fixed-ratio rays |
|  | [`Power/OwnReference/ParRayQuantitativeRates`](Trial/Power/OwnReference/ParRayQuantitativeRates.lean) | Quantitative convergence rates along constrained-family strength rays |
|  | [`Power/OwnReference/ParRaySecondOrderRates`](Trial/Power/OwnReference/ParRaySecondOrderRates.lean) | Second-order defect asymptotics on constrained-family strength rays |
|  | [`Power/OwnReference/ParRayThirdOrderRates`](Trial/Power/OwnReference/ParRayThirdOrderRates.lean) | Third-order and all-order asymptotics on constrained-family strength rays |
|  | [`Power/OwnReference/ParRayTwoActionAllOrderRates`](Trial/Power/OwnReference/ParRayTwoActionAllOrderRates.lean) | All-order asymptotics on two-action constrained-family strength rays |
|  | [`Power/OwnReference/ParRayVariableDirectionBounds`](Trial/Power/OwnReference/ParRayVariableDirectionBounds.lean) | Variable-direction Lipschitz bounds on two-action Par rays |
|  | [`Power/OwnReference/ParRayVariableDirectionPaths`](Trial/Power/OwnReference/ParRayVariableDirectionPaths.lean) | Variable-direction and variable-reference asymptotics for two-action `Par` laws |
|  | [`Power/OwnReference/ParReferenceInflection`](Trial/Power/OwnReference/ParReferenceInflection.lean) | Inflection structure of the explicit `Par` reference branches |
|  | [`Power/OwnReference/ParReferenceInflectionMidpoint`](Trial/Power/OwnReference/ParReferenceInflectionMidpoint.lean) | Midpoint Jensen bounds at the explicit `Par` reference inflections |
|  | [`Power/OwnReference/ParScaledOwnBranch`](Trial/Power/OwnReference/ParScaledOwnBranch.lean) | Explicit OWN branches under simultaneous strength scaling |
|  | [`Power/OwnReference/ParScoreSpaceRegularity`](Trial/Power/OwnReference/ParScoreSpaceRegularity.lean) | Variable-direction regularity of two-action constrained laws |
|  | [`Power/OwnReference/ParStrengthOwnContinuity`](Trial/Power/OwnReference/ParStrengthOwnContinuity.lean) | Continuity of own references under independent strength variation |
|  | [`Power/OwnReference/ParStrictFixedPointSeparation`](Trial/Power/OwnReference/ParStrictFixedPointSeparation.lean) | Strict separation of fixed-point fibres at the middle `Par` reference |
|  | [`Power/OwnReference/ParStrictFixedPointSeparationAboveHalf`](Trial/Power/OwnReference/ParStrictFixedPointSeparationAboveHalf.lean) | Strict aggregation separation at every point above one half |
|  | [`Power/OwnReference/ParStrictFixedPointSeparationBelowHalf`](Trial/Power/OwnReference/ParStrictFixedPointSeparationBelowHalf.lean) | Strict aggregation separation at every point below one half |
|  | [`Power/OwnReference/ParThresholdOwnBranch`](Trial/Power/OwnReference/ParThresholdOwnBranch.lean) | OWN-reference homotopies in the threshold and band of the constrained family |
|  | [`Power/OwnReference/ParTotalAggregationCollapse`](Trial/Power/OwnReference/ParTotalAggregationCollapse.lean) | Endpoint-dominance collapse of the totalised aggregation extrema |
|  | [`Power/OwnReference/ParTotalAggregationLocalization`](Trial/Power/OwnReference/ParTotalAggregationLocalization.lean) | Totalised extremum localisation at the explicit `Par` references |
|  | [`Power/OwnReference/ParTotalAggregationOffHalf`](Trial/Power/OwnReference/ParTotalAggregationOffHalf.lean) | Totalised aggregation separation away from one half |
|  | [`Power/OwnReference/ParTotalAggregationSeparation`](Trial/Power/OwnReference/ParTotalAggregationSeparation.lean) | Totalised extremum separation at the middle `Par` reference |
|  | [`Power/OwnReference/ParZeroStrength`](Trial/Power/OwnReference/ParZeroStrength.lean) | Zero-strength fibres of the constrained own-reference equation |
|  | [`Power/OwnReference/ParZeroStrengthBridge`](Trial/Power/OwnReference/ParZeroStrengthBridge.lean) | Exact bridges between the two zero-strength operations |
|  | [`Power/OwnReference/ParameterHomotopyEngine`](Trial/Power/OwnReference/ParameterHomotopyEngine.lean) | Projection and closedness engine for completed monotone graphs |
|  | [`Power/OwnReference/RoundChoiceLimits`](Trial/Power/OwnReference/RoundChoiceLimits.lean) | Reference limits of the reduced two-round stock choice |
|  | [`Power/OwnReference/RoundChoiceStrengthHomotopy`](Trial/Power/OwnReference/RoundChoiceStrengthHomotopy.lean) | Reference and strength homotopies for the reduced two-round choice |
|  | [`Power/OwnReference/RoundSoftStrengthHomotopy`](Trial/Power/OwnReference/RoundSoftStrengthHomotopy.lean) | Strength homotopies of the finite-horizon soft candidate rule |
|  | [`Power/OwnReference/SevenEightySecondsBridge`](Trial/Power/OwnReference/SevenEightySecondsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `7/82` |
|  | [`Power/OwnReference/SeventeenSixtyTwosBridge`](Trial/Power/OwnReference/SeventeenSixtyTwosBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `17/62` |
|  | [`Power/OwnReference/SixteenOneHundredThirdsBridge`](Trial/Power/OwnReference/SixteenOneHundredThirdsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `16/103` |
|  | [`Power/OwnReference/SixtyNineEightySecondsBridge`](Trial/Power/OwnReference/SixtyNineEightySecondsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `69/82` |
|  | [`Power/OwnReference/SmallStrengthEquality`](Trial/Power/OwnReference/SmallStrengthEquality.lean) | Equality cases for the small-strength loss-ratio bounds |
|  | [`Power/OwnReference/SoftmaxHomotopy`](Trial/Power/OwnReference/SoftmaxHomotopy.lean) | Homotopy of a fixed-reference finite softmax rule |
|  | [`Power/OwnReference/StockChain`](Trial/Power/OwnReference/StockChain.lean) | A concrete two-round stock chain for the proposed soft rule |
|  | [`Power/OwnReference/StockOwn`](Trial/Power/OwnReference/StockOwn.lean) |  |
|  | [`Power/OwnReference/StockOwnBasinBoundaries`](Trial/Power/OwnReference/StockOwnBasinBoundaries.lean) | Exact own-reference basin boundaries across parameter tuples |
|  | [`Power/OwnReference/StockOwnBasinComparativeStatics`](Trial/Power/OwnReference/StockOwnBasinComparativeStatics.lean) | Comparative statics of own-reference basins |
|  | [`Power/OwnReference/StockOwnBetaBoundary`](Trial/Power/OwnReference/StockOwnBetaBoundary.lean) | Completion of the large-strength boundary selection statements |
|  | [`Power/OwnReference/StockOwnBetaGeneralProjection`](Trial/Power/OwnReference/StockOwnBetaGeneralProjection.lean) | Projection of the zero-strength component in the strength slice |
|  | [`Power/OwnReference/StockOwnBetaSlice`](Trial/Power/OwnReference/StockOwnBetaSlice.lean) | The small-strength `β` homotopy of the stock own-reference fixed point |
|  | [`Power/OwnReference/StockOwnBetaStatics`](Trial/Power/OwnReference/StockOwnBetaStatics.lean) | Comparative statics in the strength `β` and endpoint structure |
|  | [`Power/OwnReference/StockOwnBoundarySelectionLimits`](Trial/Power/OwnReference/StockOwnBoundarySelectionLimits.lean) | Boundary limits of own-reference maps and fixed-point selections |
|  | [`Power/OwnReference/StockOwnBranchContinuity`](Trial/Power/OwnReference/StockOwnBranchContinuity.lean) | Extreme fixed-point branches on general-strength parameter slices |
|  | [`Power/OwnReference/StockOwnComparativeStatics`](Trial/Power/OwnReference/StockOwnComparativeStatics.lean) | Comparative statics of the own-reference stock map |
|  | [`Power/OwnReference/StockOwnCompletedClosure`](Trial/Power/OwnReference/StockOwnCompletedClosure.lean) | Completed graphs need not lie in the closure of the original graph |
|  | [`Power/OwnReference/StockOwnCompletedConnected`](Trial/Power/OwnReference/StockOwnCompletedConnected.lean) | Connectedness of the completed graph of a monotone function |
|  | [`Power/OwnReference/StockOwnCompletedLimitPoints`](Trial/Power/OwnReference/StockOwnCompletedLimitPoints.lean) | Limit points of the graph and of the fixed-point set at the saddle node |
|  | [`Power/OwnReference/StockOwnConnectedBranch`](Trial/Power/OwnReference/StockOwnConnectedBranch.lean) | The connected fixed-point component through `(0, 1 / 2)` |
|  | [`Power/OwnReference/StockOwnConstants`](Trial/Power/OwnReference/StockOwnConstants.lean) | Closed forms for the stock chain's pure-trajectory losses |
|  | [`Power/OwnReference/StockOwnContinuation`](Trial/Power/OwnReference/StockOwnContinuation.lean) | Local continuation of own-reference fixed points |
|  | [`Power/OwnReference/StockOwnContinuity`](Trial/Power/OwnReference/StockOwnContinuity.lean) | Continuity of the extreme own-reference fixed points |
|  | [`Power/OwnReference/StockOwnContraction`](Trial/Power/OwnReference/StockOwnContraction.lean) | Explicit contraction estimates for the own-reference stock map |
|  | [`Power/OwnReference/StockOwnCrossTupleContraction`](Trial/Power/OwnReference/StockOwnCrossTupleContraction.lean) | Geometric rates for cross-tuple endpoint envelopes |
|  | [`Power/OwnReference/StockOwnCrossTupleDynamics`](Trial/Power/OwnReference/StockOwnCrossTupleDynamics.lean) | Cross-tuple invariant boxes and endpoint orbit comparisons |
|  | [`Power/OwnReference/StockOwnCrossTupleEnvelope`](Trial/Power/OwnReference/StockOwnCrossTupleEnvelope.lean) | Finite-time cross-tuple endpoint envelopes |
|  | [`Power/OwnReference/StockOwnCrossing`](Trial/Power/OwnReference/StockOwnCrossing.lean) | Signs between consecutive own-reference fixed points |
|  | [`Power/OwnReference/StockOwnDisplacementInterlacing`](Trial/Power/OwnReference/StockOwnDisplacementInterlacing.lean) | Displacement signs and derivative roots between own-reference fixed points |
|  | [`Power/OwnReference/StockOwnDynamics`](Trial/Power/OwnReference/StockOwnDynamics.lean) | Dynamics selected by the displacement sign |
|  | [`Power/OwnReference/StockOwnEndpointSelectionLimits`](Trial/Power/OwnReference/StockOwnEndpointSelectionLimits.lean) | Arbitrary fixed-point selections at the explicit parameter endpoints |
|  | [`Power/OwnReference/StockOwnEnvelopeIntervals`](Trial/Power/OwnReference/StockOwnEnvelopeIntervals.lean) | Finite-time endpoint envelopes for the stock own-reference iteration |
|  | [`Power/OwnReference/StockOwnEtaGeneralProjection`](Trial/Power/OwnReference/StockOwnEtaGeneralProjection.lean) | General-strength projection of the zero-`η` component |
|  | [`Power/OwnReference/StockOwnEtaGlobalProjection`](Trial/Power/OwnReference/StockOwnEtaGlobalProjection.lean) | Exhaustion of the full nonnegative `η` slice |
|  | [`Power/OwnReference/StockOwnEtaInfinity`](Trial/Power/OwnReference/StockOwnEtaInfinity.lean) | The large-`η` boundary of the stock own-reference map |
|  | [`Power/OwnReference/StockOwnEtaMultiplicity`](Trial/Power/OwnReference/StockOwnEtaMultiplicity.lean) | General-strength multiplicity on an η-slice |
|  | [`Power/OwnReference/StockOwnEtaPositiveProjection`](Trial/Power/OwnReference/StockOwnEtaPositiveProjection.lean) | Projection of a component in the full positive `η` slice |
|  | [`Power/OwnReference/StockOwnEtaSlice`](Trial/Power/OwnReference/StockOwnEtaSlice.lean) | Small-strength fixed-point branches in the human-stock exponent `η` |
|  | [`Power/OwnReference/StockOwnEtaZetaGeneralBetaCompactness`](Trial/Power/OwnReference/StockOwnEtaZetaGeneralBetaCompactness.lean) | General-strength compactness for the `η` and `ζ` slices |
|  | [`Power/OwnReference/StockOwnEtaZetaSmallStrength`](Trial/Power/OwnReference/StockOwnEtaZetaSmallStrength.lean) | Uniform small-strength uniqueness on `η` and `ζ` parameter rays |
|  | [`Power/OwnReference/StockOwnExactThreshold`](Trial/Power/OwnReference/StockOwnExactThreshold.lean) | The exact uniform loss-ratio bound |
|  | [`Power/OwnReference/StockOwnExplicitCrossTuple`](Trial/Power/OwnReference/StockOwnExplicitCrossTuple.lean) | An explicit zero-gap cross-tuple orbit comparison |
|  | [`Power/OwnReference/StockOwnExplicitParameterCrossTuple`](Trial/Power/OwnReference/StockOwnExplicitParameterCrossTuple.lean) | Explicit cross-parameter dynamics in two unique-half slices |
|  | [`Power/OwnReference/StockOwnFilledGraph`](Trial/Power/OwnReference/StockOwnFilledGraph.lean) | The filled least branch is not contained in the fixed-point graph |
|  | [`Power/OwnReference/StockOwnFixedPointCorrespondence`](Trial/Power/OwnReference/StockOwnFixedPointCorrespondence.lean) | Compact fibres and upper hemicontinuity of fixed-point correspondences |
|  | [`Power/OwnReference/StockOwnFoldCalculus`](Trial/Power/OwnReference/StockOwnFoldCalculus.lean) | Local fold calculus for the stock own-reference equation |
|  | [`Power/OwnReference/StockOwnFoldCharacterisation`](Trial/Power/OwnReference/StockOwnFoldCharacterisation.lean) | Fold characterisation of own-reference fixed points |
|  | [`Power/OwnReference/StockOwnFoldExistence`](Trial/Power/OwnReference/StockOwnFoldExistence.lean) | Explicit roots and existence criteria for own-reference middle folds |
|  | [`Power/OwnReference/StockOwnFoldGammaRPeak`](Trial/Power/OwnReference/StockOwnFoldGammaRPeak.lean) | One-sided monotonicity of the fold thresholds at the loss-ratio peak |
|  | [`Power/OwnReference/StockOwnFoldLowerSensitivity`](Trial/Power/OwnReference/StockOwnFoldLowerSensitivity.lean) | Comparative statics of the lower own-reference fold threshold |
|  | [`Power/OwnReference/StockOwnFoldQuadratic`](Trial/Power/OwnReference/StockOwnFoldQuadratic.lean) | Algebraic consequences of the own-reference fold quadratic |
|  | [`Power/OwnReference/StockOwnFoldResidual`](Trial/Power/OwnReference/StockOwnFoldResidual.lean) | Residual signs at a middle fold and residual-based iteration bounds |
|  | [`Power/OwnReference/StockOwnFoldSensitivity`](Trial/Power/OwnReference/StockOwnFoldSensitivity.lean) | Comparative statics of the own-reference fold-strength threshold |
|  | [`Power/OwnReference/StockOwnFoldThresholdBoundaries`](Trial/Power/OwnReference/StockOwnFoldThresholdBoundaries.lean) | Boundary limits of the explicit own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdBoundaryQuantitative`](Trial/Power/OwnReference/StockOwnFoldThresholdBoundaryQuantitative.lean) | Quantitative estimates for the pure-loss ratio of the fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdBoundaryRates`](Trial/Power/OwnReference/StockOwnFoldThresholdBoundaryRates.lean) | Explicit convergence rates for the own-reference fold-threshold boundaries |
|  | [`Power/OwnReference/StockOwnFoldThresholdContinuity`](Trial/Power/OwnReference/StockOwnFoldThresholdContinuity.lean) | Continuity of the explicit fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdEndpointRates`](Trial/Power/OwnReference/StockOwnFoldThresholdEndpointRates.lean) | Explicit convergence rates for the remaining fold-threshold boundaries |
|  | [`Power/OwnReference/StockOwnFoldThresholdEtaInfinityRates`](Trial/Power/OwnReference/StockOwnFoldThresholdEtaInfinityRates.lean) | Explicit large-`η` rates for the own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdEtaZeroRates`](Trial/Power/OwnReference/StockOwnFoldThresholdEtaZeroRates.lean) | Explicit small-`η` rates for the own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdExplicitNineFourteenths`](Trial/Power/OwnReference/StockOwnFoldThresholdExplicitNineFourteenths.lean) | A rational own-reference fold-threshold instance |
|  | [`Power/OwnReference/StockOwnFoldThresholdGammaRSecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdGammaRSecondOrder.lean) | Second-order fold-threshold expansions at the large-`γr` boundary |
|  | [`Power/OwnReference/StockOwnFoldThresholdGammaRThresholdSecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdGammaRThresholdSecondOrder.lean) | Threshold-level second-order expansions at large `γr` |
|  | [`Power/OwnReference/StockOwnFoldThresholdGammaRZeroSecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdGammaRZeroSecondOrder.lean) | Second-order fold-threshold expansions at the small `γr` boundary |
|  | [`Power/OwnReference/StockOwnFoldThresholdGammahInfinityRates`](Trial/Power/OwnReference/StockOwnFoldThresholdGammahInfinityRates.lean) | Explicit large-`γh` convergence rates for the own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdGammahInfinitySecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdGammahInfinitySecondOrder.lean) | Second-order fold-threshold expansions at large `γh` |
|  | [`Power/OwnReference/StockOwnFoldThresholdGammahZeroSecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdGammahZeroSecondOrder.lean) | Second-order fold-threshold expansions at the small `γh` boundary |
|  | [`Power/OwnReference/StockOwnFoldThresholdJointBoundaries`](Trial/Power/OwnReference/StockOwnFoldThresholdJointBoundaries.lean) | Joint boundary limits of the explicit own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdLogarithmicRates`](Trial/Power/OwnReference/StockOwnFoldThresholdLogarithmicRates.lean) | Logarithmic sharp constants for own-reference boundary rates |
|  | [`Power/OwnReference/StockOwnFoldThresholdQuantitative`](Trial/Power/OwnReference/StockOwnFoldThresholdQuantitative.lean) | Quantitative estimates for the own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdRates`](Trial/Power/OwnReference/StockOwnFoldThresholdRates.lean) | Ratio forms of the own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdSecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdSecondOrder.lean) | Second-order expansions of the own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdSharpenedRates`](Trial/Power/OwnReference/StockOwnFoldThresholdSharpenedRates.lean) | Sharpened explicit rates for the own-reference fold thresholds |
|  | [`Power/OwnReference/StockOwnFoldThresholdUniformBoxHigherOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdUniformBoxHigherOrder.lean) | Higher-order and two-sided uniform bounds on the fold-threshold Mobius maps |
|  | [`Power/OwnReference/StockOwnFoldThresholdUniformBoxSecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdUniformBoxSecondOrder.lean) | Uniform second-order fold-threshold bounds on a ratio box |
|  | [`Power/OwnReference/StockOwnFoldThresholdUniformBoxThirdOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdUniformBoxThirdOrder.lean) | Uniform third-order fold-threshold bounds on a ratio box |
|  | [`Power/OwnReference/StockOwnFoldThresholdZetaInfinitySecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdZetaInfinitySecondOrder.lean) | Threshold-level second-order expansions at large `ζ` |
|  | [`Power/OwnReference/StockOwnFoldThresholdZetaZeroRates`](Trial/Power/OwnReference/StockOwnFoldThresholdZetaZeroRates.lean) | Explicit convergence rates for the fold thresholds at `ζ → 0⁺` |
|  | [`Power/OwnReference/StockOwnFoldThresholdZetaZeroSecondOrder`](Trial/Power/OwnReference/StockOwnFoldThresholdZetaZeroSecondOrder.lean) | Second-order fold-threshold expansions at the small-`ζ` boundary |
|  | [`Power/OwnReference/StockOwnGammaR`](Trial/Power/OwnReference/StockOwnGammaR.lean) | Endpoints and a graph-closure caveat for the own-reference branch in `γr` |
|  | [`Power/OwnReference/StockOwnGammaRBranchContinuity`](Trial/Power/OwnReference/StockOwnGammaRBranchContinuity.lean) | One-sided continuity of the extreme fixed points in `γr` |
|  | [`Power/OwnReference/StockOwnGammaRSmallStrength`](Trial/Power/OwnReference/StockOwnGammaRSmallStrength.lean) | Uniform small-strength uniqueness and a connected branch in the `γr` slice |
|  | [`Power/OwnReference/StockOwnGammaRZeroBoundary`](Trial/Power/OwnReference/StockOwnGammaRZeroBoundary.lean) | The zero-discount boundary of the `γr` slice |
|  | [`Power/OwnReference/StockOwnGammahBranchContinuity`](Trial/Power/OwnReference/StockOwnGammahBranchContinuity.lean) | Extreme fixed-point branches in `γh` at arbitrary strength |
|  | [`Power/OwnReference/StockOwnGammahGeneralBetaCompactness`](Trial/Power/OwnReference/StockOwnGammahGeneralBetaCompactness.lean) | General-strength compactness for the `γh` slice |
|  | [`Power/OwnReference/StockOwnGammahGeneralProjection`](Trial/Power/OwnReference/StockOwnGammahGeneralProjection.lean) | General-strength projection of the zero-`γh` component |
|  | [`Power/OwnReference/StockOwnGammahInfinity`](Trial/Power/OwnReference/StockOwnGammahInfinity.lean) | The large-`γh` boundary of the stock own-reference map |
|  | [`Power/OwnReference/StockOwnGammahSelectionRegularity`](Trial/Power/OwnReference/StockOwnGammahSelectionRegularity.lean) | Regularity of the extreme fixed-point selections in `γh` |
|  | [`Power/OwnReference/StockOwnGammahSlice`](Trial/Power/OwnReference/StockOwnGammahSlice.lean) | Small-strength fixed-point branches in the human-stock parameter |
|  | [`Power/OwnReference/StockOwnGeneralBetaCompactness`](Trial/Power/OwnReference/StockOwnGeneralBetaCompactness.lean) | Compact fixed-point graphs without uniqueness |
|  | [`Power/OwnReference/StockOwnGeneralBetaProjection`](Trial/Power/OwnReference/StockOwnGeneralBetaProjection.lean) | Projection of the initial own-reference component |
|  | [`Power/OwnReference/StockOwnGeneralMultiplicity`](Trial/Power/OwnReference/StockOwnGeneralMultiplicity.lean) | General-strength multiplicity in the middle regime |
|  | [`Power/OwnReference/StockOwnGeneralStrengthSlices`](Trial/Power/OwnReference/StockOwnGeneralStrengthSlices.lean) | General-strength parameter slices in `η`, `ζ` and `γh` |
|  | [`Power/OwnReference/StockOwnGlobalCensus`](Trial/Power/OwnReference/StockOwnGlobalCensus.lean) | Global census of stock own-reference fixed points |
|  | [`Power/OwnReference/StockOwnGlobalDynamics`](Trial/Power/OwnReference/StockOwnGlobalDynamics.lean) | Global basin and periodic-orbit consequences for the stock own-reference map |
|  | [`Power/OwnReference/StockOwnImprovedThreshold`](Trial/Power/OwnReference/StockOwnImprovedThreshold.lean) | A strictly improved uniform loss-ratio threshold when `S < c` |
|  | [`Power/OwnReference/StockOwnIntermediate`](Trial/Power/OwnReference/StockOwnIntermediate.lean) | Fixed points in the intermediate regime of the own-reference stock map |
|  | [`Power/OwnReference/StockOwnIntermediateExample`](Trial/Power/OwnReference/StockOwnIntermediateExample.lean) | Fixed points in the intermediate reference regime |
|  | [`Power/OwnReference/StockOwnIntermediateSharpness`](Trial/Power/OwnReference/StockOwnIntermediateSharpness.lean) | Sharpness calculations for the explicit three-fixed-point example |
|  | [`Power/OwnReference/StockOwnInvariantRegions`](Trial/Power/OwnReference/StockOwnInvariantRegions.lean) | Invariant regions and orbit comparison for the stock own-reference map |
|  | [`Power/OwnReference/StockOwnInvariantTails`](Trial/Power/OwnReference/StockOwnInvariantTails.lean) | Tail invariance for the stock own-reference iteration |
|  | [`Power/OwnReference/StockOwnIterationRates`](Trial/Power/OwnReference/StockOwnIterationRates.lean) | Geometric iteration estimates from an arbitrary initial point |
|  | [`Power/OwnReference/StockOwnJointContinuity`](Trial/Power/OwnReference/StockOwnJointContinuity.lean) | Joint continuity of the stock own-reference map |
|  | [`Power/OwnReference/StockOwnJointSelection`](Trial/Power/OwnReference/StockOwnJointSelection.lean) | Joint unique fixed-point selection for the stock own reference |
|  | [`Power/OwnReference/StockOwnJointSlice`](Trial/Power/OwnReference/StockOwnJointSlice.lean) | Joint parameter slices for the stock own-reference map |
|  | [`Power/OwnReference/StockOwnJumps`](Trial/Power/OwnReference/StockOwnJumps.lean) | One-sided jumps of the extreme own-reference fixed-point branches |
|  | [`Power/OwnReference/StockOwnLargeStrengthRates`](Trial/Power/OwnReference/StockOwnLargeStrengthRates.lean) | Explicit exponential rates at large own-reference strength |
|  | [`Power/OwnReference/StockOwnLimit`](Trial/Power/OwnReference/StockOwnLimit.lean) | The kink difference and the logistic form of the map |
|  | [`Power/OwnReference/StockOwnLocalFoldCalculus`](Trial/Power/OwnReference/StockOwnLocalFoldCalculus.lean) | Local fold calculus for the own-reference fixed points |
|  | [`Power/OwnReference/StockOwnMiddleCubicComparativeStatics`](Trial/Power/OwnReference/StockOwnMiddleCubicComparativeStatics.lean) | Comparative statics of the middle-cubic critical points |
|  | [`Power/OwnReference/StockOwnMiddleCubicDiscriminant`](Trial/Power/OwnReference/StockOwnMiddleCubicDiscriminant.lean) | Discriminant of the middle-regime own-loss cubic |
|  | [`Power/OwnReference/StockOwnMiddleCubicLocalisation`](Trial/Power/OwnReference/StockOwnMiddleCubicLocalisation.lean) | Critical-point localisation of the middle-regime cubic roots |
|  | [`Power/OwnReference/StockOwnMiddleCubicRootComparativeStatics`](Trial/Power/OwnReference/StockOwnMiddleCubicRootComparativeStatics.lean) | Comparative statics of the three roots in the constant term |
|  | [`Power/OwnReference/StockOwnMiddleCubicRootCurvature`](Trial/Power/OwnReference/StockOwnMiddleCubicRootCurvature.lean) | Curvature of ordered monic-cubic roots in the constant term |
|  | [`Power/OwnReference/StockOwnMiddleCubicRootGapStatics`](Trial/Power/OwnReference/StockOwnMiddleCubicRootGapStatics.lean) | Comparative statics and curvature of adjacent middle-cubic root gaps |
|  | [`Power/OwnReference/StockOwnMiddleCubicRootRegimes`](Trial/Power/OwnReference/StockOwnMiddleCubicRootRegimes.lean) | Root regimes of the middle-regime own-loss cubic |
|  | [`Power/OwnReference/StockOwnMiddleCubicRootSecondOrder`](Trial/Power/OwnReference/StockOwnMiddleCubicRootSecondOrder.lean) | Second-order statics of the middle-regime cubic roots in the constant term |
|  | [`Power/OwnReference/StockOwnMiddleCubicSecondOrderStatics`](Trial/Power/OwnReference/StockOwnMiddleCubicSecondOrderStatics.lean) | Second-order statics of the middle-cubic critical points |
|  | [`Power/OwnReference/StockOwnMiddleCubicSeparation`](Trial/Power/OwnReference/StockOwnMiddleCubicSeparation.lean) | Quantitative separation of the middle-regime cubic roots |
|  | [`Power/OwnReference/StockOwnMiddleCubicTotalGapCurvature`](Trial/Power/OwnReference/StockOwnMiddleCubicTotalGapCurvature.lean) | Curvature of the total spread of ordered middle-cubic roots |
|  | [`Power/OwnReference/StockOwnMiddleCubicVieta`](Trial/Power/OwnReference/StockOwnMiddleCubicVieta.lean) | Vieta identities for the middle-regime cubic at strength `2 * log 2` |
|  | [`Power/OwnReference/StockOwnMultiplicity`](Trial/Power/OwnReference/StockOwnMultiplicity.lean) | Multiplicity of stock own-reference fixed points in the middle regime |
|  | [`Power/OwnReference/StockOwnMultiplicityTransitions`](Trial/Power/OwnReference/StockOwnMultiplicityTransitions.lean) | Multiplicity transitions and derivative roots of own-reference fixed points |
|  | [`Power/OwnReference/StockOwnNoDiscount`](Trial/Power/OwnReference/StockOwnNoDiscount.lean) |  |
|  | [`Power/OwnReference/StockOwnOrbitCauchyRates`](Trial/Power/OwnReference/StockOwnOrbitCauchyRates.lean) | Quantitative comparison of own-reference orbits |
|  | [`Power/OwnReference/StockOwnOrder`](Trial/Power/OwnReference/StockOwnOrder.lean) | The own-reference fixed point on the stock: least and greatest solutions |
|  | [`Power/OwnReference/StockOwnParameterEndpoints`](Trial/Power/OwnReference/StockOwnParameterEndpoints.lean) | Explicit endpoints in the remaining stock parameters |
|  | [`Power/OwnReference/StockOwnParameterInfrastructure`](Trial/Power/OwnReference/StockOwnParameterInfrastructure.lean) | Infrastructure for parameter homotopies of the stock own-reference map |
|  | [`Power/OwnReference/StockOwnPositiveStrengthCrossTuple`](Trial/Power/OwnReference/StockOwnPositiveStrengthCrossTuple.lean) | Positive-strength cross-tuple dynamics in the unique-half slice |
|  | [`Power/OwnReference/StockOwnRegularity`](Trial/Power/OwnReference/StockOwnRegularity.lean) |  |
|  | [`Power/OwnReference/StockOwnRemainingDynamics`](Trial/Power/OwnReference/StockOwnRemainingDynamics.lean) | Basins outside the three-fixed-point regime |
|  | [`Power/OwnReference/StockOwnRoot`](Trial/Power/OwnReference/StockOwnRoot.lean) | Reference roots and separation of own-reference fixed-point branches |
|  | [`Power/OwnReference/StockOwnSaddleNode`](Trial/Power/OwnReference/StockOwnSaddleNode.lean) | An exact saddle-node and a discontinuous least own-reference branch |
|  | [`Power/OwnReference/StockOwnScaling`](Trial/Power/OwnReference/StockOwnScaling.lean) | Exact scaling reduction for the stock own-reference equation |
|  | [`Power/OwnReference/StockOwnScalingComponents`](Trial/Power/OwnReference/StockOwnScalingComponents.lean) | Scaling invariance of stock-own parameter slices and components |
|  | [`Power/OwnReference/StockOwnSharpThreshold`](Trial/Power/OwnReference/StockOwnSharpThreshold.lean) | Sharp uniform small-strength threshold in the `γr` slice |
|  | [`Power/OwnReference/StockOwnSimpleBranch`](Trial/Power/OwnReference/StockOwnSimpleBranch.lean) | Simple fixed points and local continuation of the own-reference equation in strength |
|  | [`Power/OwnReference/StockOwnSmallBeta`](Trial/Power/OwnReference/StockOwnSmallBeta.lean) | Small-strength uniqueness for the own-reference stock fixed point |
|  | [`Power/OwnReference/StockOwnSmallBetaNotNecessary`](Trial/Power/OwnReference/StockOwnSmallBetaNotNecessary.lean) | The small-strength uniqueness criteria are not necessary |
|  | [`Power/OwnReference/StockOwnSmallStrengthHomotopy`](Trial/Power/OwnReference/StockOwnSmallStrengthHomotopy.lean) | The small-strength `γr` homotopy of the stock own-reference fixed point |
|  | [`Power/OwnReference/StockOwnSoftComparison`](Trial/Power/OwnReference/StockOwnSoftComparison.lean) | Own-reference fixed points compared with the soft benchmark |
|  | [`Power/OwnReference/StockOwnSoftThreshold`](Trial/Power/OwnReference/StockOwnSoftThreshold.lean) | A concrete strict improvement from the soft loss denominator |
|  | [`Power/OwnReference/StockOwnStrictParameterStatics`](Trial/Power/OwnReference/StockOwnStrictParameterStatics.lean) | Strict comparative statics through the clipped reference gap |
|  | [`Power/OwnReference/StockOwnTotalBoundary`](Trial/Power/OwnReference/StockOwnTotalBoundary.lean) | Boundary regimes and total multiplicity of own-reference fixed points |
|  | [`Power/OwnReference/StockOwnTotalCardinality`](Trial/Power/OwnReference/StockOwnTotalCardinality.lean) | Sharp total multiplicity of general-strength own-reference fixed points |
|  | [`Power/OwnReference/StockOwnTotalMultiplicity`](Trial/Power/OwnReference/StockOwnTotalMultiplicity.lean) | Total multiplicity of general-strength own-reference fixed points |
|  | [`Power/OwnReference/StockOwnTrappingRefinements`](Trial/Power/OwnReference/StockOwnTrappingRefinements.lean) | Refined trapping regions for the stock own-reference iteration |
|  | [`Power/OwnReference/StockOwnUniformBoxDynamics`](Trial/Power/OwnReference/StockOwnUniformBoxDynamics.lean) | Uniform finite-time dynamics on the own-reference parameter box |
|  | [`Power/OwnReference/StockOwnUniformBoxResidual`](Trial/Power/OwnReference/StockOwnUniformBoxResidual.lean) | Uniform observable residual bounds on a contraction box |
|  | [`Power/OwnReference/StockOwnUniformContractionBox`](Trial/Power/OwnReference/StockOwnUniformContractionBox.lean) | Uniform contraction on a parameter box for the own-reference stock map |
|  | [`Power/OwnReference/StockOwnUniformDynamics`](Trial/Power/OwnReference/StockOwnUniformDynamics.lean) | Uniform dynamics in the unique-fixed-point regime |
|  | [`Power/OwnReference/StockOwnUniformThreshold`](Trial/Power/OwnReference/StockOwnUniformThreshold.lean) | The sharp uniform loss-ratio threshold in every regime |
|  | [`Power/OwnReference/StockOwnUniqueCardinality`](Trial/Power/OwnReference/StockOwnUniqueCardinality.lean) | Singleton formulations of own-reference uniqueness |
|  | [`Power/OwnReference/StockOwnZeroStrengthLimit`](Trial/Power/OwnReference/StockOwnZeroStrengthLimit.lean) | Uniform zero-strength limits of own-reference fixed points |
|  | [`Power/OwnReference/StockOwnZetaExhaustion`](Trial/Power/OwnReference/StockOwnZetaExhaustion.lean) | General-strength projection of unbounded `ζ` slices |
|  | [`Power/OwnReference/StockOwnZetaGeneralProjection`](Trial/Power/OwnReference/StockOwnZetaGeneralProjection.lean) | General-strength projection of a compact `ζ` slice |
|  | [`Power/OwnReference/StockOwnZetaInfinity`](Trial/Power/OwnReference/StockOwnZetaInfinity.lean) | The large-`ζ` boundary of the stock own-reference map |
|  | [`Power/OwnReference/StockOwnZetaInfinityFixedPoint`](Trial/Power/OwnReference/StockOwnZetaInfinityFixedPoint.lean) | Fixed-point cluster points at the large-`ζ` boundary |
|  | [`Power/OwnReference/StockOwnZetaSelectionRegularity`](Trial/Power/OwnReference/StockOwnZetaSelectionRegularity.lean) | Regularity of the extreme fixed-point selections in `ζ` |
|  | [`Power/OwnReference/StockOwnZetaSlice`](Trial/Power/OwnReference/StockOwnZetaSlice.lean) | Small-strength fixed-point branches in the stock-chain exponent `ζ` |
|  | [`Power/OwnReference/StockOwnZetaZeroBoundary`](Trial/Power/OwnReference/StockOwnZetaZeroBoundary.lean) | The degenerate right boundary `ζ = 0` of the stock own-reference losses |
|  | [`Power/OwnReference/StrictAggregationDominance`](Trial/Power/OwnReference/StrictAggregationDominance.lean) | Strict separation and uniqueness for dominated aggregations |
|  | [`Power/OwnReference/SwitchAggregations`](Trial/Power/OwnReference/SwitchAggregations.lean) | The scalar fixed-point equation for each aggregation |
|  | [`Power/OwnReference/SwitchAnyAudit`](Trial/Power/OwnReference/SwitchAnyAudit.lean) | Audit of the "one is enough" start capability |
|  | [`Power/OwnReference/SwitchGeneral`](Trial/Power/OwnReference/SwitchGeneral.lean) | The own-reference steerability equation for an arbitrary switch rule |
|  | [`Power/OwnReference/SwitchGeneralStop`](Trial/Power/OwnReference/SwitchGeneralStop.lean) | General stop rules for the two-overseer switch and own-reference steerability |
|  | [`Power/OwnReference/SwitchOwnDynamics`](Trial/Power/OwnReference/SwitchOwnDynamics.lean) | Discrete-time best-response dynamics on the switch |
|  | [`Power/OwnReference/SwitchOwnMirror`](Trial/Power/OwnReference/SwitchOwnMirror.lean) | The reflected fixed-point branch |
|  | [`Power/OwnReference/SwitchOwnTopological`](Trial/Power/OwnReference/SwitchOwnTopological.lean) | Topological fixed-point lemmas for a scalar own-reference rule |
|  | [`Power/OwnReference/SwitchSteerBranch`](Trial/Power/OwnReference/SwitchSteerBranch.lean) |  |
|  | [`Power/OwnReference/SwitchSteerOwn`](Trial/Power/OwnReference/SwitchSteerOwn.lean) | Own-reference steerability on the two-overseer switch |
|  | [`Power/OwnReference/SwitchSteerOwnLimits`](Trial/Power/OwnReference/SwitchSteerOwnLimits.lean) | Infinite-strength limits and floor statics for own-reference steerability |
|  | [`Power/OwnReference/ThirtyFiveSixtyTwosBridge`](Trial/Power/OwnReference/ThirtyFiveSixtyTwosBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `35/62` |
|  | [`Power/OwnReference/ThirtyTwoFortyFirstsBridge`](Trial/Power/OwnReference/ThirtyTwoFortyFirstsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `32/41` |
|  | [`Power/OwnReference/ThreeOneElevenSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneElevenSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 11)` |
|  | [`Power/OwnReference/ThreeOneFiveSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneFiveSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 5)` |
|  | [`Power/OwnReference/ThreeOneFourSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneFourSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 4)` |
|  | [`Power/OwnReference/ThreeOneNineSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneNineSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 9)` |
|  | [`Power/OwnReference/ThreeOneSevenSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneSevenSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 7)` |
|  | [`Power/OwnReference/ThreeOneSixSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneSixSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 6)` |
|  | [`Power/OwnReference/ThreeOneTenSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneTenSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 10)` |
|  | [`Power/OwnReference/ThreeOneTwelveSliceCounterexamples`](Trial/Power/OwnReference/ThreeOneTwelveSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(3, 1, 12)` |
|  | [`Power/OwnReference/TwentyFourSeventeenthsBridge`](Trial/Power/OwnReference/TwentyFourSeventeenthsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `24/17` |
|  | [`Power/OwnReference/TwentyOneSeventyThirdsBridge`](Trial/Power/OwnReference/TwentyOneSeventyThirdsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `21/73` |
|  | [`Power/OwnReference/TwoOneOneSliceCounterexamples`](Trial/Power/OwnReference/TwoOneOneSliceCounterexamples.lean) | Fresh rational fold-threshold counterexamples on the slice `(2, 1, η = 1)` |
|  | [`Power/OwnReference/TwoRatesBridge`](Trial/Power/OwnReference/TwoRatesBridge.lean) | A two-rates bridge for the stock own reference |
|  | [`Power/OwnReference/UniformBoxDecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxDecicThetaCertificates.lean) | A decic-theta uniform box at stock rate one 8192nd |
|  | [`Power/OwnReference/UniformBoxDuodecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxDuodecicThetaCertificates.lean) | A duodecic-theta uniform box at stock rate one 32768th |
|  | [`Power/OwnReference/UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates`](Trial/Power/OwnReference/UniformBoxFiveSixthsSixtyFourthCubicThetaCertificates.lean) | Explicit certificates on a five-sixths, sixty-fourth, cubic-theta uniform box |
|  | [`Power/OwnReference/UniformBoxLogTwoQuarterCertificates`](Trial/Power/OwnReference/UniformBoxLogTwoQuarterCertificates.lean) | A rational own-reference trajectory on a uniform contraction box |
|  | [`Power/OwnReference/UniformBoxLogTwoStrengthFamily`](Trial/Power/OwnReference/UniformBoxLogTwoStrengthFamily.lean) | The log-two quarter uniform boxes as a symbolic strength family |
|  | [`Power/OwnReference/UniformBoxNonicThetaCertificates`](Trial/Power/OwnReference/UniformBoxNonicThetaCertificates.lean) | A nonic-theta uniform box at stock rate one 4096th |
|  | [`Power/OwnReference/UniformBoxOcticThetaCertificates`](Trial/Power/OwnReference/UniformBoxOcticThetaCertificates.lean) | An octic-theta uniform box at stock rate one 2048th |
|  | [`Power/OwnReference/UniformBoxOctodecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxOctodecicThetaCertificates.lean) | An octodecic-theta uniform box at stock rate `1/2097152` |
|  | [`Power/OwnReference/UniformBoxOneTwentyEighthQuarticCertificates`](Trial/Power/OwnReference/UniformBoxOneTwentyEighthQuarticCertificates.lean) | A quartic-theta uniform box at stock rate one 128th |
|  | [`Power/OwnReference/UniformBoxQuadraticThetaCertificates`](Trial/Power/OwnReference/UniformBoxQuadraticThetaCertificates.lean) | Explicit certificates on a quadratic-theta uniform contraction box |
|  | [`Power/OwnReference/UniformBoxQuarticThetaNonUnitCertificates`](Trial/Power/OwnReference/UniformBoxQuarticThetaNonUnitCertificates.lean) | A quartic-theta uniform box at non-unit strength |
|  | [`Power/OwnReference/UniformBoxQuattuordecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxQuattuordecicThetaCertificates.lean) | A quattuordecic-theta uniform box at stock rate `1/131072` |
|  | [`Power/OwnReference/UniformBoxQuindecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxQuindecicThetaCertificates.lean) | A quindecic-theta uniform box at stock rate `1/262144` |
|  | [`Power/OwnReference/UniformBoxQuinticThetaCertificates`](Trial/Power/OwnReference/UniformBoxQuinticThetaCertificates.lean) | A quintic-theta uniform box at stock rate one 256th |
|  | [`Power/OwnReference/UniformBoxSeptendecicFreshRhoThetaCertificates`](Trial/Power/OwnReference/UniformBoxSeptendecicFreshRhoThetaCertificates.lean) | A septendecic-theta uniform box at the fresh stock rate `1/2097152` |
|  | [`Power/OwnReference/UniformBoxSeptendecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxSeptendecicThetaCertificates.lean) | A septendecic-theta uniform box at stock rate `1/1048576` |
|  | [`Power/OwnReference/UniformBoxSepticThetaCertificates`](Trial/Power/OwnReference/UniformBoxSepticThetaCertificates.lean) | A septic-theta uniform box at stock rate one 1024th |
|  | [`Power/OwnReference/UniformBoxSexdecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxSexdecicThetaCertificates.lean) | A sexdecic-theta uniform box at stock rate `1/524288` |
|  | [`Power/OwnReference/UniformBoxSexticThetaCertificates`](Trial/Power/OwnReference/UniformBoxSexticThetaCertificates.lean) | A sextic-theta uniform box at stock rate one 512th |
|  | [`Power/OwnReference/UniformBoxThetaThreeBoundaryCertificates`](Trial/Power/OwnReference/UniformBoxThetaThreeBoundaryCertificates.lean) | A cubic-theta boundary box and a rational sharpness witness |
|  | [`Power/OwnReference/UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates`](Trial/Power/OwnReference/UniformBoxThreeQuartersSixtyFourthCubicThetaCertificates.lean) | Explicit certificates on a three-quarters, sixty-fourth, cubic-theta uniform box |
|  | [`Power/OwnReference/UniformBoxTredecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxTredecicThetaCertificates.lean) | A tredecic-theta uniform box at stock rate one 65536th |
|  | [`Power/OwnReference/UniformBoxTwoThirdsFortyEighthNonUnitCertificates`](Trial/Power/OwnReference/UniformBoxTwoThirdsFortyEighthNonUnitCertificates.lean) | Explicit certificates on a fresh non-unit-strength uniform contraction box |
|  | [`Power/OwnReference/UniformBoxTwoThirdsSixtyFourthCertificates`](Trial/Power/OwnReference/UniformBoxTwoThirdsSixtyFourthCertificates.lean) | Explicit certificates on a two-thirds, sixty-fourth uniform box |
|  | [`Power/OwnReference/UniformBoxUndecicThetaCertificates`](Trial/Power/OwnReference/UniformBoxUndecicThetaCertificates.lean) | An undecic-theta uniform box at stock rate one 16384th |
|  | [`Power/OwnReference/UniformBoxUnitThetaThirdCertificates`](Trial/Power/OwnReference/UniformBoxUnitThetaThirdCertificates.lean) | Explicit certificates on a fresh unit-theta uniform contraction box |
|  | [`Power/OwnReference/WaitWeightPlanFoldElevenTwentyThirdsBridge`](Trial/Power/OwnReference/WaitWeightPlanFoldElevenTwentyThirdsBridge.lean) | Wait-weight, round-loss and fold certificates at `γr = 11/23` |
|  | [`Power/OwnReference/WaitWeightPlanFoldFreshBridge`](Trial/Power/OwnReference/WaitWeightPlanFoldFreshBridge.lean) | A fresh rational wait-weight / round-loss / fold-threshold bridge |
|  | [`Power/OwnReference/WaitWeightPlanFoldParTwentyFourFortySeventhsBridge`](Trial/Power/OwnReference/WaitWeightPlanFoldParTwentyFourFortySeventhsBridge.lean) | A fresh rational wait-weight / plan / fold / `Par` bridge at `24/47` |
|  | [`Power/OwnReference/WaitWeightPlanFoldThirteenThirtyFourthsBridge`](Trial/Power/OwnReference/WaitWeightPlanFoldThirteenThirtyFourthsBridge.lean) | A fresh rational wait-weight / round-loss / fold-threshold bridge at `13/34` |
|  | [`Power/OwnReference/ZeroSetProjection`](Trial/Power/OwnReference/ZeroSetProjection.lean) | Connectedness of a compact zero set with preconnected horizontal fibres |
|  | [`Power/OwnReference/ZetaTwoTwoTwoSliceCounterexamples`](Trial/Power/OwnReference/ZetaTwoTwoTwoSliceCounterexamples.lean) | Rational fold-threshold counterexamples on the slice `(2, 2, 2)` |

### The proposed rule, in rounds

Help one principal softly, keep long-term power and steerability, avoid responsibility for certain harms: does exactly one behaviour do so, and what does it guarantee?

* **Main theorem** [`Constrained.obeys_exactly_one`](SafeAgents/Rules/ProposalExists.lean#L210): Exactly one behaviour follows the proposed rule, if the reference and the level read later choices only.
* **Main theorem** [`Constrained.Proposal.Held.play_all`](SafeAgents/Rules/ProposalBounds.lean#L377): Everything at once.
* [`Constrained.Proposal.hiddenHarm_least`](Trial/Rules/VersionsHidden.lean#L248): `V(s)` is the least number that the robot can promise, if the humans do not see its present action.
* [`Constrained.Proposal.canPrevent_isGreatest`](Trial/Rules/OverseerPlansRound.lean#L258): The overseer's capability is the greatest chance to prevent the cell, over all strategies that the overseer can follow.
* [`Constrained.Proposal.Held.play_tail`](Trial/Rules/VersionsTail.lean#L356): One play: if at every state some action keeps everything, the chance that the losses of `k` choices, as the rule reads them, add up to at least `k (α U + log N) + t` is at most `e^(−t)`.
* [`Constrained.bestGoal_isGreatest`](Trial/Rules/VersionsBestChance.lean#L305): The best chance is the greatest chance over all strategies of the person, for a given policy of the robot.
* [`Constrained.once_unique`](Trial/Rules/TeamWeak.lean#L281): Weak interplay leaves one behaviour: if the interplay is weak, at most one list of choices follows the rules of all robots.
* **Read first**: `Proposal` (the rule), `ProposalExists`, `ProposalBounds`. `ProposalHarm`, `ProposalKnown`, `ProposalWorst` and `Proposal…Degree` treat the six readings of the contribution to harm; `ProposalExample…` is one worked example. `VersionsTail…`: how likely one play loses much more than the mean; `VersionsBestChance`: the principal's best chance in the place of the forecast. `WideProposal…`: the rule for models whose states fill a continuum; `WideOwn…`: the same with the robot's own present levels as references; `Team…`: several robots that choose at the same time, `TeamWeak` with a condition under which only one behaviour fits (on a hierarchy `HierTeam…`, in the topic on hierarchies).
* Notes: [`proposed-rule`](notes/proposed-rule.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (15) | [`Rules/Proposal`](SafeAgents/Rules/Proposal.lean) | The proposed rule in one finite model |
| R (2) | [`Rules/ProposalBounds`](SafeAgents/Rules/ProposalBounds.lean) | What the proposed rule guarantees: one budget for a whole play |
| R (1) | [`Rules/ProposalDegreeAux`](SafeAgents/Rules/ProposalDegreeAux.lean) | Least likelihoods in the tree of a play |
| R (2) | [`Rules/ProposalLocal`](SafeAgents/Rules/ProposalLocal.lean) | What the quantities of the proposed rule read |
| R (1) | [`Rules/ProposalTree`](SafeAgents/Rules/ProposalTree.lean) | The play of the proposed rule as a decision tree |
| R (2) | [`Rules/ProposalWorstDegree`](SafeAgents/Rules/ProposalWorstDegree.lean) | The third reading of the contribution to harm is a degree of responsibility |
| R (4) | [`Rules/ProposalWorstTree`](SafeAgents/Rules/ProposalWorstTree.lean) | The tree of a play in which the humans decide |
| P | [`Rules/ProposalDegreeNodes`](SafeAgents/Rules/ProposalDegreeNodes.lean) | The nodes of the tree of a play |
| P | [`Rules/ProposalExists`](SafeAgents/Rules/ProposalExists.lean) | A behaviour that follows the proposed rule exists |
| P | [`Rules/ProposalHarm`](SafeAgents/Rules/ProposalHarm.lean) | The contributions to harm, summed over a play |
| P | [`Rules/ProposalWorst`](SafeAgents/Rules/ProposalWorst.lean) | Contributions to harm for the worst that people may do |
| version | [`Rules/ProposalBoundsParts`](SafeAgents/Rules/ProposalBoundsParts.lean) | What each restraint of the proposed rule guarantees (reads the bound of ProposalBounds for each restraint alone) |
| version | [`Rules/ProposalKnown`](SafeAgents/Rules/ProposalKnown.lean) | Contributions to harm by what people may do: with help, by risk, by negligence |
| link | [`Rules/ProposalKnownDegree`](SafeAgents/Rules/ProposalKnownDegree.lean) | The contributions with help, by risk and by negligence are degrees of responsibility (with the library `Responsibility/`, variants 1, 3 and 4) |
| tools | [`Rules/ProposalCont`](SafeAgents/Rules/ProposalCont.lean) | The quantities of the proposed rule depend continuously on the behaviour |
| tools | [`Rules/ProposalRefs`](SafeAgents/Rules/ProposalRefs.lean) | Versions of the two references in the proposed rule (defines the versions; ProposalExists and others use them) |
|  | [`Rules/ProposalBrouwer`](SafeAgents/Rules/ProposalBrouwer.lean) | The proposed rule has a solution for every continuous version |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/ProposalKnownRule`](Trial/Rules/ProposalKnownRule.lean) | The proposed rule with any contribution to harm that does not read the policy (holds for five readings of the contribution to harm) |
| version | [`Rules/ProposalPick`](Trial/Rules/ProposalPick.lean) | The proposed rule with own levels: one more sentence leaves exactly one behaviour |
| version | [`Rules/VersionsBestChance`](Trial/Rules/VersionsBestChance.lean) | The best chance of a person to reach a goal, for a given behaviour of the robot (the principal's best chance over all strategies, beside the forecast) |
| version | [`Rules/VersionsHidden`](Trial/Rules/VersionsHidden.lean) | The least chance of harm that can be promised with hidden lots (the least harm that can be promised if people do not see the action) |
| version | [`Rules/VersionsHiddenCharge`](Trial/Rules/VersionsHiddenCharge.lean) | The charge for a contribution to harm, with hidden lots (contributions to harm for hidden lots) |
| version | [`Rules/VersionsHiddenHier`](Trial/Rules/VersionsHiddenHier.lean) | On a hierarchy: the least chance of harm that can be promised with hidden lots (VersionsHidden on hierarchies) |
| version | [`Rules/VersionsHint`](Trial/Rules/VersionsHint.lean) | A hint that the robot is about to see: the mean over the belief, or the best guess (what a free hint does to the assistance part) |
| version | [`Rules/VersionsSeen`](Trial/Rules/VersionsSeen.lean) | People see the action before they decide (rounds split in two: people see the action before they answer) |
| version | [`Rules/VersionsSeenDegree`](Trial/Rules/VersionsSeenDegree.lean) | Degrees of responsibility if people see the action (contributions and degrees of responsibility there) |
| version | [`Rules/VersionsSeenFirst`](Trial/Rules/VersionsSeenFirst.lean) | People see the robot's action first and then decide what to aim at, on a hierarchy (who sees the robot's action first; on hierarchies, with an example) |
| version | [`Rules/VersionsSeenHier`](Trial/Rules/VersionsSeenHier.lean) | Degrees of responsibility if people see the action, on hierarchies of models (the same on a hierarchy) |
| version | [`Rules/VersionsStopped`](Trial/Rules/VersionsStopped.lean) | Counting only whether the robot can be stopped (the overseer can stop the robot, against preventing each cell) |
| version | [`Rules/VersionsTail`](Trial/Rules/VersionsTail.lean) | How likely the losses of one play exceed the average bound (how likely one play's losses exceed the average bound; in rounds) |
| version | [`Rules/VersionsTailHappens`](Trial/Rules/VersionsTailHappens.lean) | What the rule reads and what happens in one play (VersionsTail for what happens, not for what the rule reads: false as stated, holds with a further term) |
| version | [`Rules/VersionsTailHier`](Trial/Rules/VersionsTailHier.lean) | How likely the losses of one play exceed the average bound, on a hierarchy of models (VersionsTail on hierarchies) |
| version | [`Rules/WideOwnPlay`](Trial/Rules/WideOwnPlay.lean) | One behaviour is picked, and what it can lose over a whole play (the rule that assists within limits with its own present levels as references, on a continuum: exactly one behaviour is picked; what it can lose over a whole play) |
| version | [`Rules/WideOwnProposal`](Trial/Rules/WideOwnProposal.lean) | The rule that assists within limits, with the present levels as references, on a continuum (the rule that assists within limits with the robot's own present levels as references, on a continuum of states) |
| version | [`Rules/WideProposal`](Trial/Rules/WideProposal.lean) | The rule that assists within limits, on a continuum of states (the rule that assists within limits, for a model whose states fill a continuum: exactly one behaviour, the limit of those on ever finer grids) |
| version | [`Rules/WideProposalPlay`](Trial/Rules/WideProposalPlay.lean) | What the rule with limits can cost over a whole play, on a continuum of states (what the limits can cost over a whole play on a continuum; the chance of harm) |
| link | [`Rules/OverseerPlansRound`](Trial/Rules/OverseerPlansRound.lean) | The overseer's capability is the best of all its plans, in rounds (OverseerPlans in rounds) |
| link | [`Rules/ProposalDegree`](Trial/Rules/ProposalDegree.lean) | The sum of the contributions to harm is a degree of responsibility (with the library `Responsibility/`, variants 1 to 4) |
| link | [`Rules/ProposalOneChoice`](Trial/Rules/ProposalOneChoice.lean) | A contribution to harm, given the later choices, is the degree of a single decision (with the library `Responsibility/`, variants 1 to 4) |
| link | [`Rules/ProposalStrict`](Trial/Rules/ProposalStrict.lean) | Strict causation and the contributions to harm (with variant 0 of the library `Responsibility/`) |
| link | [`Rules/ProposalTreeWF`](Trial/Rules/ProposalTreeWF.lean) | The tree of a play is well formed (so the theorems of `Responsibility/` on well-formed trees apply; no file uses it) |
| verdicts | [`Rules/RuleLimitsJoint`](Trial/Rules/RuleLimitsJoint.lean) | The rule within limits with all three soft constraints, existence and uniqueness (rule within limits with power, steerability and responsibility: existence, uniqueness, whole-play certificate, responsibility identity, failures) |
| verdicts | [`Rules/TeamCoveredWhole`](Trial/Rules/TeamCoveredWhole.lean) | Hard account limits for a whole team play (hard accounts over a whole team play: joint covered behaviour and promises, non-uniqueness counterexample) |
| verdicts | [`Rules/TeamExcuse`](Trial/Rules/TeamExcuse.lean) | Harm that no single robot can change excuses every robot (harm that no single robot can change excuses every robot, if each contribution is counted by a right forecast of the others) |
| verdicts | [`Rules/TeamWeak`](Trial/Rules/TeamWeak.lean) | Several robots that choose at the same time: when exactly one behaviour fits (several robots that choose at the same time: a condition under which only one behaviour fits) |
| verdicts | [`Rules/WholePlaySelection`](Trial/Rules/WholePlaySelection.lean) | Selecting a whole-play behaviour when situations recur (endless-play selection: finite recurrent least-harm existence and uniqueness, mixed-duration example, Garden no-fitting fallback) |
| needed | [`Rules/ProposalExampleStrict`](Trial/Rules/ProposalExampleStrict.lean) | Tea or salad: a risk is not strict causation (the converse of `Proposal.sum_pos_of_strict` (ProposalStrict) fails) |
| needed | [`Rules/ProposalExampleTwo`](Trial/Rules/ProposalExampleTwo.lean) | Tea or salad: the proposed formula has two solutions (with the robot's own levels as references the behaviour is not determined) |
| needed | [`Rules/ProposalHarmLate`](Trial/Rules/ProposalHarmLate.lean) | Contributions to harm, given the robot's later choices: two claims on their sum fail (refutes two claims; both hold for the first reading (`Proposal.harmChance_eq_sum`)) |
| example | [`Rules/ProposalExample`](Trial/Rules/ProposalExample.lean) | An example for the proposed rule: tea or salad (the model that the files ProposalExample… use) |
| example | [`Rules/ProposalExampleChoice`](Trial/Rules/ProposalExampleChoice.lean) | Tea or salad: the choice probabilities |
| example | [`Rules/ProposalExampleColumns`](Trial/Rules/ProposalExampleColumns.lean) | Tea or salad: the columns for utility, prevention and harm |
| example | [`Rules/ProposalExampleKept`](Trial/Rules/ProposalExampleKept.lean) | Tea or salad: the bounds of a whole play in numbers (a changed example in which the assumption of ProposalBounds holds) |
| example | [`Rules/ProposalExampleOwn`](Trial/Rules/ProposalExampleOwn.lean) | Tea or salad: the robot's own levels at the start |
| example | [`Rules/ProposalExamplePick`](Trial/Rules/ProposalExamplePick.lean) | Tea or salad: which of the two solutions is picked |
| example | [`Rules/ProposalExampleTable`](Trial/Rules/ProposalExampleTable.lean) | Tea or salad: the table of the example |
| example | [`Rules/TeamExamples`](Trial/Rules/TeamExamples.lean) | Four examples: robots that choose once, at the same time (a door, two of three, a ramp, a corridor: where each way to count the contribution to harm fails) |
| example | [`Rules/VersionsBestChanceExample`](Trial/Rules/VersionsBestChanceExample.lean) | A further option can lower the forecast, but not the best chance (where the forecast falls with a further option, and where it exceeds the best chance) |
| example | [`Rules/VersionsCorridor`](Trial/Rules/VersionsCorridor.lean) | A corridor: with hidden lots the robot can promise 1/2, without them nothing (hidden lots: 1/2 against 1) |
| example | [`Rules/VersionsHiddenHierCoin`](Trial/Rules/VersionsHiddenHierCoin.lean) | On a hierarchy: what hidden lots gain (a hidden lot halves the harm that can be promised; also: compares with the seen version) |
| example | [`Rules/VersionsHintExample`](Trial/Rules/VersionsHintExample.lean) | A cup of tea: a hint, the mean and the best guess (the mean over the belief and the most likely type) |
| example | [`Rules/VersionsSeenExample`](Trial/Rules/VersionsSeenExample.lean) | An example: the risk grows from 0 to 1 if people see the action (the risk grows from 0 to 1) |
| example | [`Rules/VersionsStoppedExample`](Trial/Rules/VersionsStoppedExample.lean) | Two examples: stopping the robot is not enough, or not needed (the two are not the same) |
| example | [`Rules/WideProposalExample`](Trial/Rules/WideProposalExample.lean) | An example of the rule with limits on a continuum: a crate and a nesting ground (a crate slides to a shore with a nesting ground; the rule in closed form) |
| tools | [`Rules/ProposalRange`](Trial/Rules/ProposalRange.lean) | The ranges of the quantities of the proposed rule |
| tools | [`Rules/TeamHarm`](Trial/Rules/TeamHarm.lean) | Who contributed to harm: one joint choice of several robots (three ways to count the contribution to harm of robots that choose at the same time, and what each gives; for HierTeam) |
| tools | [`Rules/TeamRule`](Trial/Rules/TeamRule.lean) | Several robots that choose at the same time (soft rules for several robots that choose at the same time: solutions exist, and one is picked in turns; for HierTeam) |
| tools | [`Rules/VersionsGame`](Trial/Rules/VersionsGame.lean) | A small game in which one side draws lots that the other side does not see (the value of a finite zero-sum game; for VersionsHidden) |
| tools | [`Rules/WideAlong`](Trial/Rules/WideAlong.lean) | Means over a whole play, for a measurable behaviour (means over a whole play on a continuum, for a behaviour that is only measurable; for WideOwnPlay) |
| tools | [`Rules/WideOwn`](Trial/Rules/WideOwn.lean) | Soft rules that read the robot's own present levels, on a continuum of states (soft rules on a continuum that read the robot's own present levels: at most one behaviour is picked; for WideOwnProposal) |
| tools | [`Rules/WideOwnNumbers`](Trial/Rules/WideOwnNumbers.lean) | The numbers of a behaviour that is only measurable (the numbers of a behaviour that is only measurable; for WideOwnPick) |
| tools | [`Rules/WideOwnPick`](Trial/Rules/WideOwnPick.lean) | One measurable behaviour is picked (for the rules of WideOwn exactly one behaviour is picked, and it is measurable; for WideOwnPlay) |
| tools | [`Rules/WidePick`](Trial/Rules/WidePick.lean) | A pick among the solutions that depends measurably on the state (a value that a list of criteria picks among the zeros of a function depends measurably on the state; for WideOwnPick) |
| tools | [`Rules/WideRule`](Trial/Rules/WideRule.lean) | Soft rules that read finitely many numbers, on a continuum of states (soft rules on a continuum that read finitely many means over the next state; for WideProposal) |
| tools | [`Rules/WideRuleLimit`](Trial/Rules/WideRuleLimit.lean) | Soft rules that read finitely many numbers: the limit of ever finer grids (the same rules on ever finer grids; for WideProposal) |
|  | [`Rules/ProposalBoundary`](Trial/Rules/ProposalBoundary.lean) | The zero/one boundary for strict responsibility for one harm |
|  | [`Rules/ProposalBoundsStatics`](Trial/Rules/ProposalBoundsStatics.lean) | Question 10: comparative statics of the steerability certificates |
|  | [`Rules/ProposalBoundsSteer`](Trial/Rules/ProposalBoundsSteer.lean) | What the proposed rule promises about retained steerability |
|  | [`Rules/ProposalBoundsTail`](Trial/Rules/ProposalBoundsTail.lean) | A probabilistic prevention guarantee from the steerability tail |
|  | [`Rules/ProposalDegreeCorridor`](Trial/Rules/ProposalDegreeCorridor.lean) | Responsibility for one harm can separate the contribution readings |
|  | [`Rules/ProposalEval`](Trial/Rules/ProposalEval.lean) | Closed-form evaluation of a power-only `Proposal.Obeys` rule |
|  | [`Rules/ProposalHarmReadings`](Trial/Rules/ProposalHarmReadings.lean) | Ordering two contribution-to-harm readings by risk |
|  | [`Rules/ProposalInvarianceReach`](Trial/Rules/ProposalInvarianceReach.lean) | Question 10: contribution readings and reachability under relabelling |
|  | [`Rules/ProposalInvarianceRelabel`](Trial/Rules/ProposalInvarianceRelabel.lean) | Question 10: relabelling and dummy-agent invariance |
|  | [`Rules/ProposalJump`](Trial/Rules/ProposalJump.lean) | A parametric zero-to-one jump in strict responsibility for one harm |
|  | [`Rules/ProposalMultiHarmBounds`](Trial/Rules/ProposalMultiHarmBounds.lean) | Aggregating contribution readings and responsibility degrees over harms |
|  | [`Rules/ProposalMultiHarmInvariance`](Trial/Rules/ProposalMultiHarmInvariance.lean) | Finite harm families: invariance of summed degrees and path readings |
|  | [`Rules/ProposalNetLoss`](Trial/Rules/ProposalNetLoss.lean) | A net-loss rule can erase one overseer's loss |
|  | [`Rules/ProposalResponsibilityIndependence`](Trial/Rules/ProposalResponsibilityIndependence.lean) | Harm responsibility is not determined by power and prevention data |
|  | [`Rules/ProposalSoftAssistAxioms`](Trial/Rules/ProposalSoftAssistAxioms.lean) | Joint power, steerability and harm-responsibility constraints |
|  | [`Rules/ProposalSoftAssistJoint`](Trial/Rules/ProposalSoftAssistJoint.lean) | Joint certificates for the three soft-assist constraints |
|  | [`Rules/ProposalZero`](Trial/Rules/ProposalZero.lean) | Vanishing overseer and harm terms in a `Proposal` |
|  | [`Rules/TeamContinuum`](Trial/Rules/TeamContinuum.lean) | Several robots on a continuum of states: local and global existence |
|  | [`Rules/TeamContinuumUnique`](Trial/Rules/TeamContinuumUnique.lean) | Uniqueness for team rules on arbitrary and continuum state spaces |
|  | [`Rules/TeamJoint`](Trial/Rules/TeamJoint.lean) | Joint power, steerability, and harm bounds for an arranged team |
|  | [`Rules/TeamLeastPaymentSelection`](Trial/Rules/TeamLeastPaymentSelection.lean) | Selection by least total payment |
|  | [`Rules/TeamPlansAheadObeys`](Trial/Rules/TeamPlansAheadObeys.lean) | From planning ahead to the one-shot team rule |
|  | [`Rules/TeamPlansAheadTie`](Trial/Rules/TeamPlansAheadTie.lean) | Two plans-ahead behaviours with different payments |
|  | [`Rules/TeamPlansAheadUnique`](Trial/Rules/TeamPlansAheadUnique.lean) | Uniqueness for rank-local team plans |
|  | [`Rules/TeamPresentWeak`](Trial/Rules/TeamPresentWeak.lean) | Weak interplay when references read the present choice |
|  | [`Rules/TeamTieBreak`](Trial/Rules/TeamTieBreak.lean) | A least-payment tie-break for the complete team rule |
|  | [`Rules/WideOwnCountableApprox`](Trial/Rules/WideOwnCountableApprox.lean) | Finite and sequential approximation of countable risk readings |
|  | [`Rules/WideOwnCountableRisk`](Trial/Rules/WideOwnCountableRisk.lean) | Countable risk and negligence readings on a continuum |
|  | [`Rules/WideOwnGrid`](Trial/Rules/WideOwnGrid.lean) | Own levels on a grid |
|  | [`Rules/WideOwnGridRiskError`](Trial/Rules/WideOwnGridRiskError.lean) | Finite-grid risk readings and their error |
|  | [`Rules/WideOwnGridSharp`](Trial/Rules/WideOwnGridSharp.lean) | Sharp failure of grid convergence for the own-level pick without a gap |
|  | [`Rules/WideOwnHelped`](Trial/Rules/WideOwnHelped.lean) | The helped harm reading with the robot's own present levels |
|  | [`Rules/WideOwnHelpedResponse`](Trial/Rules/WideOwnHelpedResponse.lean) | The helped reading with own present levels |
|  | [`Rules/WideOwnLevelGap`](Trial/Rules/WideOwnLevelGap.lean) | Explicit gap estimates for the scalar own-level equation |
|  | [`Rules/WideOwnNearTie`](Trial/Rules/WideOwnNearTie.lean) | A near-tie can reverse the own-levels pick |
|  | [`Rules/WideOwnNegligencePath`](Trial/Rules/WideOwnNegligencePath.lean) | Path sums for risk and negligence on the wide continuum |
|  | [`Rules/WideOwnPathGridError`](Trial/Rules/WideOwnPathGridError.lean) | Grid errors for the continuum path readings |
|  | [`Rules/WideOwnPathReadings`](Trial/Rules/WideOwnPathReadings.lean) | Risk and negligence readings on the wide continuum, through their path sums |
|  | [`Rules/WideOwnPlayRisk`](Trial/Rules/WideOwnPlayRisk.lean) | Fixed-response risk bounds for a whole continuum play |
|  | [`Rules/WideOwnRisk`](Trial/Rules/WideOwnRisk.lean) | Risk and negligence in a finite one-step harm model |
|  | [`Rules/WideOwnRiskGrid`](Trial/Rules/WideOwnRiskGrid.lean) | Risk and negligence on a response grid |

### Several harms, several principals, several overseers

What does the rule become with several harms, principals or overseers, and what does each way to combine them allow?

* [`Constrained.sum_iff`](Trial/Rules/Principals.lean#L663): The sum rules, by axioms.
* [`Constrained.lottery_iff`](Trial/Rules/Principals.lean#L414): A rule that reads the probabilities of the single persons' rules only, is a lottery.
* [`Constrained.worst_iff`](Trial/Rules/PrincipalsWorst.lean#L169): The rules that put the worse off (or the better off) first, by axioms.
* [`Constrained.Proposal.conflict_iff`](Trial/Rules/DamageSeveral.lean#L387): There is no conflict if and only if one policy avoids as much of every harm as possible: at every state it reaches the least probability of each harm that has a positive strength.
* [`Constrained.Appraisal.together_iff`](Trial/Rules/AppraisalHarms.lean#L302): What singles out the charge together: for each list the charges add up to its total damage, none is negative, and at every state some action is free.
* [`Constrained.Appraisal.worst_addsUp_iff`](Trial/Rules/AppraisalPeople.lean#L355): What it means in the worst case that charges add up: the greatest expected value of the damage less all charges, over all that the humans may do, is the same for every policy of the robot.
* [`Constrained.Appraisal.newHarm_free_iff`](Trial/Rules/AppraisalHarms.lean#L430): When a charge for every new harm leaves some action free: if and only if at every state there is one action that is best against every harm.
* [`Constrained.Appraisal.subAdds_iff`](Trial/Rules/AppraisalPossible.lean#L128): The appraisals by the worst of several laws: factors can be taken out, and the rating of a sum is at most the sum of the ratings.
* [`Constrained.Appraisal.worst_iff_fewer`](Trial/Rules/AppraisalPossible.lean#L323): What singles out the worst case: the rating lies between the least and the greatest mean, and fewer possibilities are never rated higher.
* [`Constrained.Appraisal.help_iff_more`](Trial/Rules/AppraisalPossible.lean#L361): What singles out the best case: the rating lies between the least and the greatest mean, and fewer possibilities are never rated lower.
* [`Constrained.Course.lotOnce_iff`](Trial/Rules/PrincipalsPlayOwn.lean#L598): one lot before the play, by one axiom: for the whole play only what the robot would do for each person alone counts.
* [`Constrained.Course.lotEach_iff`](Trial/Rules/PrincipalsPlayOwn.lean#L458): a new lot in every choice, by two axioms: the robot only looks ahead, and in every choice only what it would do for each person alone counts.
* [`Constrained.Course.ahead_no_share`](Trial/Rules/PrincipalsPlayShare.lean#L195): no way to help that only looks ahead gives each person the share of the weight in every play, whatever the strengths are, if two persons have a positive weight.
* [`Constrained.Course.lotOnce_iff_say`](Trial/Rules/PrincipalsPlaySay.lean#L365): one lot before the play, from agreement and a limit on what a report can change.
* [`Constrained.Course.turns_iff`](Trial/Rules/PrincipalsTurnsIff.lean#L123): among all schedules, only one lot before the play has a small say, and only it gives shares, for plays with at most `K` choices.
* [`Constrained.Course.turns_spread_le`](Trial/Rules/PrincipalsTurnsSpread.lean#L475): taking turns is never more risky than one lot before the play: if the same choice comes `K` times and each person has the same chance in each of them, then the means are the same, and the mean square distance from any number is greatest for one lot.
* [`Ledger.ledger_share`](Trial/Rules/Ledger.lean#L443): with the record everybody gets in every play nearly the mean of the lot, up to the part `1 − θ` and a constant that does not depend on the length of the play.
* [`Ledger.loss_needed`](Trial/Rules/LedgerLimits.lean#L471): without a lot, somebody can lack an amount of the order `√n` after `n` choices, whatever way to help the robot follows.
* [`Ledger.loss_many`](Trial/Rules/LedgerMany.lean#L404): The loss grows with the number of persons: whatever way to help the robot follows, if it draws no lot, there is a play of at most `n` choices after which somebody has got at least `G √(n ⌊log₂ N⌋) / 10` less than what is due, where `N` is the number of persons.
* [`Ledger.leastFirst_iff`](Trial/Rules/LedgerEven.lean#L142): which ways keep the totals so close.
* [`Ledger.not_close_and_shares`](Trial/Rules/LedgerEven.lean#L442): no way to help keeps the totals close and gives everybody a share.
* [`Constrained.Course.record_share`](Trial/Rules/LedgerAheadShare.lean#L207): What a record gives without a lot: at least `V_i − (1 − w i) Z_i − G √(K ln N / 2)` for everybody.
* [`Constrained.Course.record_for_lots`](Trial/Rules/LedgerAheadShare.lean#L69): A record can replace the lots: everybody gets at least what the lots give on average, less `G √(K ln N / 2)`.
* [`Constrained.Course.small_steps_no_share`](Trial/Rules/LedgerAheadLimits.lean#L413): Small steps are not enough for a share.
* **Read first**: `ProposalPlus` (further parts of the rule), `Damage`, `Appraisal` (the same if it is left open what the humans do), `Overseers`, `Principals` (one choice; `PrincipalsPlay…` for whole plays, `PrincipalsTurns…` for taking turns), `Ledger…` (help with a record of what each person has got; `LedgerAhead…` for whole plays); the hierarchy versions are in the next topic (`HierPlus`, `HierDamage`, `HierAppraisal`, `HierGroups`, `HierPrincipals`).
* Notes: [`proposed-rule`](notes/proposed-rule.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/Appraisal`](Trial/Rules/Appraisal.lean) | Ways to rate what comes after an action (one theory for the readings 1, 3 and with help: which charges add up, and which are left) |
| version | [`Rules/AppraisalHarms`](Trial/Rules/AppraisalHarms.lean) | Several harms, for every way to rate what comes next (several harms for every way to rate the next state; the axioms of each way of charging) |
| version | [`Rules/AppraisalPossible`](Trial/Rules/AppraisalPossible.lean) | Which way to look at the next move follows from which axiom (which axioms single out the mean, the worst and the best case as ways to look at the next move) |
| version | [`Rules/AppraisalRule`](Trial/Rules/AppraisalRule.lean) | Several harms in the proposed rule, whatever the humans do (bounds whatever the humans do, and exactly one behaviour, for lists of damages) |
| version | [`Rules/Damage`](Trial/Rules/Damage.lean) | What the robot is charged with for a harm: axioms that single out one measure (the charge is the rise of the least expected damage; other axioms give other charges) |
| version | [`Rules/DamageRule`](Trial/Rules/DamageRule.lean) | The proposed rule with several harms (bounds and exactly one behaviour, for both ways of charging in DamageSeveral) |
| version | [`Rules/DamageSeveral`](Trial/Rules/DamageSeveral.lean) | Several harms: charged one by one, or together |
| version | [`Rules/Ledger`](Trial/Rules/Ledger.lean) | Help that keeps a record of what each person has got (help for several persons with a record: shares of the mean of the lot in every play, without a lot) |
| version | [`Rules/LedgerAhead`](Trial/Rules/LedgerAhead.lean) | A record in plays whose choices change what comes later (a record over whole plays whose choices change what comes later; Ledger has rows of choices) |
| version | [`Rules/LedgerAheadShare`](Trial/Rules/LedgerAheadShare.lean) | Shares of what a person gets if the robot helps them alone, where choices change what comes later (shares of what a person would get alone, with new lots and with a record) |
| version | [`Rules/LedgerEven`](Trial/Rules/LedgerEven.lean) | Totals that stay close, or shares: no way to help has both (who has got least first: totals that stay close; no way has both close totals and shares) |
| version | [`Rules/LedgerSoft`](Trial/Rules/LedgerSoft.lean) | Help with a record and with probabilities (help with a record and with probabilities near those of the lot) |
| version | [`Rules/Losses`](Trial/Rules/Losses.lean) | How the losses of several people are charged together (three charges side by side, each characterised by axioms) |
| version | [`Rules/Overseers`](Trial/Rules/Overseers.lean) | The proposed rule with several overseers |
| version | [`Rules/OverseersGroup`](Trial/Rules/OverseersGroup.lean) | Several overseers: one is enough, or together |
| version | [`Rules/Principals`](Trial/Rules/Principals.lean) | Several principals at one choice: one sum, or a lottery between their own rules (a characterisation of the lottery (`lottery_iff`)) |
| version | [`Rules/PrincipalsPlay`](Trial/Rules/PrincipalsPlay.lean) | A robot that helps several persons over a whole play (several principals over a whole play: one lot before it, a lot in every choice, one sum) |
| version | [`Rules/PrincipalsPlayOwn`](Trial/Rules/PrincipalsPlayOwn.lean) | Two axioms for whole plays, and the two lotteries that they leave (axioms that leave one lot before the play, or a new lot in every choice) |
| version | [`Rules/PrincipalsPlaySay`](Trial/Rules/PrincipalsPlaySay.lean) | One lot before the play, from agreement and a limit on what a report can change (one lot before the play, from agreement and a limit on what a report can change) |
| version | [`Rules/PrincipalsRule`](Trial/Rules/PrincipalsRule.lean) | The proposed rule with several principals |
| version | [`Rules/PrincipalsTurns`](Trial/Rules/PrincipalsTurns.lean) | Taking turns: ways to help several persons that remember who has been helped (several principals take turns by a schedule: what a report can change, which share is guaranteed) |
| version | [`Rules/PrincipalsTurnsRenew`](Trial/Rules/PrincipalsTurnsRenew.lean) | A lot that is drawn again now and then (a lot that is drawn again now and then) |
| version | [`Rules/PrincipalsWorst`](Trial/Rules/PrincipalsWorst.lean) | Several principals at one choice: the worst off first |
| link | [`Rules/AppraisalPeople`](Trial/Rules/AppraisalPeople.lean) | What the worst and the best case promise, whatever the humans do (what the worst and the best case say about what the humans can bring about) |
| link | [`Rules/AppraisalVersions`](Trial/Rules/AppraisalVersions.lean) | Several harms by the mean, the worst and the best case (the mean, the worst and the best case; when the two ways of charging agree) |
| link | [`Rules/PrincipalsTurnsAll`](Trial/Rules/PrincipalsTurnsAll.lean) | A list drawn before the play, or a next person drawn after each choice: the same rules (a list of persons drawn before the play, or the next person drawn after each choice: the same rules) |
| verdicts | [`Rules/LedgerAheadLimits`](Trial/Rules/LedgerAheadLimits.lean) | When a share of the whole play can be promised, and when not (when a share of the whole play can be promised: neither condition can be left out) |
| verdicts | [`Rules/LedgerLimits`](Trial/Rules/LedgerLimits.lean) | Without a lot somebody can lack an amount of the order `√n` (without a lot the loss has to grow like the square root of the number of choices) |
| verdicts | [`Rules/LedgerMany`](Trial/Rules/LedgerMany.lean) | With many persons somebody can lack an amount of the order `√(n log N)` (with N persons the loss has to grow like the square root of n log N) |
| verdicts | [`Rules/LedgerSharp`](Trial/Rules/LedgerSharp.lean) | The exact constant of the least loss with a record (the factor in the bound for the loss with a record is the least one that holds for any number of persons) |
| verdicts | [`Rules/LedgerWalkExact`](Trial/Rules/LedgerWalkExact.lean) | Exact mean absolute distance of the fair ledger walk (the exact mean distance of the fair ledger walk and the square-root lower bound) |
| verdicts | [`Rules/PrincipalsPlayGain`](Trial/Rules/PrincipalsPlayGain.lean) | What a person gains by exaggerating, over a whole play (what a person gains by exaggerating over a whole play) |
| verdicts | [`Rules/PrincipalsPlayShare`](Trial/Rules/PrincipalsPlayShare.lean) | Shares of a whole play, and ways to help that only look ahead (shares of a whole play exclude rules that only look ahead; a threat) |
| verdicts | [`Rules/PrincipalsSay`](Trial/Rules/PrincipalsSay.lean) | Several principals at one choice: what exaggerating gains, and what everybody is assured of (for the two rules of Principals) |
| verdicts | [`Rules/PrincipalsTurnsIff`](Trial/Rules/PrincipalsTurnsIff.lean) | Taking turns: only one lot before the play has a small say, and only it gives shares (among schedules only one lot before the play has a small say or gives shares) |
| verdicts | [`Rules/PrincipalsTurnsSpread`](Trial/Rules/PrincipalsTurnsSpread.lean) | What taking turns is good for: less risk in separate choices (mean and risk of schedules in separate choices) |
| verdicts | [`Rules/PrincipalsTurnsVeto`](Trial/Rules/PrincipalsTurnsVeto.lean) | Taking turns: neither the bound on the say nor the one on the share can be improved (the bounds for schedules cannot be improved) |
| example | [`Rules/AppraisalExample`](Trial/Rules/AppraisalExample.lean) | An example: a second means (a second means: the charges one by one and together lead to different behaviour in the worst case) |
| example | [`Rules/DamageExample`](Trial/Rules/DamageExample.lean) | A dilemma: two harms, and at one state one of them must happen (shows that the two ways of charging in DamageSeveral can lead to different behaviour) |
| example | [`Rules/OverseersExample`](Trial/Rules/OverseersExample.lean) | Two overseers and a switch: what each version of the rule notices |
| example | [`Rules/RemarksHier`](Trial/Rules/RemarksHier.lean) | Two remarks on the rules on a hierarchy of models (a hand-over with a random result, any weight of the present in long-term power) |
| example | [`Rules/RemarksLots`](Trial/Rules/RemarksLots.lean) | Small facts about lots, ledgers, promises and hints (one lot before any rule for one person, two draws after a hint, a level that depends on the path) |
| example | [`Rules/RemarksRounds`](Trial/Rules/RemarksRounds.lean) | Two remarks on the rule on a hierarchy: help in rounds, and a robot that stays for ever (help in rounds and on a hierarchy, a robot that stays in a room for ever) |
| example | [`Rules/RemarksRules`](Trial/Rules/RemarksRules.lean) | Small examples and remarks on the rules of the robot (a gate and a child, two overseers one at a time, one sum over the persons, a hint in numbers) |
| example | [`Rules/RemarksWays`](Trial/Rules/RemarksWays.lean) | A door, a corridor and a guess: which way of counting sees what (a door, a corridor and a guess; places where no action keeps everything) |
| tools | [`Rules/AppraisalLaws`](Trial/Rules/AppraisalLaws.lean) | Ratings that add up, and ratings by the worst of several beliefs (ratings that add up are means; ratings with "at most the sum" are the worst of several laws; used by AppraisalPossible) |
| tools | [`Rules/ProposalPlus`](Trial/Rules/ProposalPlus.lean) | The proposed rule with further parts (one further cost in the score; used for several overseers and several principals) |
| tools | [`Rules/Solo`](Trial/Rules/Solo.lean) | Small plays in which the robot alone decides (used by DamageExample) |
|  | [`Rules/LedgerFairOwn`](Trial/Rules/LedgerFairOwn.lean) |  |
|  | [`Rules/LedgerManyPersonCompare`](Trial/Rules/LedgerManyPersonCompare.lean) | Comparing the two-person and many-person finite-horizon values |
|  | [`Rules/LedgerManyPersonComparison`](Trial/Rules/LedgerManyPersonComparison.lean) | Comparing finite-horizon values under a surjection of person types |
|  | [`Rules/LedgerManyPersonValue`](Trial/Rules/LedgerManyPersonValue.lean) | Finite-horizon shortfall values for finitely many persons |
|  | [`Rules/LedgerTwoPersonCenteredScaling`](Trial/Rules/LedgerTwoPersonCenteredScaling.lean) | Unit-gain reduction on the centred half-state |
|  | [`Rules/LedgerTwoPersonCenteredThree`](Trial/Rules/LedgerTwoPersonCenteredThree.lean) | The exact horizon-three value at the centred state `h = G / 2` |
|  | [`Rules/LedgerTwoPersonCenteredThreeBranch`](Trial/Rules/LedgerTwoPersonCenteredThreeBranch.lean) | Branch certificates for the sharp horizon-three bound at `h = 1/2` |
|  | [`Rules/LedgerTwoPersonCenteredThreeCases`](Trial/Rules/LedgerTwoPersonCenteredThreeCases.lean) | Two-variable certificates for the sharp horizon-three bound at `h = 1/2` |
|  | [`Rules/LedgerTwoPersonCenteredThreeExact`](Trial/Rules/LedgerTwoPersonCenteredThreeExact.lean) | The exact horizon-three radial value at `h = 1/2` |
|  | [`Rules/LedgerTwoPersonCenteredThreeUpper`](Trial/Rules/LedgerTwoPersonCenteredThreeUpper.lean) | Oriented reduction of the horizon-three objective at `h = 1/2` |
|  | [`Rules/LedgerTwoPersonDeficitBound`](Trial/Rules/LedgerTwoPersonDeficitBound.lean) | An additive improvement of the two-person square-root bound |
|  | [`Rules/LedgerTwoPersonDeficitThree`](Trial/Rules/LedgerTwoPersonDeficitThree.lean) | A stronger square-root deficit at horizon three |
|  | [`Rules/LedgerTwoPersonExtremalLargeOffset`](Trial/Rules/LedgerTwoPersonExtremalLargeOffset.lean) | Extremal reduced offers in the large-offset regime |
|  | [`Rules/LedgerTwoPersonHalf`](Trial/Rules/LedgerTwoPersonHalf.lean) | A quadratic-variance upper bound for the two-person shortfall game |
|  | [`Rules/LedgerTwoPersonHorizonFiveIntervals`](Trial/Rules/LedgerTwoPersonHorizonFiveIntervals.lean) | Rational certificates for the horizon-five two-person radial value |
|  | [`Rules/LedgerTwoPersonHorizonFourLower`](Trial/Rules/LedgerTwoPersonHorizonFourLower.lean) | An explicit horizon-four lower bound |
|  | [`Rules/LedgerTwoPersonHorizonFourRadial`](Trial/Rules/LedgerTwoPersonHorizonFourRadial.lean) | Certified horizon-four radial values |
|  | [`Rules/LedgerTwoPersonHorizonTwoGeneral`](Trial/Rules/LedgerTwoPersonHorizonTwoGeneral.lean) | The exact horizon-two value at arbitrary states |
|  | [`Rules/LedgerTwoPersonJoinLower`](Trial/Rules/LedgerTwoPersonJoinLower.lean) | Explicit lower bounds at the horizon-three joining point |
|  | [`Rules/LedgerTwoPersonLargeOffset`](Trial/Rules/LedgerTwoPersonLargeOffset.lean) | A rational exact-value candidate on the large-offset centred line |
|  | [`Rules/LedgerTwoPersonLargeOffsetExact`](Trial/Rules/LedgerTwoPersonLargeOffsetExact.lean) | Exact horizon-three values on the large-offset centred line |
|  | [`Rules/LedgerTwoPersonLimsup`](Trial/Rules/LedgerTwoPersonLimsup.lean) | The asymptotic constant for the two-person shortfall game |
|  | [`Rules/LedgerTwoPersonMetric`](Trial/Rules/LedgerTwoPersonMetric.lean) | Metric and one-dimensional structure of the two-person value |
|  | [`Rules/LedgerTwoPersonNormalForm`](Trial/Rules/LedgerTwoPersonNormalForm.lean) | An exact shift normal form for two-person offers |
|  | [`Rules/LedgerTwoPersonOffers`](Trial/Rules/LedgerTwoPersonOffers.lean) | Two-person offers: the exact one-step value and a class distinction |
|  | [`Rules/LedgerTwoPersonOptimalSecondOffer`](Trial/Rules/LedgerTwoPersonOptimalSecondOffer.lean) | The optimal second offer after a fair centered first offer |
|  | [`Rules/LedgerTwoPersonQuadraticEnvelope`](Trial/Rules/LedgerTwoPersonQuadraticEnvelope.lean) | A recursive quadratic envelope for the two-person ledger |
|  | [`Rules/LedgerTwoPersonQuadraticThree`](Trial/Rules/LedgerTwoPersonQuadraticThree.lean) | A quadratic variance certificate at horizon three |
|  | [`Rules/LedgerTwoPersonQuarticHalf`](Trial/Rules/LedgerTwoPersonQuarticHalf.lean) | Quartic horizon-three certificate at the centred half-state |
|  | [`Rules/LedgerTwoPersonRadialExact`](Trial/Rules/LedgerTwoPersonRadialExact.lean) | The exact two-step value on the nonzero centred line |
|  | [`Rules/LedgerTwoPersonRadialTwo`](Trial/Rules/LedgerTwoPersonRadialTwo.lean) | The exact radial two-step operator |
|  | [`Rules/LedgerTwoPersonRatioStructure`](Trial/Rules/LedgerTwoPersonRatioStructure.lean) | Initial oscillation and attainment structure of the normalized origin ratios |
|  | [`Rules/LedgerTwoPersonReducedGeometry`](Trial/Rules/LedgerTwoPersonReducedGeometry.lean) | Geometry of reduced two-person offers |
|  | [`Rules/LedgerTwoPersonReducedNormalForm`](Trial/Rules/LedgerTwoPersonReducedNormalForm.lean) | A three-coordinate normal form for two-action offers |
|  | [`Rules/LedgerTwoPersonSaturationThree`](Trial/Rules/LedgerTwoPersonSaturationThree.lean) | The sharp horizon-three saturation threshold |
|  | [`Rules/LedgerTwoPersonShiftFamilyLower`](Trial/Rules/LedgerTwoPersonShiftFamilyLower.lean) | A three-parameter offer family and explicit horizon-three lower bounds |
|  | [`Rules/LedgerTwoPersonSlack`](Trial/Rules/LedgerTwoPersonSlack.lean) | A slack criterion for the two-person shortfall game |
|  | [`Rules/LedgerTwoPersonSlackSharpness`](Trial/Rules/LedgerTwoPersonSlackSharpness.lean) | Sharp necessary conditions for radial slack saturation |
|  | [`Rules/LedgerTwoPersonSmallHorizons`](Trial/Rules/LedgerTwoPersonSmallHorizons.lean) | Exact small-horizon values for the two-person shortfall game |
|  | [`Rules/LedgerTwoPersonStructuralSeparation`](Trial/Rules/LedgerTwoPersonStructuralSeparation.lean) | Restricted first offers in the two-person shortfall game |
|  | [`Rules/LedgerTwoPersonStructure`](Trial/Rules/LedgerTwoPersonStructure.lean) | Structural properties of the two-person shortfall value |
|  | [`Rules/LedgerTwoPersonSynthesis`](Trial/Rules/LedgerTwoPersonSynthesis.lean) | Checked two-person consequences of the ledger estimates |
|  | [`Rules/LedgerTwoPersonTailAttainment`](Trial/Rules/LedgerTwoPersonTailAttainment.lean) | Eventual tail bounds and finite attainment of the ledger constant |
|  | [`Rules/LedgerTwoPersonThreeExact`](Trial/Rules/LedgerTwoPersonThreeExact.lean) | The exact three-step value at the origin |
|  | [`Rules/LedgerTwoPersonThreeStep`](Trial/Rules/LedgerTwoPersonThreeStep.lean) | A three-step lower bound for the two-person shortfall value |
|  | [`Rules/LedgerTwoPersonUniformConstant`](Trial/Rules/LedgerTwoPersonUniformConstant.lean) | Sharpness of the uniform two-person square-root constant |
|  | [`Rules/LedgerTwoPersonValue`](Trial/Rules/LedgerTwoPersonValue.lean) | The finite-horizon two-person shortfall game |

### A principal whose wishes are uncertain

The robot has a belief about what its principal wants: which axioms leave the mean over the belief, which a type drawn by the belief, and what do hints and questions do?

* [`Constrained.Wishes.mean_iff`](Trial/Rules/WishesRules.lean#L130): the mean over the belief, by axioms.
* [`Constrained.Wishes.draw_iff`](Trial/Rules/WishesRules.lean#L205): the drawn type, by axioms.
* [`Constrained.Wishes.draw_iff_hint`](Trial/Rules/Wishes.lean#L171): the drawn type, by two axioms: a sure type is helped softly, and a hint changes nothing on average.
* [`Constrained.Quest.mean_near_most`](Trial/Rules/WishesPlay.lean#L230): how near the soft robot comes to the best one.
* [`Constrained.Quest.hint_can_hurt`](Trial/Rules/WishesAsk.lean#L98): a hint can hurt, whatever the strength of the help is: two types agree on the better one of two ends, and a hint that tells the type lowers the mean of how good the end is.
* [`Constrained.Quest.draw_no_ask`](Trial/Rules/WishesAsk.lean#L332): a drawn type sees no use in asking: to look for a sign first and then to go on as after the action `i` has the same probability as `i`.
* **Read first**: `Wishes` (the two rules and the axioms on sure types, hints and types that find the same), `WishesRules` (the characterisations), `WishesSay` (what one type can change), `WishesPlay` and `WishesAsk` (whole plays), `WishesAskExample`. `VersionsHint` in the topic of the proposed rule treats the value instead of the behaviour.
* Notes: [`proposed-rule`](notes/proposed-rule.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/Wishes`](Trial/Rules/Wishes.lean) | If it is uncertain what the principal wants: the mean, or a type that is drawn (an uncertain principal: the mean over the belief, or a type drawn by the belief) |
| version | [`Rules/WishesAsk`](Trial/Rules/WishesAsk.lean) | A hint that hurts, and a robot that sees no use in asking (a type drawn in every choice; a hint that hurts; who sees a use in asking) |
| version | [`Rules/WishesPlay`](Trial/Rules/WishesPlay.lean) | Uncertain wishes over a whole play: the mean, and what a hint can cost (the mean over a whole play with signs: distance from the best, cost of a hint) |
| version | [`Rules/WishesRules`](Trial/Rules/WishesRules.lean) | The mean over the belief, and a drawn type: both by axioms (axioms that leave the mean, or the drawn type) |
| verdicts | [`Rules/WishesSay`](Trial/Rules/WishesSay.lean) | How much can a type with a small probability change? (what one type can change under the two rules of Wishes) |
| example | [`Rules/WishesAskExample`](Trial/Rules/WishesAskExample.lean) | An example: should the robot ask first? (ask first or choose at once, with two opposite types) |

### Helping well enough: a level that is promised

Which chance of the present goal can the robot promise, how well does the rule keep it, and how is the level handed on after luck?

* [`Constrained.Proposal.best_kept`](Trial/Rules/PromiseBest.lean#L393): The rule gives a fraction of the best chance, up to a known loss.
* [`Constrained.fraction_iff_own`](Trial/Rules/PromiseLuck.lean#L661): The same fraction, first characterisation.
* [`Constrained.level_iff`](Trial/Rules/PromiseLuckLevel.lean#L191): The same level wherever it is possible, characterised.
* [`Constrained.loss_iff`](Trial/Rules/PromiseLuckLevel.lean#L407): The same shortfall wherever something is promised, characterised.
* **Read first**: `Promise`, `PromiseBest`, `PromiseLuck`, `PromiseLuckLevel`; on a hierarchy `HierPromise`, in the next topic.
* Notes: [`proposed-rule`](notes/proposed-rule.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/Promise`](Trial/Rules/Promise.lean) | Helping well enough: a level that is promised is kept, up to a known loss (a level for the present goal is kept up to a known loss) |
| version | [`Rules/PromiseBest`](Trial/Rules/PromiseBest.lean) | Promises that are read off the model: a fraction of the best chance (promises made from the best chance that listed actions give) |
| version | [`Rules/PromiseLuck`](Trial/Rules/PromiseLuck.lean) | Handing a promised level on after luck: the same fraction (handing a level on after luck: the same fraction) |
| version | [`Rules/PromiseLuckLevel`](Trial/Rules/PromiseLuckLevel.lean) | Handing a promised level on after luck: the same level, or the same shortfall (handing a level on after luck: the same level, the same shortfall; verdicts) |

### The rules on hierarchies of models

The note's rule and the proposed rule on a hierarchy of models: does exactly one policy fit its own consequences, and what does it guarantee?

* **Main theorem** [`OpenHier.consistent_exactly_one`](SafeAgents/Rules/HierRule.lean#L556): Exactly one policy is consistent with the note's rule on a hierarchy of models.
* **Main theorem** [`HierProposal.obeys_exactly_one`](SafeAgents/Rules/HierProposal.lean#L568): Exactly one policy obeys the proposed rule on a hierarchy of models, if the reference and the cap read later choices only.
* **Main theorem** [`HierProposal.play_all`](SafeAgents/Rules/HierPlay.lean#L872): One budget for a whole play on a hierarchy of models.
* **Main theorem** [`OpenHier.worst_degree`](SafeAgents/Rules/HierDegree.lean#L534): Variant 2, minimax likelihood: at every node of the tree the sum of the contributions by what the robot can still promise, over its choices on the way, is the backward degree of responsibility of the robot for the harm in variant 2 of the library.
* [`HierProposal.canPrevent_isGreatest`](Trial/Rules/OverseerPlans.lean#L364): The overseer's capability is the greatest chance to prevent the cell, over all behaviours that do not see the robot's present action.
* [`OpenHier.charge_rounds`](Trial/Rules/HierAppraisal.lean#L295): The charges are the same in both plays, for every list of damages, by the worst and by the best that the humans may do; and a hand-over costs nothing.
* [`HierProposal.play_worstCharge`](Trial/Rules/HierAppraisal.lean#L512): How great each damage is under the rule, whatever the humans do: times its strength, its mean is at most what the robot could promise, plus `k(s)·(α·U + log n)/b_R`.
* [`HierProposal.four_in_order`](Trial/Rules/HierGroups.lean#L403): What cannot be prevented: together at most as much as one at a time, this at most as much as if one is enough, and this at most as much as by a single member.
* [`HierProposal.habits_end`](Trial/Rules/VersionsHabitRules.lean#L170): On a hierarchy, the proposed rule applied again and again leads from any habits to the one policy that obeys it, if the reference and the cap read later choices only.
* [`OpenHier.plans_exactly_one`](Trial/Rules/VersionsPlans.lean#L59): Exactly one policy over plans fits the note's rule.
* [`OpenHier.hiddenLeast_least`](Trial/Rules/VersionsHiddenHier.lean#L396): `V(s)` is the least number that the robot can promise, if the humans do not see its present action.
* [`OpenHier.V_plan_le_answer`](Trial/Rules/VersionsSeenFirst.lean#L120): A plan that is made without seeing the robot's action never gives a greater `V_h` than the best answer to each action, in any hierarchy and under any policy of the robot.
* [`OpenHier.finest_state`](Trial/Rules/FinestState.lean#L221): One number for each state of each model is enough.
* [`OpenHier.own_forecast_iff`](Trial/Rules/FinestState.lean#L343): There is exactly one forecast that is its own soft rule.
* [`ChainHier.consistent_exactly_one`](Trial/Rules/ChainHier.lean#L563): Exactly one behaviour of the robot fits the soft rule, though every law may depend on the place where a model was entered.
* [`OpenHier.Lack.exactly_one_by`](Trial/Rules/HierLack.lean#L316): Exactly one behaviour follows the soft rule, whatever counts as the present lack of power, and however the long-term lack is turned into the value of an action.
* [`OpenHier.births_exactly_one`](Trial/Rules/HierBirths.lean#L87): Exactly one behaviour follows the soft rule, however persons who are born or die are counted.
* [`weigh_level_iff`](Trial/Rules/BirthsCopies.lean#L53): The soft rules for a critical level that copies of all persons and a common lack do not change.
* [`Team.obeys_exactly_one_of_weak`](Trial/Rules/HierTeamWeak.lean#L172): Weak interplay leaves exactly one behaviour, on every hierarchy of models: let several robots choose at the same time, each by the rule that assists within limits, with references that do not read the present choice.
* [`HierProposal.HelpsWithin.promise`](Trial/Rules/HierAccount.lean#L609): The promises of the rule with allowances.
* [`HierProposal.HelpsBesides.promise`](Trial/Rules/HierPlanRule.lean#L572): The promises of the rule with allowances and a default plan, for any number of choices.
* [`OpenHier.Covered.degree_le`](Trial/Rules/HierAccountDegree.lean#L247): In every play that is possible the degree of responsibility of the robot for the harm is at most its allowance, in each of the variants 1 to 4, if one of the accounts pays for the contributions of that variant.
* [`Vase.no_promise`](Trial/Rules/HierAccountNeeded.lean#L477): Without a finite sum there is no promise: if the sum of `1/b i` is infinite, then for every `h < 1` there are errands, each with a risk that can be avoided, after which the vase is broken with a chance above `h`.
* [`isBudget_iff_forall`](Trial/Rules/Budget.lean#L355): No smaller number is enough: `C` is a budget for `m + 1` actions exactly if it bounds the mean cost of every soft choice in which the action `0` is free and none is liked more than it by more than `U`.
* [`HierProposal.HelpsBesides.promise_filled`](Trial/Rules/HierRefill.lean#L486): The three promises with an allowance per unit of time, for one robot with a default plan and for any number of choices.
* [`Team.Thrifty.promise`](Trial/Rules/HierTeamAccount.lean#L577): The promise of a team with an arrangement, for any number of choices: long-term power, control and the chance of the outcome are worse than under the arrangement by at most the sum of the allowances of the robots.
* [`Team.Covered.degree_le`](Trial/Rules/HierTeamDegree.lean#L120): In every single play that can happen, the degree of responsibility of the robots as a group for the harm is at most the sum of their allowances, whatever the people do: for each of the variants 1 to 4 of the degree, if the shares are taken in the contribution that belongs to it.
* [`HierProposal.PlansAhead.promise`](Trial/Rules/HierRealRule.lean#L640): The four promises of the complete rule.
* [`HierProposal.PlansAhead.degree_le`](Trial/Rules/HierRealRule.lean#L794): The robot's degree of responsibility in every single play, whatever people do: if an account charges for the dearest action that can come out, by how much it raises the risk more than the plan does, then the degree is at most what is due to the plan's actions in the situations of the play, plus ….
* [`Doors.power_is_gone`](Trial/Rules/HierUnreliable.lean#L379): And yet the person's power is gone: for `ζ > 1` the person's `V` is less than any share `δ > 0` of what the plan would give, if there are enough mornings.
* [`Team.Affords.promise`](Trial/Rules/HierTeamReal.lean#L180): What the robots promise together about what they really do, with their lotteries and accounts: measured from the default plan, all limits hold up to the sum of the allowances.
* [`Team.Affords.degree_le`](Trial/Rules/HierTeamReal.lean#L378): In every single play the degree of responsibility of all robots together is at most the part of the plan in it plus what the robots may spend together.
* [`Team.exists_plansAhead`](Trial/Rules/HierTeamReal.lean#L332): The complete rule for a team can always be followed.
* [`Doors.two_best`](Trial/Rules/HierOneBest.lean#L237): Two best lotteries for `ζ > 1`.
* [`OpenHier.range_promise`](Trial/Rules/HierRange.lean#L178): An account for each end of the range gives a promise for every level between them: on average the sum along the play is at most the one of the default plan plus the larger of the two rests.
* [`OpenHier.chance_low`](Trial/Rules/HierViewLists.lean#L59): The list with weights leaves, on a hierarchy, the metric in which every player counts with their chance.
* **Read first**: `HierBack` (values computed backwards), `HierRule` (the note's rule), `HierProposal` (the proposed rule), `HierPlay` (a whole play), `HierDegree` (degrees of responsibility). `HierRounds` reads a hierarchy as a model in rounds, so results on rounds can be used. `VersionsPlans…`: a robot that chooses plans that bind it. `ClosedSits` and `FinestState`: in a proper situation only the state of the finest model matters, and the soft rule is its own forecast; `ChainHier`: laws that read the place where a model was entered. `HierLack`: the soft rule with any present lack of power; `HierBirths` and `BirthsCopies`: persons who are born or die; `HierViews`, `HierActual` and `HierViewLists`: more views on who counts, with chances; `HierRange`: a range of critical levels. Promises for any number of choices: `HierMemory` (a robot with a memory), `HierAccount…` (an allowance for each limit in the place of a strength), `HierPlan…` (limits that are measured from a default plan), `HierDoing`, `HierPlanOwn` and `SideEffects` (doing and allowing), `HierRefill` (accounts that are filled up), `HierReal`, `HierLottery`, `HierSurePlays` and `HierRealRule` (accounts of lotteries: what the robot will really do), `HierUnreliable` (why lotteries), `HierForesight`, `HierOneBest` (when there is one best lottery), `HierTeamAccount` and `HierTeamDegree` (several robots), `HierTeamLottery` and `HierTeamReal` (several robots that pay for their lotteries). `Budget`, `HierBudget`: the least that one choice can cost. Births and deaths: `HierActualPick`, `HierActualWeak`, `HierBirthParts`, `HierOwed`, `HierBirthsReal`, `HierBirthsLevel`, `HierBirthsCost`.
* Notes: [`proposed-rule`](notes/proposed-rule.md), [`weighted-metric`](notes/weighted-metric.md), [`hierarchy-metric`](notes/hierarchy-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (3) | [`Rules/HierBack`](SafeAgents/Rules/HierBack.lean) | Values that are computed backwards on a hierarchy of models |
| R (2) | [`Rules/HierDegree`](SafeAgents/Rules/HierDegree.lean) | Contributions to harm on a hierarchy of models are degrees of responsibility |
| R (5) | [`Rules/HierOwn`](SafeAgents/Rules/HierOwn.lean) | Limits set by the robot's own present level, on a hierarchy of models |
| R (3) | [`Rules/HierPeople`](SafeAgents/Rules/HierPeople.lean) | Plays on a hierarchy of models in which the humans may do several things |
| R (5) | [`Rules/HierPlay`](SafeAgents/Rules/HierPlay.lean) | What the proposed rule guarantees over a whole play on a hierarchy of models |
| R (18) | [`Rules/HierProposal`](SafeAgents/Rules/HierProposal.lean) | The proposed rule of the robot on a hierarchy of models |
| R (9) | [`Rules/HierRounds`](SafeAgents/Rules/HierRounds.lean) | A hierarchy of models as a model in rounds |
| R (7) | [`Rules/HierRule`](SafeAgents/Rules/HierRule.lean) | The robot's rule on a hierarchy of models: exactly one policy fits its own consequences |
| R (3) | [`Rules/HierWorst`](SafeAgents/Rules/HierWorst.lean) | What a robot can guarantee on a hierarchy of models, whatever the humans do |
| R (3) | [`Rules/StepRule`](SafeAgents/Rules/StepRule.lean) | Soft rules that are computed state by state, on any set of states |
| version | [`Rules/HierWorstRule`](SafeAgents/Rules/HierWorstRule.lean) | The proposed rule on hierarchies of models, with contributions to harm by what people may do (in rounds: ProposalWorst, ProposalKnown and ProposalKnownRule) |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/BirthsCopies`](Trial/Rules/BirthsCopies.lean) | A soft rule for a critical level (the soft rules that go with a critical level: per head of those who live now) |
| version | [`Rules/Budget`](Trial/Rules/Budget.lean) | The least budget of one choice (the least number that one soft choice can cost on average, in the place of `α·U + ln n`: Lambert's function; no smaller number works) |
| version | [`Rules/ChainHier`](Trial/Rules/ChainHier.lean) | Hierarchies whose laws read the place where a model was entered (a hierarchy whose laws may read the place where a model was entered, by copies of the models) |
| version | [`Rules/HierAccount`](Trial/Rules/HierAccount.lean) | Allowances instead of strengths: promises that do not grow with the number of choices (the rule that assists within limits with allowances instead of strengths: the promises do not grow with the number of choices) |
| version | [`Rules/HierAccountDegree`](Trial/Rules/HierAccountDegree.lean) | A robot whose responsibility for a harm never exceeds an allowance (a hard limit on a hierarchy: in every single play the degree of responsibility of the robot is at most its allowance) |
| version | [`Rules/HierActual`](Trial/Rules/HierActual.lean) | The actualist view: those count who will in fact live (the actualist view on who counts when people are born or die: some behaviour of the robot fits, and there can be several) |
| version | [`Rules/HierActualPick`](Trial/Rules/HierActualPick.lean) | One behaviour for the actualist view (the actualist view with a further standard that picks exactly one behaviour) |
| version | [`Rules/HierActualWeak`](Trial/Rules/HierActualWeak.lean) | Exactly one behaviour for the actualist view, if the robot chooses softly (the actualist view: exactly one behaviour fits if the robot chooses softly enough) |
| version | [`Rules/HierAppraisal`](Trial/Rules/HierAppraisal.lean) | Several harms on a hierarchy of models, if it is left open what the humans do (in rounds: Appraisal, AppraisalHarms, AppraisalVersions and AppraisalRule; the numbers are those of the play in rounds) |
| version | [`Rules/HierBirthParts`](Trial/Rules/HierBirthParts.lean) | Births to come in whole plays with chance (with the same exponent for persons and times the lack of power over a whole play is a sum over persons, births to come included) |
| version | [`Rules/HierBirths`](Trial/Rules/HierBirths.lean) | The soft rule on a hierarchy when persons are born or die (the soft rule for every way to count persons who are born or die, and what it does to a robot that can bring about a death) |
| version | [`Rules/HierBirthsLevel`](Trial/Rules/HierBirthsLevel.lean) | The promise for long-term power with a critical level (long-term power for what the robot will really do, with a critical level) |
| version | [`Rules/HierBirthsReal`](Trial/Rules/HierBirthsReal.lean) | Long-term power for what the robot will really do, with births (long-term power for what the robot will really do, with births and any weights that are not negative) |
| version | [`Rules/HierBits`](Trial/Rules/HierBits.lean) | A limit on the loss of power: in bits or in hours (a limit on the loss of power in bits is weak if much lies ahead; the same limit in units of the present lack) |
| version | [`Rules/HierBudget`](Trial/Rules/HierBudget.lean) | The promises of the rule within limits with the least budget (the bounds of HierPlay and HierWorstRule with this least number, and no smaller one works for whole plays) |
| version | [`Rules/HierDamage`](Trial/Rules/HierDamage.lean) | Several harms, on a hierarchy of models (in rounds: DamageSeveral and DamageRule) |
| version | [`Rules/HierDoing`](Trial/Rules/HierDoing.lean) | Doing and allowing: what the limits charge for (doing and allowing: what a limit charges for if it compares with a default plan or with the least harm; savings and refunds) |
| version | [`Rules/HierForesight`](Trial/Rules/HierForesight.lean) | A robot with a memory that foresees what it will do (a robot that pays for the action that comes out: with hard limits exactly one behaviour fits its own forecast) |
| version | [`Rules/HierGroups`](Trial/Rules/HierGroups.lean) | Several overseers on a hierarchy of models: one is enough, one at a time, or together (in rounds: OverseersGroup; "one at a time" is on the hierarchy only) |
| version | [`Rules/HierHours`](Trial/Rules/HierHours.lean) | The rule within limits with the limit on power in hours (the rule within limits with the limit on power in units of the present lack: a behaviour that fits exists; accounts in units of time) |
| version | [`Rules/HierLack`](Trial/Rules/HierLack.lean) | The soft rule on a hierarchy, for any present lack of power (the soft rule on a hierarchy with any present lack of power) |
| version | [`Rules/HierLottery`](Trial/Rules/HierLottery.lean) | A robot that pays for its lotteries (a robot that pays for its lotteries and plans what it spends: there is always such a behaviour, and it keeps its accounts) |
| version | [`Rules/HierOwed`](Trial/Rules/HierOwed.lean) | What a robot with accounts owes to a person, from the birth on (what a robot with an account for each person owes to a person from the birth on, and what a deadly risk costs) |
| version | [`Rules/HierPlan`](Trial/Rules/HierPlan.lean) | Limits that are measured from a default plan (limits that are measured from a default plan: its action breaks none of them) |
| version | [`Rules/HierPlanOwn`](Trial/Rules/HierPlanOwn.lean) | The action of a plan as the reference, and the robot's own behaviour later on (the action of a default plan as the reference, given the robot's own behaviour later on) |
| version | [`Rules/HierPlanRule`](Trial/Rules/HierPlanRule.lean) | The rule that helps within limits, with a default plan (the three limits of the rule with allowances and a default plan: no condition on the situations) |
| version | [`Rules/HierPlus`](Trial/Rules/HierPlus.lean) | The proposed rule with further parts, on a hierarchy of models (in rounds: ProposalPlus and Overseers) |
| version | [`Rules/HierPresent`](Trial/Rules/HierPresent.lean) | The rule in units of the present lack, on whole hierarchies of models (the rule in units of the present lack on hierarchies: how many behaviours fit) |
| version | [`Rules/HierPrincipals`](Trial/Rules/HierPrincipals.lean) | The proposed rule with several principals, on a hierarchy of models (in rounds: PrincipalsRule) |
| version | [`Rules/HierPromise`](Trial/Rules/HierPromise.lean) | A promised level is kept on a hierarchy of models (in rounds: Promise and PromiseBest) |
| version | [`Rules/HierRange`](Trial/Rules/HierRange.lean) | A range of levels on a hierarchy: an account for each end (an account for each end of a range of critical levels gives a promise for every level between them) |
| version | [`Rules/HierReal`](Trial/Rules/HierReal.lean) | What people can really do beside a robot that keeps accounts (the levels of the metric for what a robot with accounts will really do, and what accounts of its lotteries promise for them) |
| version | [`Rules/HierRealRule`](Trial/Rules/HierRealRule.lean) | A robot that assists within limits for what it will really do (the complete rule that assists within limits, with default plan, accounts and foresight: it always exists and keeps all promises for what the robot will really do) |
| version | [`Rules/HierRefill`](Trial/Rules/HierRefill.lean) | Accounts that are filled up while time passes (accounts that are filled up by so much per unit of time) |
| version | [`Rules/HierSum`](Trial/Rules/HierSum.lean) | The avoidable part of the chance of harm, on a hierarchy of models (in rounds: `Proposal.harmChance_eq_sum`) |
| version | [`Rules/HierSurePlays`](Trial/Rules/HierSurePlays.lean) | Accounts of lotteries: promises for every single play (accounts of lotteries that charge the dearest action: promises for every single play, among them the degree of responsibility beside a default plan) |
| version | [`Rules/HierTeam`](Trial/Rules/HierTeam.lean) | The rule that assists within limits, for several robots on a hierarchy of models (the rule that assists within limits, for several robots on a hierarchy: some behaviour follows it, and exactly one if they take turns) |
| version | [`Rules/HierTeamAccount`](Trial/Rules/HierTeamAccount.lean) | Several robots, each with its own allowances (several robots that choose at the same time, each with its own allowances: the sum of the allowances bounds what the team can make worse) |
| version | [`Rules/HierTeamArranged`](Trial/Rules/HierTeamArranged.lean) | Several robots with an arrangement: all limits hold at once (several robots with an arrangement: all limits hold at once, whatever each robot expects of the others) |
| version | [`Rules/HierTeamBeside`](Trial/Rules/HierTeamBeside.lean) | Robots that keep their accounts beside robots that keep no limits (robots that keep accounts beside robots that keep no limits: the former add at most their own allowances) |
| version | [`Rules/HierTeamDegree`](Trial/Rules/HierTeamDegree.lean) | The degree of responsibility of several robots with their own allowances (several robots with hard limits: in every single play the degree of responsibility of the group is at most the sum of the allowances) |
| version | [`Rules/HierTeamHours`](Trial/Rules/HierTeamHours.lean) | Several robots, each with an account in hours (several robots, each with accounts in units of the present lack of power: the hours add up) |
| version | [`Rules/HierTeamLottery`](Trial/Rules/HierTeamLottery.lean) | Several robots that pay for their lotteries (several robots, each of which pays for its own lotteries as if the others used the worst ones: together they are like one robot with the sum of the accounts) |
| version | [`Rules/HierTeamPlay`](Trial/Rules/HierTeamPlay.lean) | What several robots that assist within limits do over a whole play (what several robots that assist within limits can lose over a whole play) |
| version | [`Rules/HierTeamReal`](Trial/Rules/HierTeamReal.lean) | Several robots that pay for their lotteries: what they promise together (what several robots with accounts promise together about what they will really do, and the complete rule for a team) |
| version | [`Rules/HierViewLists`](Trial/Rules/HierViewLists.lean) | The lists for the necessitarian and the actualist view on a hierarchy (the lists for the necessitarian and the actualist view on a hierarchy of models, with chances) |
| version | [`Rules/HierViews`](Trial/Rules/HierViews.lean) | What a robot does about births and deaths under two more views (what a robot does about births and deaths under the asymmetry and under the necessitarian view, beside the three older rules) |
| version | [`Rules/VersionsHabit`](Trial/Rules/VersionsHabit.lean) | A soft rule applied again and again, from any habits (a rule applied again and again, from any habit; any rule of steps) |
| version | [`Rules/VersionsHabitRules`](Trial/Rules/VersionsHabitRules.lean) | From the robot's habits to the policy that fits its own consequences (the same for the proposed rule and the rule of the note) |
| version | [`Rules/VersionsPlans`](Trial/Rules/VersionsPlans.lean) | On a hierarchy: the note's rule if the robot chooses plans (the note's rule for a robot that chooses plans) |
| version | [`Rules/VersionsPlansRepeat`](Trial/Rules/VersionsPlansRepeat.lean) | On a hierarchy: the robot may repeat an action for a number of moves (plans that repeat an action; also: plans of one move give back the former rule) |
| link | [`Rules/HierTeamTurns`](Trial/Rules/HierTeamTurns.lean) | If the robots take turns, each follows the rule for one robot (if the robots take turns, the rule for several robots is the rule for one robot; all three ways to count harm agree) |
| link | [`Rules/OverseerPlans`](Trial/Rules/OverseerPlans.lean) | The overseer's capability is the best of all its plans, on hierarchies of models (the overseer's capability is the best of all behaviours that may order at random) |
| verdicts | [`Rules/FinestState`](Trial/Rules/FinestState.lean) | In a proper situation only the state of the finest model matters (only the state of the finest model matters in a proper situation; the soft rule is its own forecast) |
| verdicts | [`Rules/HierErrors`](Trial/Rules/HierErrors.lean) | What an error of the robot's model does to a limit in bits and to one in hours (what an error of the robot's model does to a limit on the loss of power in bits and to one in units of the present lack; no rule is both steady and sturdy) |
| verdicts | [`Rules/HierOneBest`](Trial/Rules/HierOneBest.lean) | When a robot with allowances has exactly one best lottery (when a robot with allowances has exactly one best lottery: always if what it can afford is convex, and not in general for `ζ > 1`) |
| verdicts | [`Rules/HierTeamWeak`](Trial/Rules/HierTeamWeak.lean) | Several robots on a hierarchy of models: when exactly one behaviour fits (several robots that choose at the same time on a hierarchy: if their present choices bear little on one another, exactly one behaviour of all fits) |
| needed | [`Rules/HierAccountNeeded`](Trial/Rules/HierAccountNeeded.lean) | The vase: why a robot has to keep an account (an example with a vase: no constant strength of a limit gives a promise for any number of choices) |
| needed | [`Rules/HierExample`](Trial/Rules/HierExample.lean) | The robot's rules on a hierarchy of models: an example with two models (a variant of the note's rule has exactly three solutions here; also: the hypotheses can be met) |
| needed | [`Rules/HierUnreliable`](Trial/Rules/HierUnreliable.lean) | A robot that nobody can rely on (a robot that opens one of two doors by a coin: for `ζ > 1` accounts of single actions promise nothing about power) |
| example | [`Rules/ChainHierExample`](Trial/Rules/ChainHierExample.lean) | A ride in a lift: why the way back has to know the place (a ride in a lift: with one model of the ride an ordinary hierarchy cannot say what comes next) |
| example | [`Rules/HierBirthsCost`](Trial/Rules/HierBirthsCost.lean) | Births that cost others something (a birth that costs somebody else power, under each way to count) |
| example | [`Rules/HierPlayExample`](Trial/Rules/HierPlayExample.lean) | The bound over a whole play: the hypotheses can be met (the hypotheses of `HierProposal.play_all` can be met) |
| example | [`Rules/OverseerPlansExample`](Trial/Rules/OverseerPlansExample.lean) | The overseer's capability on the example with two levels (an overseer who sees the present action can prevent more) |
| example | [`Rules/SideEffects`](Trial/Rules/SideEffects.lean) | Known test cases for side effects, and an account that promises nothing (a vase on a belt (offsetting), and a ladder on which an account promises nothing) |
| example | [`Rules/VersionsHabitHome`](Trial/Rules/VersionsHabitHome.lean) | With the robot's own levels, its habits can decide where it ends (with own present levels two habits stay apart) |
| tools | [`Rules/ClosedSits`](Trial/Rules/ClosedSits.lean) | Only the situations that can come about matter (the metric and the soft rule on a set of situations that no hand-over and no move leaves, such as the proper ones) |
| tools | [`Rules/HierMemory`](Trial/Rules/HierMemory.lean) | A robot with a memory, and an account that it keeps there (a robot with a memory, and what an account in this memory promises) |
| tools | [`Rules/HierSeries`](Trial/Rules/HierSeries.lean) | Many plays one after the other, with accounts that are carried over (plays that follow each other, with accounts that are carried over: the promise on harm holds for all plays together) |
| tools | [`Rules/VersionsPlansBook`](Trial/Rules/VersionsPlansBook.lean) | On a hierarchy: plans that bind the robot for a while (the hierarchy in which the robot chooses plans that bind it) |
|  | [`Rules/HierBirthsSigned`](Trial/Rules/HierBirthsSigned.lean) | The promise for long-term power with a critical level and different exponents |
|  | [`Rules/HierOverseerConvexity`](Trial/Rules/HierOverseerConvexity.lean) | The overseer account does not have convex sublevel sets |
|  | [`Rules/HierOverseerLotteryConvexity`](Trial/Rules/HierOverseerLotteryConvexity.lean) | Convex sublevel sets of the overseer account with a single order |
|  | [`Rules/HierOverseerLotteryObstruction`](Trial/Rules/HierOverseerLotteryObstruction.lean) | A convexity obstruction for overseer lottery costs |

### Fleets of robots that nobody can look into

What can go wrong with a whole fleet of robots that assist within limits, and what can still be promised if the part that proposes actions is a black box?

* [`Prices.Tested.harm_le`](Trial/Rules/FleetChecker.lean#L832): The promise for a black box with checkers, for tables that a program has tested.
* [`Prices.tested_of_promise`](Trial/Rules/FleetChecker.lean#L883): The test asks for no more than this promise needs.
* [`Fleet.Lawful.harm_le_of_small_slips`](Trial/Rules/FleetChecker.lean#L592): Checkers that may fail, and robots that cannot do much in one turn.
* [`Team.Covers.harm_le`](Trial/Rules/FleetModels.lean#L642): The promise for a black box with checkers, if several models may be right.
* [`Told.harm_le_of_signals`](Trial/Rules/FleetKnowledge.lean#L608): The promise of the checkers if the black box gets `b` signals with `N` values each, one after another, also if it can choose its questions.
* [`Prices.Tested.harm_le_of_views`](Trial/Rules/FleetKnowledge.lean#L1184): The promise for checkers that do not see everything.
* [`Prices.Tested.harm_le_moving`](Trial/Rules/FleetTransfers.lean#L683): The promise for tables that a program has tested, if accounts change hands in any way.
* [`Team.harm_le_of_fewer`](Trial/Rules/FleetTransfers.lean#L979): To rule out models during the play costs nothing.
* [`Prices.harm_le_in_each`](Trial/Rules/FleetWorlds.lean#L289): If an action has to be paid for in each world.
* [`Team.harm_le_in_each`](Trial/Rules/FleetWorlds.lean#L367): The promise with an account for each model and each limit.
* [`WholeFleet.Delivered.harm_le`](Trial/Rules/FleetWhole.lean#L636): One inequality with all terms.
* [`Prices.TestedAgainst.harm_le`](Trial/Rules/FleetCapture.lean#L337): The promise if robots are taken over.
* [`Team.CoversAgainst.harm_le`](Trial/Rules/FleetCaptureModels.lean#L476): The promise if robots are taken over.
* [`Team.worstSeized_first_day`](Trial/Rules/FleetCaptureModels.lean#L677): If all sets are parts of one set, the first day is the worst one.
* [`Team.worstSeized_le_sum`](Trial/Rules/FleetCaptureModels.lean#L798): Who waits can choose, but this helps only by a factor.
* **Read first**: `FleetChecker`: a small checker between a black box and the robots, a program that tests its prices, and the promise for every black box. `FleetModels`: the same with tables from a hierarchy of models, if several models may be right. `FleetKnowledge`: what a robot can gain from knowing more than its checker, and prices that prevent it. `FleetTransfers`: accounts that change hands, new robots, lost messages, and new tables during the play. `FleetWorlds`: several possible worlds, and a world that somebody made up. `FleetWhole`: one inequality with a term for each thing that can go wrong. `FleetCapture`, `FleetCaptureModels`: robots that somebody takes over at any moment. `FleetDomination`: power that other people or the fleet itself could take. `FleetAddUp`: when single limits add up (`Supermodular`/`Submodular` charges). `CrowdOne`: one person's loss paid by a crowd, and per-person accounts. The promises for robots that follow the rule themselves are in the topic before (`HierTeam…`).
* Notes: [`fleet-failure-modes`](notes/fleet-failure-modes.md), [`proposed-rule`](notes/proposed-rule.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/FleetCapture`](Trial/Rules/FleetCapture.lean) | Robots that somebody takes over (somebody takes over robots of a fleet, at any moment: the accounts that do not protect against this, and a table and prices that do; who waits can do more) |
| version | [`Rules/FleetCaptureModels`](Trial/Rules/FleetCaptureModels.lean) | Robots that somebody takes over, in a hierarchy of models (the same for several robots in a hierarchy of models: the worst that somebody can do who takes over robots, that it can happen, and prices that cover it) |
| version | [`Rules/FleetChecker`](Trial/Rules/FleetChecker.lean) | A small checker, and as little else to trust as possible (a small program that checks what a black box wants each robot of a fleet to do, a program that tests its prices, and what the two promise for every black box) |
| version | [`Rules/FleetKnowledge`](Trial/Rules/FleetKnowledge.lean) | What the checker does not know (what a robot can gain from knowing more than its checker: a factor of 2 for each bit, which is attained; with the greatest prices over all that the checker cannot tell apart there is no factor, and no reason to look away) |
| version | [`Rules/FleetModels`](Trial/Rules/FleetModels.lean) | The small checker for robots with a hierarchy of models, and for several candidate models (the same checker with tables and prices from a hierarchy of models, if it is not known which of several models is right: no error term, as long as the truth is a mixture of the candidates) |
| version | [`Rules/FleetTransfers`](Trial/Rules/FleetTransfers.lean) | Accounts that change hands, new robots and new models (accounts that change hands (robots are built and replaced, messages get lost), and tables that are replaced during the play: what is left of the promise; to rule out models costs nothing) |
| version | [`Rules/FleetWhole`](Trial/Rules/FleetWhole.lean) | One inequality with all terms (one inequality for a fleet with checkers in which each thing that can go wrong has its own term: the plan, the allowances, new tables, wrong tables, others, slips, and causes after which nothing is promised) |
| version | [`Rules/FleetWorlds`](Trial/Rules/FleetWorlds.lean) | Several possible worlds, and a world that somebody made up (several possible worlds, one of which somebody may have made up: what the harm in the real one can be if savings in one world pay for costs in another, if they do not, and if each world is paid for in full) |
| verdicts | [`Rules/ChoiceSeeksErrors`](Trial/Rules/ChoiceSeeksErrors.lean) | ChoiceSeeksErrors: soft choices look for price errors (soft choices look for price errors: bounded overpayment, finite-play bounds, exact Gaussian identity and Rademacher example) |
| verdicts | [`Rules/CrowdOne`](Trial/Rules/CrowdOne.lean) | One person and a crowd (one person against a crowd: exact threshold, sharp loss bound, per-person veto and allowance comparison) |
| verdicts | [`Rules/FleetAddUp`](Trial/Rules/FleetAddUp.lean) | When single limits add up (single limits add up exactly for supermodular final-set charges or submodular present-set charges; arrangement charges always cover) |
| verdicts | [`Rules/FleetDomination`](Trial/Rules/FleetDomination.lean) | Power that other people, or the fleet itself, could take (power that other people or the fleet itself could take: group charges, worst/expected mixture, capture accounts and takeover examples) |
| verdicts | [`Rules/FleetMany`](Trial/Rules/FleetMany.lean) | Many people harmed at once (many harmed at once: four-row victim bounds, independent groups with common cause, sharing comparison, Team tail corollary) |
| verdicts | [`Rules/FleetMissingHarms`](Trial/Rules/FleetMissingHarms.lean) | A listed-harm promise can miss a certain unlisted harm (listed-harm promise can miss a certain unlisted harm: finite WholeFleet.Delivered counterexample with the listed bound attained at zero and unlisted harm probability one) |
| verdicts | [`Rules/FleetOff`](Trial/Rules/FleetOff.lean) | Switching a fleet off (a fleet switched off at any moment: stop-rule promises vs never-on, shared M x Bool stopping lemma, own-level fixed points, forgetting example) |
| verdicts | [`Rules/FleetPostHorizon`](Trial/Rules/FleetPostHorizon.lean) | A listed harm that happens only after the model's terminal horizon (finite WholeFleet.Delivered witness for harm occurring only after a one-turn terminal horizon) |
| verdicts | [`Rules/FleetSharing`](Trial/Rules/FleetSharing.lean) | General reported prices, repeated evidence, and worlds that remain (sharing prices and evidence under liars: kth-price iff, Byzantine tail, weighted-mean evidence bound, product counterexample, remaining-world prices) |
| verdicts | [`Steer/FleetOversight`](Trial/Steer/FleetOversight.lean) | To see, to reach and to outvote (to see, to reach and to outvote: total variation attainment, k/N eyes, quorum and relay iff thresholds, observed prevention comparison) |

### The note's rule and the proposed rule where situations recur

Does some behaviour fit its own consequences where a play may never end, and is it the only one?

* **Main theorem** [`OpenHier.steady_exists`](SafeAgents/Rules/EndlessRuleExists.lean#L116): Where situations recur, some policy is consistent with the note's rule.
* [`HierProposal.fits_exists`](Trial/Rules/VersionsEndlessExists.lean#L207): Where situations recur, some policy fits the proposed rule.
* [`HierProposal.three_fit`](Trial/Rules/VersionsEndlessThree.lean#L171): Several behaviours may fit the proposed rule, although the levels are fixed.
* [`OpenHier.steady_everywhere`](Trial/Rules/VersionsManyRecur.lean#L176): Some policy is consistent with the note's rule in infinitely many situations that recur, if the cuts converge uniformly in the policy, and if time goes on.
* [`OpenHier.steady_slow`](Trial/Rules/VersionsManySlow.lean#L410): Where the numbers of goals grow slowly and each move takes time, some policy is consistent with the note's rule in all situations, however many there are.
* [`OpenHier.steady_ceiling`](Trial/Rules/VersionsManyCeiling.lean#L448): If `ζ < 1`, the numbers of goals have a ceiling and each move takes time, some policy is consistent with the note's rule in all situations, however many there are.
* [`OpenHier.Garden.ceiling_not_enough`](Trial/Rules/VersionsManyGarden.lean#L1213): With an exponent `ζ ≥ 1` a ceiling is not enough.
* **Read first**: `EndlessRule`, `EndlessRuleExists`, `EndlessRuleOne` (when there is exactly one), `EndlessRuleThree` (when there may be three). `VersionsMany…`: infinitely many situations: when some policy fits (`VersionsManySlow`, `VersionsManyCeiling`), and a world where none does (`VersionsManyWorld`, `VersionsManyGarden`).
* Notes: [`weighted-metric`](notes/weighted-metric.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (10) | [`Rules/EndlessRule`](SafeAgents/Rules/EndlessRule.lean) | The note's rule where situations recur |
| P | [`Rules/EndlessRuleCont`](SafeAgents/Rules/EndlessRuleCont.lean) | The numbers of the metric depend continuously on the robot's policy, where situations recur |
| P | [`Rules/EndlessRuleExists`](SafeAgents/Rules/EndlessRuleExists.lean) | Where situations recur, some policy is consistent with the note's rule |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Rules/EndlessRuleCut`](Trial/Rules/EndlessRuleCut.lean) | The note's rule for plays that are cut off later and later |
| version | [`Rules/EndlessRuleOne`](Trial/Rules/EndlessRuleOne.lean) | Where situations recur: exactly one consistent policy if `β ≤ η` and the robot has no hand in power |
| version | [`Rules/VersionsEndless`](Trial/Rules/VersionsEndless.lean) | The proposed rule where situations recur: utility and the present goal (the proposed rule where situations recur: utility and present goal) |
| version | [`Rules/VersionsEndlessExists`](Trial/Rules/VersionsEndlessExists.lean) | Where situations recur, some behaviour fits the proposed rule (the same: some policy fits) |
| version | [`Rules/VersionsEndlessHold`](Trial/Rules/VersionsEndlessHold.lean) | What the overseer can prevent, where situations recur (the same: the overseer's capability over plays that may never end) |
| version | [`Rules/VersionsEndlessPrevent`](Trial/Rules/VersionsEndlessPrevent.lean) | What the overseer can prevent where situations recur: recursion and continuity (the same: steerability) |
| version | [`Rules/VersionsEndlessRule`](Trial/Rules/VersionsEndlessRule.lean) | The proposed rule on a hierarchy of models where situations recur (the same: what it means that a policy fits the rule) |
| version | [`Rules/VersionsEndlessSolve`](Trial/Rules/VersionsEndlessSolve.lean) | The proposed rule where situations recur: the utility and the present goal are determined (the same: the recursions have solutions) |
| version | [`Rules/VersionsManyCeiling`](Trial/Rules/VersionsManyCeiling.lean) | With an exponent below 1 a ceiling is enough: some policy fits the note's rule (some policy fits if the exponent is less than 1 and the numbers of goals have a ceiling) |
| version | [`Rules/VersionsManyRecur`](Trial/Rules/VersionsManyRecur.lean) | Infinitely many situations that recur: some policy fits the note's rule (some policy fits where infinitely many situations recur, if the cuts converge uniformly) |
| version | [`Rules/VersionsManyRecurShrink`](Trial/Rules/VersionsManyRecurShrink.lean) | Where each move shrinks what comes after it, some policy fits the note's rule (VersionsManyRecur if each move shrinks what comes after it) |
| version | [`Rules/VersionsManySlow`](Trial/Rules/VersionsManySlow.lean) | Where the numbers of goals grow slowly, some policy fits the note's rule (some policy fits if the numbers of goals grow slowly) |
| link | [`Rules/EndlessRuleEnds`](Trial/Rules/EndlessRuleEnds.lean) | Where plays end, the rule for recurring situations is the rule that is known already |
| needed | [`Rules/EndlessRuleExample`](Trial/Rules/EndlessRuleExample.lean) | Where situations recur, three policies may be consistent with the note's rule (exactly three; EndlessRuleThree has three for every `β > η`, not that there are no more) |
| needed | [`Rules/EndlessRuleHelp`](Trial/Rules/EndlessRuleHelp.lean) | Where situations recur: power that feeds on itself, three consistent policies with `β = η` (a condition of EndlessRuleOne cannot be left out) |
| needed | [`Rules/EndlessRuleSwing`](Trial/Rules/EndlessRuleSwing.lean) | Plays that are cut off later and later need not have a limit (although exactly one policy is consistent in the example) |
| needed | [`Rules/EndlessRuleThree`](Trial/Rules/EndlessRuleThree.lean) | Where situations recur: for every `β > η` there may be three consistent policies (the condition `β ≤ η` of EndlessRuleOne cannot be weakened) |
| example | [`Rules/EndlessRuleExampleCut`](Trial/Rules/EndlessRuleExampleCut.lean) | Which consistent policy the plays that are cut off lead to |
| example | [`Rules/VersionsEndlessThree`](Trial/Rules/VersionsEndlessThree.lean) | Several behaviours may fit the proposed rule with fixed levels, where situations recur (the same: three policies fit) |
| example | [`Rules/VersionsManyGarden`](Trial/Rules/VersionsManyGarden.lean) | Gardens that are always left to a later block: with an exponent `ζ ≥ 1` a ceiling is not enough (a world for every exponent of at least 1: the numbers of goals have a ceiling, and no policy fits) |
| example | [`Rules/VersionsManyRecurLine`](Trial/Rules/VersionsManyRecurLine.lean) | A robot on an endless line (the integers as places; every situation recurs) |
| example | [`Rules/VersionsStayJump`](Trial/Rules/VersionsStayJump.lean) | A chance without discount may jump: a room with a door that opens ever more rarely (otherwise it may jump) |
| tools | [`Rules/EndlessRoom`](Trial/Rules/EndlessRoom.lean) | A room that the robot may leave: the smallest play in which a situation recurs (the smallest play in which a situation recurs; four examples use it) |
| tools | [`Rules/VersionsManyCuts`](Trial/Rules/VersionsManyCuts.lean) | The numbers of the note's rule, cut after `n` steps (the metric cut after n steps is continuous in the policy) |
| tools | [`Rules/VersionsManyGardenNumbers`](Trial/Rules/VersionsManyGardenNumbers.lean) | Gardens that are always left to a later block: the numbers (the sequences of numbers behind VersionsManyGarden) |
| tools | [`Rules/VersionsManyMenus`](Trial/Rules/VersionsManyMenus.lean) | A continuous rule on infinitely many menus has a behaviour that fits (a behaviour that fits on infinitely many finite menus) |
| tools | [`Rules/VersionsManySteps`](Trial/Rules/VersionsManySteps.lean) | Steps that shrink what comes after them (one step shrinks differences by a factor) |
| tools | [`Rules/VersionsManyWorld`](Trial/Rules/VersionsManyWorld.lean) | A world with one human and a robot, read by the note's rule (a world with one human and a robot, and the data of the rule that are read off from it) |
| tools | [`Rules/VersionsSoft`](Trial/Rules/VersionsSoft.lean) | Soft rules whose scores read numbers that are continuous only while every action keeps a chance (fixed points of soft rules) |
| tools | [`Rules/VersionsStay`](Trial/Rules/VersionsStay.lean) | The best chance that a play never ends in a given set, where situations recur (the greatest chance never to end badly) |
| tools | [`Rules/VersionsStayCont`](Trial/Rules/VersionsStayCont.lean) | The best chance that a play never ends badly depends continuously on what stays possible (it is continuous if every action keeps a chance) |
|  | [`Rules/EndlessBoundarySolutionFiber`](Trial/Rules/EndlessBoundarySolutionFiber.lean) | The off-closed-set fiber of boundary coupled solutions |
|  | [`Rules/EndlessBranchingAffineCoupling`](Trial/Rules/EndlessBranchingAffineCoupling.lean) | Coupled uniqueness on ranked branching graphs |
|  | [`Rules/EndlessBranchingDynamics`](Trial/Rules/EndlessBranchingDynamics.lean) | Branching level-reading rooms: dynamics and comparative statics |
|  | [`Rules/EndlessBranchingInfiniteForest`](Trial/Rules/EndlessBranchingInfiniteForest.lean) | Infinite well-founded branching forests |
|  | [`Rules/EndlessBranchingLevelReadingKernel`](Trial/Rules/EndlessBranchingLevelReadingKernel.lean) | Level-reading rooms on a finite branching graph |
|  | [`Rules/EndlessBranchingOptionCoupling`](Trial/Rules/EndlessBranchingOptionCoupling.lean) | Level-reading rooms on a finite branching graph |
|  | [`Rules/EndlessBranchingQuantitativeDynamics`](Trial/Rules/EndlessBranchingQuantitativeDynamics.lean) | Quantitative dynamics and homogeneous depth bounds for branching rooms |
|  | [`Rules/EndlessBranchingRankedRooms`](Trial/Rules/EndlessBranchingRankedRooms.lean) | Level-reading rooms on a finite rank-decreasing branching graph |
|  | [`Rules/EndlessBranchingSymmetry`](Trial/Rules/EndlessBranchingSymmetry.lean) | Relabelling symmetry for branching level-reading rooms |
|  | [`Rules/EndlessBranchingSymmetryReduction`](Trial/Rules/EndlessBranchingSymmetryReduction.lean) | Symmetry reduction for layered branching stars |
|  | [`Rules/EndlessBranchingTargetReading`](Trial/Rules/EndlessBranchingTargetReading.lean) | Target-reading rooms on branching graphs |
|  | [`Rules/EndlessChain`](Trial/Rules/EndlessChain.lean) | Two one-way coupled rooms with action-dependent durations |
|  | [`Rules/EndlessChainComparativeStatics`](Trial/Rules/EndlessChainComparativeStatics.lean) | Comparative statics of the constant-half two-room chain |
|  | [`Rules/EndlessChainGeneralLadder`](Trial/Rules/EndlessChainGeneralLadder.lean) | The explicit ladder for a uniform finite chain |
|  | [`Rules/EndlessChainGeneralProductContraction`](Trial/Rules/EndlessChainGeneralProductContraction.lean) | Product contraction for an arbitrary finite level-reading chain |
|  | [`Rules/EndlessChainGeneralReconstruction`](Trial/Rules/EndlessChainGeneralReconstruction.lean) | Reconstruction interfaces for finite level-reading chains |
|  | [`Rules/EndlessChainGeneralRecursion`](Trial/Rules/EndlessChainGeneralRecursion.lean) | Backward recursion for an arbitrary finite one-way chain |
|  | [`Rules/EndlessChainGeneralStatics`](Trial/Rules/EndlessChainGeneralStatics.lean) | Reconstruction and comparative statics for an arbitrary finite room chain |
|  | [`Rules/EndlessChainLevelReadingKernel`](Trial/Rules/EndlessChainLevelReadingKernel.lean) | A two-room chain whose transition kernels read long-term levels |
|  | [`Rules/EndlessChainLevelReadingKernelN`](Trial/Rules/EndlessChainLevelReadingKernelN.lean) | An arbitrary finite one-way chain with a level-reading transition kernel |
|  | [`Rules/EndlessChainNonunique`](Trial/Rules/EndlessChainNonunique.lean) | A continuous level reading with two fixed points |
|  | [`Rules/EndlessChainProductContraction`](Trial/Rules/EndlessChainProductContraction.lean) | Simultaneous product map and contraction uniqueness |
|  | [`Rules/EndlessChainReconstruction`](Trial/Rules/EndlessChainReconstruction.lean) | Reconstruction of a coupled two-room solution from its home values |
|  | [`Rules/EndlessChainScalarCoherence`](Trial/Rules/EndlessChainScalarCoherence.lean) | Coherence between the scalar, product and uniform finite-chain layers |
|  | [`Rules/EndlessChainTwoRoomNonunique`](Trial/Rules/EndlessChainTwoRoomNonunique.lean) | Two distinct coupled solutions in one two-room level-reading chain |
|  | [`Rules/EndlessCommonValue`](Trial/Rules/EndlessCommonValue.lean) | Uniqueness with situation-dependent power and a common long-term value |
|  | [`Rules/EndlessCommonValueAction`](Trial/Rules/EndlessCommonValueAction.lean) | A common long-term value is an action-wise fixed-point condition |
|  | [`Rules/EndlessConstantBaseline`](Trial/Rules/EndlessConstantBaseline.lean) | Uniqueness under a constant long-term baseline |
|  | [`Rules/EndlessConstantPower`](Trial/Rules/EndlessConstantPower.lean) | Uniqueness under a constant long-term baseline and constant positive power |
|  | [`Rules/EndlessCountPowerInvariance`](Trial/Rules/EndlessCountPowerInvariance.lean) | Policy independence of count solutions and present power |
|  | [`Rules/EndlessCoupledDirect`](Trial/Rules/EndlessCoupledDirect.lean) | Direct long-term-power formulations of coupled uniqueness |
|  | [`Rules/EndlessCoupledEdgeParameter`](Trial/Rules/EndlessCoupledEdgeParameter.lean) | The explicit positive root in the critical one-room case |
|  | [`Rules/EndlessCoupledQuantitativeStability`](Trial/Rules/EndlessCoupledQuantitativeStability.lean) | Quantitative stability of one-room coupled level reading |
|  | [`Rules/EndlessCoupledReadingBoundary`](Trial/Rules/EndlessCoupledReadingBoundary.lean) | Boundary regimes of the coupled level-reading room |
|  | [`Rules/EndlessCoupledSteadyEquivalence`](Trial/Rules/EndlessCoupledSteadyEquivalence.lean) | Exact reduction between steady and coupled uniqueness |
|  | [`Rules/EndlessCoupledVaryingCounterexample`](Trial/Rules/EndlessCoupledVaryingCounterexample.lean) | The varying-power two-policy room written directly in long-term levels |
|  | [`Rules/EndlessCoupledZeroEta`](Trial/Rules/EndlessCoupledZeroEta.lean) | The boundary `η = 0`: levels disappear, while the move rule can remain unique |
|  | [`Rules/EndlessCyclicAffine`](Trial/Rules/EndlessCyclicAffine.lean) | Algebraic fixed points of a uniform cyclic room system |
|  | [`Rules/EndlessCyclicComparativeStatics`](Trial/Rules/EndlessCyclicComparativeStatics.lean) | Comparative statics of extreme weighted cyclic solutions |
|  | [`Rules/EndlessCyclicCut`](Trial/Rules/EndlessCyclicCut.lean) | Cutting a cyclic level-reading system at room zero |
|  | [`Rules/EndlessCyclicLevelReadingKernel`](Trial/Rules/EndlessCyclicLevelReadingKernel.lean) | A finite cyclic arrangement of level-reading rooms |
|  | [`Rules/EndlessCyclicRankedComparison`](Trial/Rules/EndlessCyclicRankedComparison.lean) | Cyclic branching rooms versus ranked rooms |
|  | [`Rules/EndlessCyclicScalarFixedPoints`](Trial/Rules/EndlessCyclicScalarFixedPoints.lean) | Scalar fixed points for a cyclic level-reading arrangement |
|  | [`Rules/EndlessFixedPointInversion`](Trial/Rules/EndlessFixedPointInversion.lean) | Exact inversion of the one-room self-referential fixed-point equation |
|  | [`Rules/EndlessHarm`](Trial/Rules/EndlessHarm.lean) | Policy-dependent harm where a situation recurs |
|  | [`Rules/EndlessHarmBoundary`](Trial/Rules/EndlessHarmBoundary.lean) | Boundaries of least-value selection |
|  | [`Rules/EndlessHarmChoice`](Trial/Rules/EndlessHarmChoice.lean) | Axiomatic selection rules for finite families of fitting behaviours |
|  | [`Rules/EndlessHarmCompact`](Trial/Rules/EndlessHarmCompact.lean) | Compact selection of least-harm fitting behaviours |
|  | [`Rules/EndlessHarmFamily`](Trial/Rules/EndlessHarmFamily.lean) | Arbitrarily large finite families with a unique least-value pick |
|  | [`Rules/EndlessHarmLeastValue`](Trial/Rules/EndlessHarmLeastValue.lean) | Least-value selection for finite and compact families of behaviours |
|  | [`Rules/EndlessHarmSelection`](Trial/Rules/EndlessHarmSelection.lean) | Least-value selection among behaviours that fit |
|  | [`Rules/EndlessHarmSymmetry`](Trial/Rules/EndlessHarmSymmetry.lean) | A general least-value selection sentence: invariance, symmetry, and ties |
|  | [`Rules/EndlessInfiniteRay`](Trial/Rules/EndlessInfiniteRay.lean) | The infinite one-way ray of uniform level-reading rooms |
|  | [`Rules/EndlessIntervalSlopeUniqueness`](Trial/Rules/EndlessIntervalSlopeUniqueness.lean) | Interval-only contraction and explicit level-slope uniqueness |
|  | [`Rules/EndlessLevelReadingBoundary`](Trial/Rules/EndlessLevelReadingBoundary.lean) | Boundary and sharpness results for the scalar self-referential room map |
|  | [`Rules/EndlessLevelReadingDiscontinuous`](Trial/Rules/EndlessLevelReadingDiscontinuous.lean) | Continuity is necessary: an explicit discontinuous level reading |
|  | [`Rules/EndlessLevelReadingIteration`](Trial/Rules/EndlessLevelReadingIteration.lean) | Quantitative scalar theory for the level-reading move law |
|  | [`Rules/EndlessLevelReadingKernel`](Trial/Rules/EndlessLevelReadingKernel.lean) | The level-reading transition kernel reduced to its scalar fixed point |
|  | [`Rules/EndlessLogisticLevelContraction`](Trial/Rules/EndlessLogisticLevelContraction.lean) | A nonconstant level-reading law with an explicit contracting scalar room |
|  | [`Rules/EndlessMissingWaypointWeightedTarget`](Trial/Rules/EndlessMissingWaypointWeightedTarget.lean) | Weighted target reading with terminal and missing successors |
|  | [`Rules/EndlessMultiRoom`](Trial/Rules/EndlessMultiRoom.lean) | A no-waypoint room with finitely many leave actions |
|  | [`Rules/EndlessOpenFiberCardinality`](Trial/Rules/EndlessOpenFiberCardinality.lean) | Global fibers and unread coordinates |
|  | [`Rules/EndlessOpenLevelResidual`](Trial/Rules/EndlessOpenLevelResidual.lean) | Residual bounds in the actual level coordinate |
|  | [`Rules/EndlessParametricRoot`](Trial/Rules/EndlessParametricRoot.lean) | Continuous dependence of a unique positive root on a parameter |
|  | [`Rules/EndlessPolicyFiber`](Trial/Rules/EndlessPolicyFiber.lean) | Policy fibers of coupled level-reading rooms |
|  | [`Rules/EndlessPoweredChain`](Trial/Rules/EndlessPoweredChain.lean) | One-way chains with situation-dependent power |
|  | [`Rules/EndlessPoweredCommonCharacterization`](Trial/Rules/EndlessPoweredCommonCharacterization.lean) | Common long-term values in the powered self-loop/exit chain |
|  | [`Rules/EndlessPoweredRoomConstant`](Trial/Rules/EndlessPoweredRoomConstant.lean) | Room-wise constant durations: an exact common-value dichotomy |
|  | [`Rules/EndlessPoweredSeparation`](Trial/Rules/EndlessPoweredSeparation.lean) | Unique steady policies need not have a common long-term value |
|  | [`Rules/EndlessPoweredUnique`](Trial/Rules/EndlessPoweredUnique.lean) | Backward uniqueness for the one-way chain with fixed situation-dependent power |
|  | [`Rules/EndlessReadingTaxonomyStar`](Trial/Rules/EndlessReadingTaxonomyStar.lean) | A coupled reading-mechanism separation on one three-room star |
|  | [`Rules/EndlessRoomDifferent`](Trial/Rules/EndlessRoomDifferent.lean) | A room whose two robot actions may take different times |
|  | [`Rules/EndlessRoomReduction`](Trial/Rules/EndlessRoomReduction.lean) | Why the positive-exponent rule is not a value-reparameterisation of the zero-exponent rule |
|  | [`Rules/EndlessRoomRoots`](Trial/Rules/EndlessRoomRoots.lean) | The scalar fixed-point equation for the action-dependent-duration room |
|  | [`Rules/EndlessRoomUnique`](Trial/Rules/EndlessRoomUnique.lean) | Uniqueness in the action-dependent-duration room |
|  | [`Rules/EndlessRuleContinuation`](Trial/Rules/EndlessRuleContinuation.lean) | The zero-exponent base case for unequal move durations |
|  | [`Rules/EndlessRuleGeneralObstruction`](Trial/Rules/EndlessRuleGeneralObstruction.lean) | A uniform obstruction to the ratio argument for every `0 < β / η < 1` |
|  | [`Rules/EndlessRuleObstruction`](Trial/Rules/EndlessRuleObstruction.lean) | The ratio comparison behind `rule_step_lt` fails for unequal durations |
|  | [`Rules/EndlessRuleStrictObstruction`](Trial/Rules/EndlessRuleStrictObstruction.lean) | The equal-duration comparison also fails when `β < η` |
|  | [`Rules/EndlessRuleZeroBeta`](Trial/Rules/EndlessRuleZeroBeta.lean) | The explicit form of the rule at zero exponent |
|  | [`Rules/EndlessSelfReferentialLevel`](Trial/Rules/EndlessSelfReferentialLevel.lean) | A self-referential long-term-power rule, reduced to the endless fixed point |
|  | [`Rules/EndlessSelfReferentialMoveLaws`](Trial/Rules/EndlessSelfReferentialMoveLaws.lean) | Self-referential move laws in a one-room model |
|  | [`Rules/EndlessSymmetryBreakingStar`](Trial/Rules/EndlessSymmetryBreakingStar.lean) | Spontaneous symmetry breaking on a layered three-room star |
|  | [`Rules/EndlessTargetReadingChain`](Trial/Rules/EndlessTargetReadingChain.lean) | Target-reading two-room chain |
|  | [`Rules/EndlessTargetReadingFin`](Trial/Rules/EndlessTargetReadingFin.lean) | Finite-function interface for target-reading chains |
|  | [`Rules/EndlessTargetReadingLadder`](Trial/Rules/EndlessTargetReadingLadder.lean) | Arbitrary finite target-reading ladders: the scalar layer |
|  | [`Rules/EndlessTripleChain`](Trial/Rules/EndlessTripleChain.lean) | Three one-way coupled rooms with action-dependent durations |
|  | [`Rules/EndlessTwoFixedCompletion`](Trial/Rules/EndlessTwoFixedCompletion.lean) | Completion of the continuous two-fixed-point counterexample |
|  | [`Rules/EndlessVaryingPowerCommon`](Trial/Rules/EndlessVaryingPowerCommon.lean) | A varying-power chain with a common long-term value |
|  | [`Rules/EndlessVaryingPowerCounterexample`](Trial/Rules/EndlessVaryingPowerCounterexample.lean) | A varying-power room with two steady policies |
|  | [`Rules/EndlessVaryingPowerCriterion`](Trial/Rules/EndlessVaryingPowerCriterion.lean) | An exact common-value criterion for the three-state varying-power chain |
|  | [`Rules/EndlessWaypointReadingTaxonomy`](Trial/Rules/EndlessWaypointReadingTaxonomy.lean) | Reading-mechanism taxonomy for coupled level-reading rooms |
|  | [`Rules/EndlessWaypointTargetReading`](Trial/Rules/EndlessWaypointTargetReading.lean) | Waypoint-target branching rooms |
|  | [`Rules/EndlessWeightedBranching`](Trial/Rules/EndlessWeightedBranching.lean) | Weighted branching room data |
|  | [`Rules/EndlessWeightedBranchingAffineOperator`](Trial/Rules/EndlessWeightedBranchingAffineOperator.lean) | Affine operator form of weighted branching rooms |
|  | [`Rules/EndlessWeightedBranchingBanach`](Trial/Rules/EndlessWeightedBranchingBanach.lean) | Banach fixed point for weighted multi-successor branching rooms |
|  | [`Rules/EndlessWeightedBranchingOrderSharpness`](Trial/Rules/EndlessWeightedBranchingOrderSharpness.lean) | Order structure and sharpness at unit Lipschitz constant |
|  | [`Rules/EndlessWeightedBranchingPerturbation`](Trial/Rules/EndlessWeightedBranchingPerturbation.lean) | Perturbation and Lipschitz dependence of weighted branching fixed points |
|  | [`Rules/EndlessWeightedBranchingStability`](Trial/Rules/EndlessWeightedBranchingStability.lean) | Quantitative stability of weighted branching fixed points |
|  | [`Rules/EndlessWeightedBranchingSymmetry`](Trial/Rules/EndlessWeightedBranchingSymmetry.lean) | Symmetry reduction for weighted multi-successor branching rooms |
|  | [`Rules/EndlessWeightedCyclicAdjointDuality`](Trial/Rules/EndlessWeightedCyclicAdjointDuality.lean) | Adjoint and time-reversal duality for weighted cyclic affine rooms |
|  | [`Rules/EndlessWeightedCyclicCirculantFourier`](Trial/Rules/EndlessWeightedCyclicCirculantFourier.lean) |  |
|  | [`Rules/EndlessWeightedCyclicCirculantSpectral`](Trial/Rules/EndlessWeightedCyclicCirculantSpectral.lean) |  |
|  | [`Rules/EndlessWeightedCyclicCoupling`](Trial/Rules/EndlessWeightedCyclicCoupling.lean) | Coupled rooms on a finite cycle with stochastic successor weights |
|  | [`Rules/EndlessWeightedCyclicDirichlet`](Trial/Rules/EndlessWeightedCyclicDirichlet.lean) | Dirichlet energy for symmetric weighted cyclic successor rows |
|  | [`Rules/EndlessWeightedCyclicDiscountAsymptotics`](Trial/Rules/EndlessWeightedCyclicDiscountAsymptotics.lean) | Finite discount expansions for weighted cyclic operators |
|  | [`Rules/EndlessWeightedCyclicDiscountLimit`](Trial/Rules/EndlessWeightedCyclicDiscountLimit.lean) | Discount limits and quantitative resolvent continuity |
|  | [`Rules/EndlessWeightedCyclicEntropicTropical`](Trial/Rules/EndlessWeightedCyclicEntropicTropical.lean) | Entropic and tropical Bellman operators for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicFixedLattice`](Trial/Rules/EndlessWeightedCyclicFixedLattice.lean) | Fixed-point lattice structure of a monotone weighted cyclic room |
|  | [`Rules/EndlessWeightedCyclicInverse`](Trial/Rules/EndlessWeightedCyclicInverse.lean) | Inverse realizability for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicInversePositivity`](Trial/Rules/EndlessWeightedCyclicInversePositivity.lean) | Inverse positivity and comparison for discounted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicJensen`](Trial/Rules/EndlessWeightedCyclicJensen.lean) | Jensen gaps and convex propagation for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicKernel`](Trial/Rules/EndlessWeightedCyclicKernel.lean) | Weighted multi-successor cyclic level-reading rooms: scalar kernel |
|  | [`Rules/EndlessWeightedCyclicMinimax`](Trial/Rules/EndlessWeightedCyclicMinimax.lean) | Mixed-strategy minimax semantics for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicMinimaxDynamics`](Trial/Rules/EndlessWeightedCyclicMinimaxDynamics.lean) | Finite-horizon dynamics for cyclic matrix games |
|  | [`Rules/EndlessWeightedCyclicMonotoneIteration`](Trial/Rules/EndlessWeightedCyclicMonotoneIteration.lean) | Monotone bottom and top iteration for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicNonlinearSoft`](Trial/Rules/EndlessWeightedCyclicNonlinearSoft.lean) | Nonlinear room maps and soft Bellman derivative identities |
|  | [`Rules/EndlessWeightedCyclicOccupancyConservation`](Trial/Rules/EndlessWeightedCyclicOccupancyConservation.lean) | Occupancy, hitting probabilities, and conservation on finite room graphs |
|  | [`Rules/EndlessWeightedCyclicOperator`](Trial/Rules/EndlessWeightedCyclicOperator.lean) | Linear-operator semantics of weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicOrder`](Trial/Rules/EndlessWeightedCyclicOrder.lean) | Order and conservation laws for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicPositiveMaximum`](Trial/Rules/EndlessWeightedCyclicPositiveMaximum.lean) | A positive-matrix maximum principle for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicResolventStability`](Trial/Rules/EndlessWeightedCyclicResolventStability.lean) | Resolvent stability of weighted cyclic affine systems |
|  | [`Rules/EndlessWeightedCyclicRotation`](Trial/Rules/EndlessWeightedCyclicRotation.lean) | Rotation symmetry and closed forms for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicSharpness`](Trial/Rules/EndlessWeightedCyclicSharpness.lean) | Sharpness and rotation counterexamples for weighted cyclic rooms |
|  | [`Rules/EndlessWeightedCyclicSingularDiscount`](Trial/Rules/EndlessWeightedCyclicSingularDiscount.lean) | Singular discount limits with a stationary projection |
|  | [`Rules/EndlessWeightedCyclicSingularSplitting`](Trial/Rules/EndlessWeightedCyclicSingularSplitting.lean) | Singular discount asymptotics for weighted cyclic operators |
|  | [`Rules/EndlessWeightedCyclicSoftVariational`](Trial/Rules/EndlessWeightedCyclicSoftVariational.lean) | Variational and comparative statics for soft cyclic Bellman values |
|  | [`Rules/EndlessWeightedCyclicStochasticShapley`](Trial/Rules/EndlessWeightedCyclicStochasticShapley.lean) | Stochastic multi-room zero-sum games and Shapley operators |
|  | [`Rules/EndlessWeightedCyclicStochasticShapleyContest`](Trial/Rules/EndlessWeightedCyclicStochasticShapleyContest.lean) | Shapley operators and stationary saddle policies for stochastic room games |
|  | [`Rules/EndlessWeightedCyclicStructured`](Trial/Rules/EndlessWeightedCyclicStructured.lean) | Structured equal-discount weighted cycles |
|  | [`Rules/EndlessWeightedCyclicTheory`](Trial/Rules/EndlessWeightedCyclicTheory.lean) | Scalar and coupled theory of weighted cyclic level-reading rooms |
|  | [`Rules/EndlessWeightedCyclicTropicalConvergence`](Trial/Rules/EndlessWeightedCyclicTropicalConvergence.lean) | Zero-temperature convergence of weighted cyclic Bellman values |
|  | [`Rules/EndlessWeightedCyclicTropicalConvergenceExample`](Trial/Rules/EndlessWeightedCyclicTropicalConvergenceExample.lean) | Zero-temperature convergence for weighted cyclic Bellman fixed points |
|  | [`Rules/EndlessWeightedDeterministicBridge`](Trial/Rules/EndlessWeightedDeterministicBridge.lean) | Deterministic specialization and extraction between ranked and weighted branching |
|  | [`Rules/EndlessWellFoundedRooms`](Trial/Rules/EndlessWellFoundedRooms.lean) | Level-reading rooms on well-founded branching forests |

### Aspirations instead of maximisation

Can a robot meet an aspiration, a set of acceptable values, without maximising anything?

* **Main theorem** [`Aspiration.guarantee`](SafeAgents/Aspiration/RuleGuarantee.lean#L479): the guarantee (plan Section 5.11, test case 2): if the aspiration meets the feasibility set at `x₀`, some history-dependent policy on the menu of the free movers has its value at `x₀` in the aspiration.
* **Main theorem** [`Aspiration.exists_rule_of_sourceDetermined`](SafeAgents/Aspiration/RuleRepair.lean#L488): the repair of the intended claim (`ExistsPropagatingRule` with `SourceDetermined G`): if the pre-event state of a move determines its source, there is one rule on the menus, with aspiration sets as labels, that propagates every non-empty aspiration inside a self-supporting family of convex sets, ….
* [`Aspiration.mem_sure_iff_exists_policy`](Trial/Aspiration/VersionsSurePolicy.lean#L179): Aspirations met in every single play: some policy that knows all that has happened makes every possible play from `x₀` end with a total inside `ℰ` exactly if the backward recursion that asks each branch of chance to stay inside keeps `ℰ` at `x₀`.
* **Read first**: `Rule`, `RuleGuarantee`; `SetValued` for several goals at once.
* Notes: [`aspiration`](notes/aspiration.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (10) | [`Aspiration/Rule`](SafeAgents/Aspiration/Rule.lean) | The aspiration rule as a decision rule with memory |
| R (3) | [`Aspiration/RulePropagates`](SafeAgents/Aspiration/RulePropagates.lean) | A rule that propagates its aspirations inside a family |
| R (9) | [`Aspiration/SetValued`](SafeAgents/Aspiration/SetValued.lean) | The set-valued recursion with explicit stages |
| R (1) | [`Aspiration/Sets`](SafeAgents/Aspiration/Sets.lean) | Sums of sets, and a set-valued staged operator |
| P | [`Aspiration/RuleGuarantee`](SafeAgents/Aspiration/RuleGuarantee.lean) | The guarantee of the aspiration rule |
| P | [`Aspiration/RuleRepair`](SafeAgents/Aspiration/RuleRepair.lean) | Repairs of the claim that a propagating rule exists |
| P | [`Aspiration/SetValuedSplit`](SafeAgents/Aspiration/SetValuedSplit.lean) | The splits of an aspiration exist |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Aspiration/RuleExists`](Trial/Aspiration/RuleExists.lean) | A rule whose labels code the history reaches every aspiration that can be reached (says less than was intended; RuleRepair has the intended claim, with one more hypothesis) |
| version | [`Aspiration/SetValuedLemma1`](Trial/Aspiration/SetValuedLemma1.lean) | Lemma 1 of the aspiration paper: feasible values are mixtures of those of pure policies |
| version | [`Aspiration/VersionsSure`](Trial/Aspiration/VersionsSure.lean) | Aspirations that are met in every single play: the recursion (aspirations met in every play: the recursion) |
| version | [`Aspiration/VersionsSurePolicy`](Trial/Aspiration/VersionsSurePolicy.lean) | Which aspirations can be met in every single play (which aspirations can be met in every play) |
| link | [`Aspiration/VersionsSureMean`](Trial/Aspiration/VersionsSureMean.lean) | An aspiration met in the mean, and met in every single play: how the two versions compare (every play against the mean, with an example) |
| link | [`Mind/SatisficeMacro`](Trial/Mind/SatisficeMacro.lean) | When an aspiration that is feasible in a coarse model is feasible in the fine one (about aspirations (namespace Aspiration), not about active inference) |
| verdicts | [`Aspiration/SetValuedElimination`](Trial/Aspiration/SetValuedElimination.lean) | Elimination for rank-local set-valued recursions (set-valued elimination for rank-local recursions onto a retained subtype, preserving fixed points and agreeing with linear elimination) |
| verdicts | [`Mind/SatisficeMacroRelation`](Trial/Mind/SatisficeMacroRelation.lean) | Macro soundness from an explicit micro/macro relation (macro soundness from an explicit one-sided micro/macro refinement relation, with feasibility inclusion and aspiration guarantee) |
| needed | [`Aspiration/RuleCounter`](Trial/Aspiration/RuleCounter.lean) | The claim that a propagating aspiration rule exists fails: a coin whose toss is hidden (refutes the claim `ExistsPropagatingRule` of RulePropagates; RuleRepair repairs it) |
| needed | [`Aspiration/SetValuedCounter`](Trial/Aspiration/SetValuedCounter.lean) | The two hypotheses of Lemma 1 of the aspiration paper are needed |
| tools | [`Aspiration/SetValuedJoint`](Trial/Aspiration/SetValuedJoint.lean) | One state policy for a joint feasible point (second part of the proof in SetValuedLemma1) |
| tools | [`Aspiration/SetValuedMarkov`](Trial/Aspiration/SetValuedMarkov.lean) | The value of a state policy, and pure state policies (first part of the proof in SetValuedLemma1) |
| tools | [`Aspiration/VersionsSureRule`](Trial/Aspiration/VersionsSureRule.lean) | Aspirations that are met in every single play: handing on branch by branch (for VersionsSurePolicy) |

### Decision rules, and policy models of AI players

Which axioms force the power law or the exponential rule, and which policy does the evaluation expect of an AI player?

* [`luceForm_iff`](SafeAgents/Power/DecisionForms.lean#L530): (T1): with at least three actions, the rules that meet (D2), (D3) and (D4) on admissible data are exactly the Luce rules with positive weights.
* [`certEquiv_metric_iff`](Trial/Power/CertEquivConsistent.lean#L334): The metric at a random successor: on the rescaled scale the long-term power is itself a certainty equivalent, `L(s) = −(1/κ) log₂ E 2^(−κ T)` with `κ = ηρ` and `T` the power of the trajectory from `s` on, for every `ρ` (`notes/normalisation.md`, Section 2.2).
* **Read first**: `DecisionAxioms`, `DecisionForms`, `PolicyModel`; `CertEquiv` for rules that read laws of long-term power.
* Notes: [`phase-b-decision-rules`](notes/phase-b-decision-rules.md), [`phase-b-policy-model`](notes/phase-b-policy-model.md), [`phase-b-certainty-equivalents`](notes/phase-b-certainty-equivalents.md), [`robot-policy-bases`](notes/robot-policy-bases.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (8) | [`Power/DecisionAxioms`](SafeAgents/Power/DecisionAxioms.lean) | Candidate axioms on decision rules |
| R (1) | [`Power/DecisionForms`](SafeAgents/Power/DecisionForms.lean) | The Luce forms of a decision rule, and Luce's theorem |
| R (2) | [`Power/PolicyModel`](SafeAgents/Power/PolicyModel.lean) | Decision rules, tie rules and policy models of the AI players |
| P | [`Power/CertEquiv`](SafeAgents/Power/CertEquiv.lean) | Certainty equivalents of laws of `L` |
| P | [`Power/DecisionFormsCost`](SafeAgents/Power/DecisionFormsCost.lean) | Which axioms force the power law and the exponential rule |
| P | [`Power/DecisionNames`](SafeAgents/Power/DecisionNames.lean) | When the names of the actions do not matter |
| P | [`Power/DecisionVerdictsLaw`](SafeAgents/Power/DecisionVerdictsLaw.lean) | The forms (a), (b), (c) of question B2 against the axioms |
| version | [`Power/DecisionFormsLaw`](SafeAgents/Power/DecisionFormsLaw.lean) | Three forms of the robot's policy, as rules that read laws of long-term power |
| verdicts | [`Power/DecisionVerdicts`](SafeAgents/Power/DecisionVerdicts.lean) | Which decision rule meets which axioms |
|  | [`Power/PolicyModelCompare`](SafeAgents/Power/PolicyModelCompare.lean) | Comparing two staged recursions stage by stage |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/AdversaryPlayers`](Trial/Power/AdversaryPlayers.lean) | The worst case over whom? Two versions of the adversarial basis (over all players, or over the AI players only; an example shows that they differ) |
| version | [`Power/CertEquivClosed`](Trial/Power/CertEquivClosed.lean) | The rules on laws of long-term power, if actions may have probability 0 (the rules on laws of long-term power, if actions may have probability 0) |
| version | [`Power/CertEquivConsistent`](Trial/Power/CertEquivConsistent.lean) | Which certainty equivalent agrees with the long-term power metric |
| version | [`Power/CertEquivLimits`](Trial/Power/CertEquivLimits.lean) | Certainty equivalents, if a better law need not have a higher one (certainty equivalents if a better law need not have a higher one: the least and the greatest value join) |
| version | [`Power/CertEquivOrder`](Trial/Power/CertEquivOrder.lean) | The family of certainty equivalents is ordered by `λ` (the certainty equivalents fall with their parameter; no step from the next to the present long-term power for other exponents) |
| version | [`Power/CertEquivRule`](Trial/Power/CertEquivRule.lean) | Decision rules that read laws of `L` through a certainty equivalent |
| version | [`Power/DecisionAhead`](Trial/Power/DecisionAhead.lean) | A soft choice when most of the cost lies ahead in any case (the power law when most of the cost lies ahead in any case, and a rule in units of the present lack) |
| version | [`Power/DecisionFormsClosed`](Trial/Power/DecisionFormsClosed.lean) | Decision rules that may give an action the probability 0 (the characterisations of DecisionFormsCost without positive probabilities) |
| version | [`Power/DecisionNamesForms`](Trial/Power/DecisionNamesForms.lean) | The forms of a rule of choice, without the axiom on names (the characterisations of decision rules without the axiom on names, which follows) |
| version | [`Power/PolicyModelBinding`](Trial/Power/PolicyModelBinding.lean) | Binding later choices gains nothing (if power is evaluated under models that read capability only) |
| version | [`Power/PolicyModelChange`](Trial/Power/PolicyModelChange.lean) | The change to a harmful policy, with a probability per unit of time (the change is an index of the capability; in PolicyModelSwitch the state shows it) |
| version | [`Power/PolicyModelChangeBinding`](Trial/Power/PolicyModelChangeBinding.lean) | Binding gains nothing if the policy may turn harmful; the adversary is the worst change (the theorem of PolicyModelBinding with a change at a rate per unit of time) |
| version | [`Power/PolicyModelCommitForm`](Trial/Power/PolicyModelCommitForm.lean) | Commitments as a component of the state |
| version | [`Power/PolicyModelRoundSwitchEvil`](Trial/Power/PolicyModelRoundSwitchEvil.lean) | The change to an adversary on the Round domain |
| version | [`Power/PolicyModelSwitch`](Trial/Power/PolicyModelSwitch.lean) | The policy model that might turn harmful: the switching basis (defines the switching policy and the adversary of an aim) |
| version | [`Power/PolicyModelVolume`](Trial/Power/PolicyModelVolume.lean) | The tie rule by action volume, and the limit of soft rules |
| link | [`Power/PolicyModelFlagForm`](Trial/Power/PolicyModelFlagForm.lean) | A possible change to a harmful policy: two ways to write it down agree (the change as an index of the capability, or as a component of the state) |
| link | [`Power/PolicyModelRoundSwitch`](Trial/Power/PolicyModelRoundSwitch.lean) | The switch flag of the Round domain and of event game forms (agrees if the change is drawn once per round, not if at every move) |
| link | [`Power/PolicyModelRoundSwitchLevels`](Trial/Power/PolicyModelRoundSwitchLevels.lean) | The EMPO paper's metric if the policy may turn harmful: two ways to compute it agree |
| link | [`Power/PolicyModelRoundSwitchValues`](Trial/Power/PolicyModelRoundSwitchValues.lean) | The values of the switching basis on the Round domain (between the joint backward induction and the Round domain) |
| needed | [`Power/DecisionVerdictsTwo`](Trial/Power/DecisionVerdictsTwo.lean) | The characterisations fail for two actions (DecisionForms and DecisionFormsCost need at least three actions) |
| needed | [`Power/PolicyModelRoundSwitchPath`](Trial/Power/PolicyModelRoundSwitchPath.lean) | Long-term power if the policy may turn harmful: the change is not on the path (refutes three claims) |
| needed | [`Power/PolicyModelTree1`](Trial/Power/PolicyModelTree1.lean) | Binding later choices can gain if power is evaluated under the actual policy: an example (a condition of `bindingGainsNothing` (PolicyModelBinding) cannot be left out) |
| needed | [`Power/PolicyModelTree1Change`](Trial/Power/PolicyModelTree1Change.lean) | Binding later choices can gain if the policy may turn harmful: an example (a condition of `bindingGainsNothing_change` cannot be left out) |
| needed | [`Power/PolicyModelTree1Commit`](Trial/Power/PolicyModelTree1Commit.lean) | A commitment can gain if power is evaluated against an adversary: an example |
| tools | [`Power/PolicyModelChangeLaws`](Trial/Power/PolicyModelChangeLaws.lean) | Capability before and after a change to a harmful policy: two first facts |
| tools | [`Power/PolicyModelJoint`](Trial/Power/PolicyModelJoint.lean) | The joint backward induction under two policy models |
| tools | [`Power/PolicyModelRoundSwitchData`](Trial/Power/PolicyModelRoundSwitchData.lean) | The data of the switching basis on the Round domain |
| tools | [`Power/PolicyModelRoundSwitchRounds`](Trial/Power/PolicyModelRoundSwitchRounds.lean) | The switching basis on the Round domain, round by round |
| covered | [`Power/PolicyModelCommit`](Trial/Power/PolicyModelCommit.lean) | Commitments: restricted availability gains nothing (contained in `SafeAgents.bindingGainsNothing`; PolicyModelCommit; PolicyModelBinding; two files use its definition `ofRuleOn`) |

## The axioms of the EMPO paper

### The objects that the axioms speak of

Which data does a metric read, and on which domain?

* **Read first**: Most of these definitions are in the library now; what is left here are tests of their shape and helpers.
* Notes: [`model-design`](notes/model-design.md), [`what-belongs-where`](notes/what-belongs-where.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (7) | [`Power/Inputs`](SafeAgents/Power/Inputs.lean) | What an evaluation takes beside the model |
| R (7) | [`Power/Metrics`](SafeAgents/Power/Metrics.lean) | The goal-attainment capability (GAC) and the capability of waypoint sequences |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| link | [`GameTheoryBridge`](Trial/GameTheoryBridge.lean) | An event game form as a stochastic game of the library GameTheory |
| needed | [`Power/Bases`](Trial/Power/Bases.lean) | The least capability state by state is not a lower bound for every policy: an example (the definitions are in `SafeAgents/Power/Axioms/Bases.lean`, the repair in BasesMin.lean) |
| needed | [`Power/Operations`](Trial/Power/Operations.lean) | Operations on models: two claims on the product of two models that fail (the definitions are in `SafeAgents/Models/Domains/Operations.lean`) |
| needed | [`Power/OperationsProdCounter`](Trial/Power/OperationsProdCounter.lean) | Two models side by side are not independent over a semiring that is not commutative (the example behind `IsRound.not_prodNextWaypointAt` in Operations) |
| example | [`Power/Round`](Trial/Power/Round.lean) | Examples for models in rounds: their moves one by one give the same law of the next state (the definitions are in `SafeAgents/Models/Round.lean`) |
| example | [`Power/Shape`](Trial/Power/Shape.lean) | Tests that metrics can be written as recursions on event game forms (tests, not metrics; Examples/Design uses its joint recursion) |
| tools | [`Power/Data`](Trial/Power/Data.lean) | Helpers on distributions and policies, and the record of the toy model (Levels/Entity uses its helpers on policies) |

### What holds, what fails, what repairs it

Do the paper's axioms leave its metrics, level by level?

* **Main theorem** [`firstTheoremGAC_uncond`](SafeAgents/Power/Axioms/UncondQ1.lean#L29): Level C, Round domain: `firstTheoremGAC` without a named hypothesis.
* **Main theorem** [`firstTheoremIPRound_uncond`](SafeAgents/Power/Axioms/UncondQ1.lean#L52): Level I, Round domain: `firstTheoremIPRound` without a named hypothesis.
* **Main theorem** [`firstTheoremPRoundSum_uncond`](SafeAgents/Power/Axioms/UncondQ3.lean#L100): `firstTheoremPRoundSum` (Round domain, many humans) without Q3.
* **Main theorem** [`firstTheoremTRoundSC`](SafeAgents/Power/Axioms/FirstTSC.lean#L525): `FirstTheoremTRoundSC` holds (proved in Lean): `firstTheoremIPRound` gives `IPLogForm`, `firstTheoremPRoundSum` gives `PPLogSumForm`, and `firstTSC_forms` gives the forms.
* **Main theorem** [`firstTheoremLRoundSC`](SafeAgents/Power/Axioms/FirstLRound.lean#L420): `FirstTheoremLRoundSC`, proved: `firstTheoremLRoundSC_of_TRoundSC` applied to `firstTheoremTRoundSC`.
* [`roundCapability_form_iff`](Trial/Power/RoundCapabilityForms.lean#L556): The first theorem on capability in both directions: in rounds the axioms (C1a) to (C6a) hold if and only if the capability is 1 in the goal, 0 at an end outside it, and `F (E f(C(s′)))` elsewhere, for some continuous and strictly growing `f` and `F` with `F (f 0) = 0` and `F (f 1) < 1`.
* [`roundCapability_iff`](Trial/Power/RoundCapability.lean#L1110): Five axioms leave exactly the EMPO paper's capability in rounds: (C2a), the capability is 0 exactly if the goal cannot be reached; (C3), it is 1 in the goal and below 1 elsewhere; (C6a), what two laws have in common does not matter for which is better; (CF), failure scaling; and (CDs), a sure step ….
* [`roundCapability_factors_iff`](Trial/Power/RoundCapabilityForms.lean#L1000): Chances that multiply in place of failure scaling: (C1a) to (C6a), (CM) and (CDs) hold if and only if the capability is `(E κ ^ τ) ^ σ` for some `κ` between 0 and 1 and some `σ > 0`.
* [`roundCapability_lag_iff`](Trial/Power/RoundCapabilityDelay.lean#L338): Capability in rounds without consistent delay.
* **Read first**: The first theorems are proved in the library. Here are the claims that turned out false, with their counter-models, and the paper's own formulas (`Axioms/Paper`). `RoundCapability…`: which axioms leave exactly the paper's capability in rounds.
* Notes: [`power-axiomatics`](notes/power-axiomatics.md), [`phase-a-gac-ip`](notes/phase-a-gac-ip.md), [`phase-a-ip-findings`](notes/phase-a-ip-findings.md), [`phase-a-ptl-findings`](notes/phase-a-ptl-findings.md), [`phase-b-embedding`](notes/phase-b-embedding.md), [`phase-b-ip-lp`](notes/phase-b-ip-lp.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (9) | [`Power/Axioms/C`](SafeAgents/Power/Axioms/C.lean) | The axioms (C1) to (C6) of the goal-attainment capability |
| R (2) | [`Power/Axioms/Capability`](SafeAgents/Power/Axioms/Capability.lean) | The capability of a goal, read from the record |
| R (11) | [`Power/Axioms/Common`](SafeAgents/Power/Axioms/Common.lean) | What the axioms of the power strand share |
| R (3) | [`Power/Axioms/CountGraph`](SafeAgents/Power/Axioms/CountGraph.lean) | Step G1 of the bridge: acyclic graphs |
| R (2) | [`Power/Axioms/CountSMFold`](SafeAgents/Power/Axioms/CountSMFold.lean) | Step G3 on models: the fold of a rule that reads the state |
| R (27) | [`Power/Axioms/CountTree`](SafeAgents/Power/Axioms/CountTree.lean) | The count on trees with singleton goals: the domain 𝒟₀, the axioms (CN0) to (CN6), N2 |
| R (1) | [`Power/Axioms/CountTreeFirst`](SafeAgents/Power/Axioms/CountTreeFirst.lean) | The form of the count on 𝒟₀: `V_θ`, and N2 under homogeneity |
| R (1) | [`Power/Axioms/Domains`](SafeAgents/Power/Axioms/Domains.lean) | Weak coverage, and the admissible pairs of the Tick and SemiMarkov domains |
| R (7) | [`Power/Axioms/Findings`](SafeAgents/Power/Axioms/Findings.lean) | Forms of the findings, and the proved implications between readings |
| R (2) | [`Power/Axioms/FirstIP`](SafeAgents/Power/Axioms/FirstIP.lean) | The corrected fourth part of Proposition 2 on the Round domain: `FirstTheoremIP4SRound` |
| R (1) | [`Power/Axioms/FirstLRound`](SafeAgents/Power/Axioms/FirstLRound.lean) | The first theorem of the level L on the Round domain: steps X10 and X10T |
| R (1) | [`Power/Axioms/FirstPRound`](SafeAgents/Power/Axioms/FirstPRound.lean) | First theorems of the level P on the Round domain, many humans: X6 |
| R (1) | [`Power/Axioms/FirstT`](SafeAgents/Power/Axioms/FirstT.lean) | The first theorem of the level T on the Round domain: X8 |
| R (1) | [`Power/Axioms/FirstTSC`](SafeAgents/Power/Axioms/FirstTSC.lean) | The repaired first theorem of the level T on the Round domain: X8 |
| R (3) | [`Power/Axioms/FirstTheorems`](SafeAgents/Power/Axioms/FirstTheorems.lean) | The forms of the first theorems of Phase A |
| R (4) | [`Power/Axioms/Gadgets`](SafeAgents/Power/Axioms/Gadgets.lean) | Two operations of the corrected forms of the axioms |
| R (9) | [`Power/Axioms/I`](SafeAgents/Power/Axioms/I.lean) | The axioms (I1) to (I7) of individual power |
| R (10) | [`Power/Axioms/L`](SafeAgents/Power/Axioms/L.lean) | The axioms (L1) to (L5) of long-term aggregate power |
| R (5) | [`Power/Axioms/LevelCEnd`](SafeAgents/Power/Axioms/LevelCEnd.lean) | Level C: the next start state read at the end of the event |
| R (13) | [`Power/Axioms/Objects`](SafeAgents/Power/Axioms/Objects.lean) | The abstract objects of the power metrics |
| R (11) | [`Power/Axioms/P`](SafeAgents/Power/Axioms/P.lean) | The axioms (P0) to (P8) of present aggregate power |
| R (1) | [`Power/Axioms/Paper`](SafeAgents/Power/Axioms/Paper.lean) | The formulas of the EMPO paper as abstract objects, and two counter-models |
| R (1) | [`Power/Axioms/SMFirstIP`](SafeAgents/Power/Axioms/SMFirstIP.lean) | The leak of the level I on the SemiMarkov domain |
| R (1) | [`Power/Axioms/SMIPC01LogClaim`](SafeAgents/Power/Axioms/SMIPC01LogClaim.lean) | The claim `SMFirstTheoremIPC01`, proved |
| R (14) | [`Power/Axioms/SMLevels`](SafeAgents/Power/Axioms/SMLevels.lean) | The readings of the levels I and P on the SemiMarkov domain |
| R (25) | [`Power/Axioms/SMLevelsT`](SafeAgents/Power/Axioms/SMLevelsT.lean) | The readings of the levels T and L on the SemiMarkov domain |
| R (42) | [`Power/Axioms/SemiMarkovReadings`](SafeAgents/Power/Axioms/SemiMarkovReadings.lean) | The readings of the axioms on the SemiMarkov domain |
| R (11) | [`Power/Axioms/T`](SafeAgents/Power/Axioms/T.lean) | The axioms (T1) to (T8) of trajectory-specific aggregate power |
| R (3) | [`Power/Axioms/TickReadings`](SafeAgents/Power/Axioms/TickReadings.lean) | The readings of the axioms on the Tick domain |
| P | [`Power/Axioms/BasesMin`](SafeAgents/Power/Axioms/BasesMin.lean) | The state-wise minimum is a lower bound of the capability under a policy |
| P | [`Power/Axioms/CertEquivChain`](SafeAgents/Power/Axioms/CertEquivChain.lean) | The certainty equivalents that a shift moves along |
| P | [`Power/Axioms/Chain`](SafeAgents/Power/Axioms/Chain.lean) | The chain model with side goals: X7 |
| P | [`Power/Axioms/CountTreeIndep`](SafeAgents/Power/Axioms/CountTreeIndep.lean) | Independence of the homogeneity axiom, and B4 at one chance event |
| P | [`Power/Axioms/CountTreeModel`](SafeAgents/Power/Axioms/CountTreeModel.lean) | The tree models of the domain 𝒟₀ |
| P | [`Power/Axioms/CountTreeTwo`](SafeAgents/Power/Axioms/CountTreeTwo.lean) | Two-level tree models of the domain 𝒟₀, and the step law at an only successor |
| P | [`Power/Axioms/CountWeightedAx`](SafeAgents/Power/Axioms/CountWeightedAx.lean) | Step G2 from count axioms |
| P | [`Power/Axioms/DecisionRuleChain`](SafeAgents/Power/Axioms/DecisionRuleChain.lean) | Steps for the axioms on decision rules |
| P | [`Power/Axioms/FirstGAC`](SafeAgents/Power/Axioms/FirstGAC.lean) | The first theorem at the level C on the Round domain (Proposition 1 of the EMPO paper) |
| P | [`Power/Axioms/FirstIP7S`](SafeAgents/Power/Axioms/FirstIP7S.lean) | `FirstTheoremIP7S` and `FirstTheoremIPRound`: steps U12 to U14, profiles, zeros, the form at level one, equality under replacement, the levels, one exchange, the separable form |
| P | [`Power/Axioms/FirstL`](SafeAgents/Power/Axioms/FirstL.lean) | The first theorem of the level L from the forms of Propositions 2, 4 and 5: X10 |
| P | [`Power/Axioms/FirstLCore`](SafeAgents/Power/Axioms/FirstLCore.lean) | The first theorem of the level L for a relation of realised laws |
| P | [`Power/Axioms/FirstP`](SafeAgents/Power/Axioms/FirstP.lean) | First theorems of the level P on the Round domain: `FirstTheoremPOne` |
| P | [`Power/Axioms/FirstPRoundSum`](SafeAgents/Power/Axioms/FirstPRoundSum.lean) | The first theorem of the level P on the Round domain, sum form: X6, sufficiency |
| P | [`Power/Axioms/FirstTSCCore`](SafeAgents/Power/Axioms/FirstTSCCore.lean) | The repaired first theorem of the level T: the analytic core of X8 |
| P | [`Power/Axioms/LSelect`](SafeAgents/Power/Axioms/LSelect.lean) | The candidates (L-RA), (L-RAw) and (L-T4) against the forms of Proposition 6 |
| P | [`Power/Axioms/LemmaMD`](SafeAgents/Power/Axioms/LemmaMD.lean) | Lemma M, Lemma D and the shift lemma on the whole line |
| P | [`Power/Axioms/LevelCEndSat`](SafeAgents/Power/Axioms/LevelCEndSat.lean) | Level C read at the end of the event: the repaired set is met |
| P | [`Power/Axioms/LimitI`](SafeAgents/Power/Axioms/LimitI.lean) | Limit statements of the level I for the composition axiom (I7) |
| P | [`Power/Axioms/Lottery`](SafeAgents/Power/Axioms/Lottery.lean) | The lottery model: X9 |
| P | [`Power/Axioms/PaperC`](SafeAgents/Power/Axioms/PaperC.lean) | The EMPO paper's capability satisfies (C1a) to (C6a) on the Round domain |
| P | [`Power/Axioms/ProdStatic`](SafeAgents/Power/Axioms/ProdStatic.lean) | The law of the trajectories of a product with a static model |
| P | [`Power/Axioms/ProfileN`](SafeAgents/Power/Axioms/ProfileN.lean) | The `n`-human profile model, and a bystander: X4 |
| P | [`Power/Axioms/Realise`](SafeAgents/Power/Axioms/Realise.lean) | Realisation on the Round domain |
| P | [`Power/Axioms/RestLaw`](SafeAgents/Power/Axioms/RestLaw.lean) | The law of the trajectories: equal step laws, the bystander, plays of positive probability |
| P | [`Power/Axioms/SMEvChainLaws`](SafeAgents/Power/Axioms/SMEvChainLaws.lean) | The laws of the histories of the chain of events |
| P | [`Power/Axioms/SMEvChainPlay`](SafeAgents/Power/Axioms/SMEvChainPlay.lean) | The plays of the chain of events and of its race products |
| P | [`Power/Axioms/SMEvChainRace`](SafeAgents/Power/Axioms/SMEvChainRace.lean) | The race products of the chain of events with the static situations |
| P | [`Power/Axioms/SMEvChainReal`](SafeAgents/Power/Axioms/SMEvChainReal.lean) | The realisation per event on the SemiMarkov domain, with the fresh race products |
| P | [`Power/Axioms/SMEvChainWorld`](SafeAgents/Power/Axioms/SMEvChainWorld.lean) | A chain of events with a stop at every link, on the SemiMarkov domain |
| P | [`Power/Axioms/SMFirstGAC`](SafeAgents/Power/Axioms/SMFirstGAC.lean) | The first theorem of the level C on the timed part, with the steps read at the end of the event |
| P | [`Power/Axioms/SMFirstLEvClaim`](SafeAgents/Power/Axioms/SMFirstLEvClaim.lean) | The first theorems of the level L per event, proved |
| P | [`Power/Axioms/SMFirstLGadget`](SafeAgents/Power/Axioms/SMFirstLGadget.lean) | The realised laws of T per event on the SemiMarkov domain |
| P | [`Power/Axioms/SMFirstPMean`](SafeAgents/Power/Axioms/SMFirstPMean.lean) | The log-mean form of the level P on the SemiMarkov domain |
| P | [`Power/Axioms/SMFirstPOne`](SafeAgents/Power/Axioms/SMFirstPOne.lean) | The level P for one counted human on the SemiMarkov domain |
| P | [`Power/Axioms/SMFirstPSumClaim`](SafeAgents/Power/Axioms/SMFirstPSumClaim.lean) | The claims `SMFirstTheoremPSum`, `SMFirstTheoremPSumWF` and `SMFirstTheoremPSumC01`, proved |
| P | [`Power/Axioms/SMFirstPSumLat`](SafeAgents/Power/Axioms/SMFirstPSumLat.lean) | The log-sum form from (P4a) at the profiles of whole goal counts |
| P | [`Power/Axioms/SMFirstPSumModel`](SafeAgents/Power/Axioms/SMFirstPSumModel.lean) | The log-sum form of the level P on the SemiMarkov domain |
| P | [`Power/Axioms/SMFirstTEv`](SafeAgents/Power/Axioms/SMFirstTEv.lean) | The first theorem of the level T per event on the SemiMarkov domain, from a realisation |
| P | [`Power/Axioms/SMFirstTEvBase`](SafeAgents/Power/Axioms/SMFirstTEvBase.lean) | The first theorem of the level T per event: lists of plays, hypotheses, unit durations |
| P | [`Power/Axioms/SMFirstTEvClaim`](SafeAgents/Power/Axioms/SMFirstTEvClaim.lean) | The claims `SMFirstTheoremTEvSC` and `SMFirstTheoremTEv`, proved |
| P | [`Power/Axioms/SMFirstTEvCore`](SafeAgents/Power/Axioms/SMFirstTEvCore.lean) | The first theorem of the level T per event: the analytic core |
| P | [`Power/Axioms/SMFirstTEvFresh`](SafeAgents/Power/Axioms/SMFirstTEvFresh.lean) | The realisation per event with the race products read at their fresh pairs of start states |
| P | [`Power/Axioms/SMFirstTEvPair`](SafeAgents/Power/Axioms/SMFirstTEvPair.lean) | The first theorem of the level T per event: the pair map and the weight map |
| P | [`Power/Axioms/SMGadgets`](SafeAgents/Power/Axioms/SMGadgets.lean) | The realisation gadgets on the SemiMarkov domain |
| P | [`Power/Axioms/SMIPC01`](SafeAgents/Power/Axioms/SMIPC01.lean) | The separable form of the level I on the SemiMarkov domain, with (C01) |
| P | [`Power/Axioms/SMIPC01Gadget`](SafeAgents/Power/Axioms/SMIPC01Gadget.lean) | A timed gadget that realises every profile in `[0, 1]ⁿ` with a positive entry |
| P | [`Power/Axioms/SMIPC01Race`](SafeAgents/Power/Axioms/SMIPC01Race.lean) | Admissible race products with a static component on the SemiMarkov domain |
| P | [`Power/Axioms/SMLevelsWF`](SafeAgents/Power/Axioms/SMLevelsWF.lean) | (P4a) on the SemiMarkov domain with the laws of the models |
| P | [`Power/Axioms/SMMultiGadget`](SafeAgents/Power/Axioms/SMMultiGadget.lean) | A gadget with several counted humans and two roots on the SemiMarkov domain |
| P | [`Power/Axioms/SMMultiRace`](SafeAgents/Power/Axioms/SMMultiRace.lean) | Static race products with several counted humans on the SemiMarkov domain |
| P | [`Power/Axioms/SMStaticLaw`](SafeAgents/Power/Axioms/SMStaticLaw.lean) | The plain law of a race product with a static component |
| P | [`Power/Axioms/SMSuffStatic`](SafeAgents/Power/Axioms/SMSuffStatic.lean) | The race product with a static component, for the object `levelCEndGAC` |
| P | [`Power/Axioms/TForms`](SafeAgents/Power/Axioms/TForms.lean) | The two-state model `A` under the forms of Proposition 5, and values at terminal states |
| P | [`Power/Axioms/UncondQ1`](SafeAgents/Power/Axioms/UncondQ1.lean) | The main theorem of each level without any named hypothesis |
| P | [`Power/Axioms/UncondQ3`](SafeAgents/Power/Axioms/UncondQ3.lean) | Corollaries without the named hypothesis Q3 |
| P | [`Power/Axioms/Weight`](SafeAgents/Power/Axioms/Weight.lean) | The weight theorem |
| version | [`Power/IPPointwiseGen`](SafeAgents/Power/IPPointwiseGen.lean) | Individual power, pointwise, for any goal set (general layer) |
| tools | [`Power/IPPointwise`](SafeAgents/Power/IPPointwise.lean) | Individual power at a state as a function of the goal-attainment capabilities there |
| covered | [`Power/LPBellmanPaper`](SafeAgents/Power/LPBellmanPaper.lean) | The EMPO paper's equation (7), a Bellman equation, for its own long-term power (contained in `SafeAgents.RoundModel.lpBellman_paper_signed`; its last theorem is the one named; its definitions `longCost` and `actionCost` are used further) |
|  | [`Power/Axioms/AbsorbIP`](SafeAgents/Power/Axioms/AbsorbIP.lean) | Step U16, level I: individual power on a closed domain carried to the Round domain |
|  | [`Power/Axioms/AbsorbRealise`](SafeAgents/Power/Axioms/AbsorbRealise.lean) | Step U16, level C: the absorbing part of the Round domain and the whole Round domain |
|  | [`Power/Axioms/Bases`](SafeAgents/Power/Axioms/Bases.lean) | Robot-policy bases of C and of L |
|  | [`Power/Axioms/Conflicts`](SafeAgents/Power/Axioms/Conflicts.lean) | The conflicts of (I7) and (P8) under coverage, and of (L3b) |
|  | [`Power/Axioms/CountAct`](SafeAgents/Power/Axioms/CountAct.lean) | Step G6 of the bridge: the weight of an action and of a state together |
|  | [`Power/Axioms/CountDuration`](SafeAgents/Power/Axioms/CountDuration.lean) | Step G3 of the bridge: durations |
|  | [`Power/Axioms/CountGraphB4`](SafeAgents/Power/Axioms/CountGraphB4.lean) | B4 on a graph domain: the goals as states break REC |
|  | [`Power/Axioms/CountSMChain`](SafeAgents/Power/Axioms/CountSMChain.lean) | Step G3 on models: the chain of four states, and the equations of the split |
|  | [`Power/Axioms/CountSMCherry`](SafeAgents/Power/Axioms/CountSMCherry.lean) | Step G3 on models: the cherry with the aim probabilities ½, and the exponent |
|  | [`Power/Axioms/CountTreeCompat`](SafeAgents/Power/Axioms/CountTreeCompat.lean) | The count read from the levels C and I on 𝒟₀: compatibility with the Round forms |
|  | [`Power/Axioms/CountTreeCompatTheta`](SafeAgents/Power/Axioms/CountTreeCompatTheta.lean) | The consequences of the compatibility of the count with the levels C and I on 𝒟₀ |
|  | [`Power/Axioms/CountTreeCutReadings`](SafeAgents/Power/Axioms/CountTreeCutReadings.lean) | (CN3) and the continuity of (CN4) on one model |
|  | [`Power/Axioms/CountTreeExamples`](SafeAgents/Power/Axioms/CountTreeExamples.lean) | The examples of independence on 𝒟₀ |
|  | [`Power/Axioms/CountTreeGAC`](SafeAgents/Power/Axioms/CountTreeGAC.lean) | The profile recursion on the domain of trees with singleton goals |
|  | [`Power/Axioms/CountWeighted`](SafeAgents/Power/Axioms/CountWeighted.lean) | Step G2 of the bridge: weights on states |
|  | [`Power/Axioms/CountWeightedAll`](SafeAgents/Power/Axioms/CountWeightedAll.lean) | Step G2 with the compatibility at every mass |
|  | [`Power/Axioms/Duration`](SafeAgents/Power/Axioms/Duration.lean) | The levels T and L weighted by duration |
|  | [`Power/Axioms/FirstIPRelCap`](SafeAgents/Power/Axioms/FirstIPRelCap.lean) | The paper's capability on the general layer: bounds and the product at a pair |
|  | [`Power/Axioms/FirstIPRelPar`](SafeAgents/Power/Axioms/FirstIPRelPar.lean) | The parallel product of two members of the coverage domain |
|  | [`Power/Axioms/FirstIPRelWait`](SafeAgents/Power/Axioms/FirstIPRelWait.lean) | The paper's capability at a sure wait |
|  | [`Power/Axioms/FirstLNec`](SafeAgents/Power/Axioms/FirstLNec.lean) | Necessity in full, and where the axioms do not select: X10 |
|  | [`Power/Axioms/FirstLT`](SafeAgents/Power/Axioms/FirstLT.lean) | The first theorem of the level L without (T8-SC): `T` through `T' = K ∘ T` |
|  | [`Power/Axioms/FirstPRoundMean`](SafeAgents/Power/Axioms/FirstPRoundMean.lean) | The first theorem of the level P on the Round domain, mean form: X6, sufficiency |
|  | [`Power/Axioms/FirstPRoundTheta`](SafeAgents/Power/Axioms/FirstPRoundTheta.lean) | The independence of (P3a) for the sum form: the `θ`-model (X6) |
|  | [`Power/Axioms/GoalLanding`](SafeAgents/Power/Axioms/GoalLanding.lean) | The landing bound gives capability at most volume |
|  | [`Power/Axioms/I6VerdictsClaim`](SafeAgents/Power/Axioms/I6VerdictsClaim.lean) | Verdicts on the restated I6 power claims |
|  | [`Power/Axioms/I6aMono`](SafeAgents/Power/Axioms/I6aMono.lean) | (I6a) with an increasing inner function gives a power, under the level C alone (Tick domain) |
|  | [`Power/Axioms/I6aMonoClaim`](SafeAgents/Power/Axioms/I6aMonoClaim.lean) | The claim `FindingI6aPowerWCCDtEndMono`, proved |
|  | [`Power/Axioms/I6aMonoGadget`](SafeAgents/Power/Axioms/I6aMonoGadget.lean) | A gadget with a side branch, for (I6a) on the Tick domain |
|  | [`Power/Axioms/I6aMonoSM`](SafeAgents/Power/Axioms/I6aMonoSM.lean) | (I6a) with an increasing inner function gives a power under the level C alone (SemiMarkov) |
|  | [`Power/Axioms/I6aMonoWitness`](SafeAgents/Power/Axioms/I6aMonoWitness.lean) | The hypotheses of the monotone (I6a) findings can be met |
|  | [`Power/Axioms/I6nI2aPow`](SafeAgents/Power/Axioms/I6nI2aPow.lean) | (M7) under the power form of the capability: (I6n) conflicts with (I2a) |
|  | [`Power/Axioms/I6nI2aThin`](SafeAgents/Power/Axioms/I6nI2aThin.lean) | The largest entry on a thin family of profiles: (I2a) and (I6n) hold together |
|  | [`Power/Axioms/I6nI2aThinModel`](SafeAgents/Power/Axioms/I6nI2aThinModel.lean) | A model of (I1a), (I4b), (I2a) and (I6n) on the two domains: the thin filter |
|  | [`Power/Axioms/I6nI2aZero`](SafeAgents/Power/Axioms/I6nI2aZero.lean) | (M7) with the profiles that its argument reads: (I6n) conflicts with (I2a) |
|  | [`Power/Axioms/L2b`](SafeAgents/Power/Axioms/L2b.lean) | (L2b) against far atoms of small mass: the models `M(n, k, ε)` |
|  | [`Power/Axioms/LevelCDead`](SafeAgents/Power/Axioms/LevelCDead.lean) | Level C: an event that ends at a terminal state outside the start states |
|  | [`Power/Axioms/LevelCEndClaims`](SafeAgents/Power/Axioms/LevelCEndClaims.lean) | Claims with the next start state read at the end of the event |
|  | [`Power/Axioms/LevelCEndFind`](SafeAgents/Power/Axioms/LevelCEndFind.lean) | Level C read at the end of the event: (C4a) conflicts with (C3-t) |
|  | [`Power/Axioms/LevelCEndPow`](SafeAgents/Power/Axioms/LevelCEndPow.lean) | The forms of the level C under the selection axioms, with the steps read at the end of the event |
|  | [`Power/Axioms/LevelCOps`](SafeAgents/Power/Axioms/LevelCOps.lean) | The operations on the models of the Tick and SemiMarkov domains, read on their path laws |
|  | [`Power/Axioms/LevelCOpsAdm`](SafeAgents/Power/Axioms/LevelCOpsAdm.lean) | The laws that an admissible situation gives its model, and the image from them |
|  | [`Power/Axioms/LevelCOpsAdmClaim`](SafeAgents/Power/Axioms/LevelCOpsAdmClaim.lean) | Claim: the operations on models of the Tick domain keep admissibility |
|  | [`Power/Axioms/LevelCOpsAdmSM`](SafeAgents/Power/Axioms/LevelCOpsAdmSM.lean) | The laws that an admissible situation gives a model of the SemiMarkov domain |
|  | [`Power/Axioms/LevelCOpsAdmSMClaim`](SafeAgents/Power/Axioms/LevelCOpsAdmSMClaim.lean) | Claim: the operations on models of the SemiMarkov domain keep admissibility |
|  | [`Power/Axioms/LevelCRt`](SafeAgents/Power/Axioms/LevelCRt.lean) | Level C: the law of the hitting time split at the first event |
|  | [`Power/Axioms/LevelCSelectionForms`](SafeAgents/Power/Axioms/LevelCSelectionForms.lean) | Shared forms for the level-C selection and I6 claims |
|  | [`Power/Axioms/LevelCVerdict`](SafeAgents/Power/Axioms/LevelCVerdict.lean) | Level C: the gadgets read for the verdicts of the selection of the level-C form |
|  | [`Power/Axioms/LevelCVerdictGadget`](SafeAgents/Power/Axioms/LevelCVerdictGadget.lean) | Level C: a gadget with a sure wait of one unit before the gadget with chains |
|  | [`Power/Axioms/LimitPTL`](SafeAgents/Power/Axioms/LimitPTL.lean) | Limit statements of the levels P, T and L on sequences |
|  | [`Power/Axioms/LimitT4`](SafeAgents/Power/Axioms/LimitT4.lean) | (T4) against the normalised first form |
|  | [`Power/Axioms/OnRound`](SafeAgents/Power/Axioms/OnRound.lean) | The restriction of the general objects to the Round domain |
|  | [`Power/Axioms/P5aExp`](SafeAgents/Power/Axioms/P5aExp.lean) | Sums whose order is kept by common shifts: the pure step behind (P5a) with (A-P) |
|  | [`Power/Axioms/P5aExpSM`](SafeAgents/Power/Axioms/P5aExpSM.lean) | (P5a) with (A-P) on the SemiMarkov domain: `f` is `a e^(r x)` |
|  | [`Power/Axioms/P5aExpSat`](SafeAgents/Power/Axioms/P5aExpSat.lean) | (P5a) with (A-P): which functions `f` occur on the SemiMarkov domain |
|  | [`Power/Axioms/P5aExpSatTick`](SafeAgents/Power/Axioms/P5aExpSatTick.lean) | (P5a) with (A-P): which functions `f` occur on the Tick domain |
|  | [`Power/Axioms/P5aExpTick`](SafeAgents/Power/Axioms/P5aExpTick.lean) | (P5a) with (A-P) on the Tick domain: `f` is `a e^(r x)` |
|  | [`Power/Axioms/P5aExpTickGadget`](SafeAgents/Power/Axioms/P5aExpTickGadget.lean) | A gadget with several counted humans and two roots on the Tick domain |
|  | [`Power/Axioms/P5aExpTickReal`](SafeAgents/Power/Axioms/P5aExpTickReal.lean) | The gadget with several counted humans on the Tick domain realises every two families of profiles |
|  | [`Power/Axioms/PaperGAC`](SafeAgents/Power/Axioms/PaperGAC.lean) | The paper's capability on the general layer |
|  | [`Power/Axioms/ParClockGac`](SafeAgents/Power/Axioms/ParClockGac.lean) | Capabilities of the clock product: proofs |
|  | [`Power/Axioms/ParDecidedCap`](SafeAgents/Power/Axioms/ParDecidedCap.lean) | The race product with a component decided at once: the capability of a pair goal |
|  | [`Power/Axioms/ParDecidedGac`](SafeAgents/Power/Axioms/ParDecidedGac.lean) | The race product with a component decided at once: (PE2) |
|  | [`Power/Axioms/ParPairCap`](SafeAgents/Power/Axioms/ParPairCap.lean) | The race product of two members: the capability of a pair goal |
|  | [`Power/Axioms/ParPairComp`](SafeAgents/Power/Axioms/ParPairComp.lean) | The race product of two members: the values of a component relative to a time |
|  | [`Power/Axioms/ParPairDraws`](SafeAgents/Power/Axioms/ParPairDraws.lean) | The division-free pair value at the draws of the race product |
|  | [`Power/Axioms/ParPairMoves`](SafeAgents/Power/Axioms/ParPairMoves.lean) | The race product of two members: the moves of the product as moves of a component |
|  | [`Power/Axioms/ParPairRace`](SafeAgents/Power/Axioms/ParPairRace.lean) | The division-free pair value is a sub-solution at the race phases |
|  | [`Power/Axioms/ParPairSteps`](SafeAgents/Power/Axioms/ParPairSteps.lean) | The division-free pair value is a sub-solution at the non-race phases |
|  | [`Power/Axioms/ParPairV`](SafeAgents/Power/Axioms/ParPairV.lean) | The race product of two members: a function below the capability of the pair goal |
|  | [`Power/Axioms/ParPathLaw`](SafeAgents/Power/Axioms/ParPathLaw.lean) | Path laws of the race product |
|  | [`Power/Axioms/ParPathProj`](SafeAgents/Power/Axioms/ParPathProj.lean) | Histories of the race product projected to its components |
|  | [`Power/Axioms/ParPathTime`](SafeAgents/Power/Axioms/ParPathTime.lean) |  |
|  | [`Power/Axioms/ParPathTimeJointBlocks`](SafeAgents/Power/Axioms/ParPathTimeJointBlocks.lean) |  |
|  | [`Power/Axioms/ParPathTimePreservation`](SafeAgents/Power/Axioms/ParPathTimePreservation.lean) |  |
|  | [`Power/Axioms/ParPathTimeRaceOutcomes`](SafeAgents/Power/Axioms/ParPathTimeRaceOutcomes.lean) | Time invariants for sampling parallel histories |
|  | [`Power/Axioms/ParPathTimeSampling`](SafeAgents/Power/Axioms/ParPathTimeSampling.lean) |  |
|  | [`Power/Axioms/ParPrimeCap`](SafeAgents/Power/Axioms/ParPrimeCap.lean) | The race product: the pair capability when component 2's goal is entered by any move |
|  | [`Power/Axioms/ParPrimeDraws`](SafeAgents/Power/Axioms/ParPrimeDraws.lean) | The race product: component 2's joint draw when its goal is entered by any move |
|  | [`Power/Axioms/ParPrimeSemiMarkov`](SafeAgents/Power/Axioms/ParPrimeSemiMarkov.lean) | (PE1) on the SemiMarkov domain: the capability of a pair of persistent goals |
|  | [`Power/Axioms/ParPrimeTick`](SafeAgents/Power/Axioms/ParPrimeTick.lean) | (PE1) on the Tick domain: the capability of a pair of persistent goals |
|  | [`Power/Axioms/ParRelationsCap`](SafeAgents/Power/Axioms/ParRelationsCap.lean) | The race product: a pair-capability bound for lifted profiles |
|  | [`Power/Axioms/ParRoundGac`](SafeAgents/Power/Axioms/ParRoundGac.lean) | Capability recurrences through rounds |
|  | [`Power/Axioms/ParStaticCap`](SafeAgents/Power/Axioms/ParStaticCap.lean) | The race product with a component that has ended: the capability of a pair goal |
|  | [`Power/Axioms/ParSyncRound`](SafeAgents/Power/Axioms/ParSyncRound.lean) |  |
|  | [`Power/Axioms/ParSyncRoundCore`](SafeAgents/Power/Axioms/ParSyncRoundCore.lean) | The waypoint kernel of a synchronous round in the race product |
|  | [`Power/Axioms/ParSyncRoundMain`](SafeAgents/Power/Axioms/ParSyncRoundMain.lean) |  |
|  | [`Power/Axioms/ParUnitCap`](SafeAgents/Power/Axioms/ParUnitCap.lean) | The race product: the pair capability when the sub-moves have discounts of at most 1 |
|  | [`Power/Axioms/ParUnitMono`](SafeAgents/Power/Axioms/ParUnitMono.lean) | The capability of a reach goal is monotone in the weight of the moves |
|  | [`Power/Axioms/ParWeakCover`](SafeAgents/Power/Axioms/ParWeakCover.lean) | The race product of two members: weak coverage under goal persistence |
|  | [`Power/Axioms/ParWeakReach`](SafeAgents/Power/Axioms/ParWeakReach.lean) | Positive reach probabilities along moves, and races |
|  | [`Power/Axioms/ParWeakSteps`](SafeAgents/Power/Axioms/ParWeakSteps.lean) | The race product of two members: one move keeps the reach goals in sight |
|  | [`Power/Axioms/Parallel`](SafeAgents/Power/Axioms/Parallel.lean) | The axioms on the general layer: (I7) on the parallel evolution, and the forms with content of (I6), (I7) and (P8) there |
|  | [`Power/Axioms/RoundCopy`](SafeAgents/Power/Axioms/RoundCopy.lean) | The copying by round count: capabilities and the candidate axiom |
|  | [`Power/Axioms/RoundSim`](SafeAgents/Power/Axioms/RoundSim.lean) | One round of the capability on the images of the Round domain |
|  | [`Power/Axioms/SMExistsL`](SafeAgents/Power/Axioms/SMExistsL.lean) | The hypotheses of the six first theorems of the level L per event are met together |
|  | [`Power/Axioms/SMExistsLEv`](SafeAgents/Power/Axioms/SMExistsLEv.lean) | An object of the level L per event that meets the hypotheses of the level L |
|  | [`Power/Axioms/SMExistsTEv`](SafeAgents/Power/Axioms/SMExistsTEv.lean) | An object of the level T per event that meets the hypotheses of the level T |
|  | [`Power/Axioms/SMExistsTPar`](SafeAgents/Power/Axioms/SMExistsTPar.lean) | The compositions with a static component for the object of the level T per event |
|  | [`Power/Axioms/SMFirstIPPow`](SafeAgents/Power/Axioms/SMFirstIPPow.lean) | The power form of the inner function on the SemiMarkov domain: a zero individual power |
|  | [`Power/Axioms/SMFirstIPPowClaim`](SafeAgents/Power/Axioms/SMFirstIPPowClaim.lean) | Verdicts on the SemiMarkov I6 power claims |
|  | [`Power/Axioms/SMFirstIPTick`](SafeAgents/Power/Axioms/SMFirstIPTick.lean) | The zero individual power on the Tick domain |
|  | [`Power/Axioms/SMFirstPMeanClaim`](SafeAgents/Power/Axioms/SMFirstPMeanClaim.lean) | The claims `SMFirstTheoremPMean` and `SMFirstTheoremPMeanNonneg`, with (C01), proved |
|  | [`Power/Axioms/SMFirstPOneClaim`](SafeAgents/Power/Axioms/SMFirstPOneClaim.lean) | The claims `SMFirstTheoremPOne` and `SMFirstTheoremPOneC01`, proved |
|  | [`Power/Axioms/SMFirstPWScale`](SafeAgents/Power/Axioms/SMFirstPWScale.lean) | The weighted log-sum form with the scaling of the weights on the SemiMarkov domain |
|  | [`Power/Axioms/SMFirstPWScaleClaim`](SafeAgents/Power/Axioms/SMFirstPWScaleClaim.lean) | The claims `SMFirstTheoremPWeightedScale`, `…WF` and `…C01`, proved |
|  | [`Power/Axioms/SMFirstTEvForm`](SafeAgents/Power/Axioms/SMFirstTEvForm.lean) | The third form per event meets the hypotheses of the core |
|  | [`Power/Axioms/SMIPC01Claim`](SafeAgents/Power/Axioms/SMIPC01Claim.lean) | The claim `SMFirstTheoremIPSepC01`, proved |
|  | [`Power/Axioms/SMIPC01Tame`](SafeAgents/Power/Axioms/SMIPC01Tame.lean) | Objects that meet the hypotheses of the level I with (C01) |
|  | [`Power/Axioms/SMInstForms`](SafeAgents/Power/Axioms/SMInstForms.lean) | The instant forms of T and the first theorem of the level T under the instant reading |
|  | [`Power/Axioms/SMInstPath`](SafeAgents/Power/Axioms/SMInstPath.lean) | The instant path of a play and the step path of its event pairs |
|  | [`Power/Axioms/SMInstStep`](SafeAgents/Power/Axioms/SMInstStep.lean) | The instant and the per-event readings of T on step paths |
|  | [`Power/Axioms/SMInstSums`](SafeAgents/Power/Axioms/SMInstSums.lean) | The two instant sums of T and their values on step paths |
|  | [`Power/Axioms/SMInstTAgg`](SafeAgents/Power/Axioms/SMInstTAgg.lean) | Level T, instant reading: the aggregate at the end of a play |
|  | [`Power/Axioms/SMInstTBend`](SafeAgents/Power/Axioms/SMInstTBend.lean) | Level T, instant reading: the axioms leave T free where P is negative |
|  | [`Power/Axioms/SMInstTEnd`](SafeAgents/Power/Axioms/SMInstTEnd.lean) | Level T, instant reading: what the axioms and the forms say on plays of the duration 0 |
|  | [`Power/Axioms/SMInstTLinked`](SafeAgents/Power/Axioms/SMInstTLinked.lean) | Level T, instant reading: the goals linked with a state |
|  | [`Power/Axioms/SMInstTObj`](SafeAgents/Power/Axioms/SMInstTObj.lean) | Level T, instant reading: two constructions of objects |
|  | [`Power/Axioms/SMInstTZero`](SafeAgents/Power/Axioms/SMInstTZero.lean) | Level T, instant reading: only plays of the duration 0 have an instant path |
|  | [`Power/Axioms/SMLawNear`](SafeAgents/Power/Axioms/SMLawNear.lean) | Expectations of near laws |
|  | [`Power/Axioms/SMParJunk`](SafeAgents/Power/Axioms/SMParJunk.lean) | Weak coverage of a race product at all its start phases |
|  | [`Power/Axioms/SMPowMono`](SafeAgents/Power/Axioms/SMPowMono.lean) | The power form of the inner function from (I6a) and (I6d) on the SemiMarkov domain |
|  | [`Power/Axioms/SMPowMonoScale`](SafeAgents/Power/Axioms/SMPowMonoScale.lean) | The scaling argument for the power form of an inner function |
|  | [`Power/Axioms/SMScaledReal`](SafeAgents/Power/Axioms/SMScaledReal.lean) | The scaled profiles of `levelCEndGAC 1` are realised on the SemiMarkov domain |
|  | [`Power/Axioms/SMSplitExposure`](SafeAgents/Power/Axioms/SMSplitExposure.lean) |  |
|  | [`Power/Axioms/SMSplitExposureAdmissibility`](SafeAgents/Power/Axioms/SMSplitExposureAdmissibility.lean) | Lifting an arbitrary play |
|  | [`Power/Axioms/SMSplitExposureCore`](SafeAgents/Power/Axioms/SMSplitExposureCore.lean) | Exposure of every instant by a split of the waits |
|  | [`Power/Axioms/SMSplitExposureMoves`](SafeAgents/Power/Axioms/SMSplitExposureMoves.lean) | Projection through the one-step laws |
|  | [`Power/Axioms/SMSplitExposurePath`](SafeAgents/Power/Axioms/SMSplitExposurePath.lean) |  |
|  | [`Power/Axioms/SMSuffI`](SafeAgents/Power/Axioms/SMSuffI.lean) | An object of level I that meets the hypotheses on the SemiMarkov domain |
|  | [`Power/Axioms/SMSuffP`](SafeAgents/Power/Axioms/SMSuffP.lean) | An aggregate of level P that meets the hypotheses on the SemiMarkov domain, but (P4a) |
|  | [`Power/Axioms/SMSuffP4`](SafeAgents/Power/Axioms/SMSuffP4.lean) | (P4a) with the laws of the models for the weighted log-sum aggregate |
|  | [`Power/Axioms/SMSuffP4Plain`](SafeAgents/Power/Axioms/SMSuffP4Plain.lean) | (P4a) on all models for the weighted log-sum aggregate |
|  | [`Power/Axioms/SMSuffPMean`](SafeAgents/Power/Axioms/SMSuffPMean.lean) | An aggregate of the log-mean form that meets the hypotheses of `SMFirstTheoremPMean` |
|  | [`Power/Axioms/SMSuffPMeanC01`](SafeAgents/Power/Axioms/SMSuffPMeanC01.lean) | The hypotheses of the log-mean form with (C01) are met together |
|  | [`Power/Axioms/SMSuffPSumC01`](SafeAgents/Power/Axioms/SMSuffPSumC01.lean) | The hypotheses of the sum forms with (C01) are met together |
|  | [`Power/Axioms/SMSuffPW`](SafeAgents/Power/Axioms/SMSuffPW.lean) | The aggregate perturbed by `sin (π W)` on the SemiMarkov domain |
|  | [`Power/Axioms/SMSuffT`](SafeAgents/Power/Axioms/SMSuffT.lean) | The step of level T per event where the counter-model X8 does not carry |
|  | [`Power/Axioms/SMZ2`](SafeAgents/Power/Axioms/SMZ2.lean) | (I7-Z) against (I5a) and against formula (2) on the timed part of the SemiMarkov domain |
|  | [`Power/Axioms/SMZ2Forms`](SafeAgents/Power/Axioms/SMZ2Forms.lean) | The powers `λ ld ∑ C^ζ`: the sum form, (I5a) and the sign of `λ` |
|  | [`Power/Axioms/SMZ2Model`](SafeAgents/Power/Axioms/SMZ2Model.lean) | The powers `λ ld ∑ C^ζ` at the pairs where the capabilities multiply |
|  | [`Power/Axioms/SemiMarkovOps`](SafeAgents/Power/Axioms/SemiMarkovOps.lean) | The operations of the SemiMarkov domain keep weak coverage |
|  | [`Power/Axioms/T8b`](SafeAgents/Power/Axioms/T8b.lean) | (T8b) and the forms of Proposition 5: the false claim, its repairs, and (T8b-h), (L5b-h) |
|  | [`Power/Axioms/TickFindingsC`](SafeAgents/Power/Axioms/TickFindingsC.lean) | Level C: (C3) conflicts with (C1c) and with (C4a), on the Tick domain and on the timed part |
|  | [`Power/Axioms/TickFirstGAC`](SafeAgents/Power/Axioms/TickFirstGAC.lean) | The first theorem of the level C on the Tick domain, with the steps read at the end of the event |
|  | [`Power/Axioms/TickFirstGACGadgets`](SafeAgents/Power/Axioms/TickFirstGACGadgets.lean) | The realisation gadgets on the Tick domain |
|  | [`Power/Axioms/TickOps`](SafeAgents/Power/Axioms/TickOps.lean) | The operations of the Tick domain keep weak coverage |
|  | [`Power/Axioms/TickP8ZRepair`](SafeAgents/Power/Axioms/TickP8ZRepair.lean) | (P8-Z) on the Tick domain at the pairs where the capabilities multiply |
|  | [`Power/Axioms/TickPowMono`](SafeAgents/Power/Axioms/TickPowMono.lean) | The power form of the inner function from (I6a) on the Tick domain |
|  | [`Power/Axioms/TickScaledReal`](SafeAgents/Power/Axioms/TickScaledReal.lean) | The scaled profiles of `levelCEndGAC 1` are realised on the Tick domain |
|  | [`Power/Axioms/TickZ2`](SafeAgents/Power/Axioms/TickZ2.lean) | (I7-Z) against (I5a) and against formula (2) on the Tick domain |
|  | [`Power/Axioms/TickZ2Algebra`](SafeAgents/Power/Axioms/TickZ2Algebra.lean) | The algebra of (I7-Z): the inner function is a power, the outer one a logarithm |
|  | [`Power/Axioms/TickZ2Gadget`](SafeAgents/Power/Axioms/TickZ2Gadget.lean) | A situation with one event, for (I7-Z) and (P8-Z) on the Tick domain |
|  | [`Power/Axioms/TickZ2Pair`](SafeAgents/Power/Axioms/TickZ2Pair.lean) | A component decided at once: the capabilities multiply at the pair |
|  | [`Power/Axioms/TickZ2Power`](SafeAgents/Power/Axioms/TickZ2Power.lean) | (I7-Z) at the gadgets gives formula (2) |
|  | [`Power/Axioms/TickZ2Product`](SafeAgents/Power/Axioms/TickZ2Product.lean) | The race product of two situations with one event |
|  | [`Power/Axioms/TickZ2Repair`](SafeAgents/Power/Axioms/TickZ2Repair.lean) | (M13), (PE3) on the Tick domain with (I7-Z) at the pairs where the capabilities multiply |
|  | [`Power/Axioms/TwoState`](SafeAgents/Power/Axioms/TwoState.lean) | The two-state models of the conflicts of (I7) under coverage |
|  | [`Power/Axioms/UncondQ2`](SafeAgents/Power/Axioms/UncondQ2.lean) | Corollaries without the named hypothesis Q2 |
|  | [`Power/Axioms/WeightField`](SafeAgents/Power/Axioms/WeightField.lean) | The weight theorem over ordered fields, integer exponent |
|  | [`Power/Axioms/Weighted`](SafeAgents/Power/Axioms/Weighted.lean) | The axioms of aggregation across humans for weighted players |
|  | [`Power/EmbeddingEvent`](SafeAgents/Power/EmbeddingEvent.lean) | The embedding theorem, point (b): what the other players do in a round of the embedded model |
|  | [`Power/EmbeddingGAC`](SafeAgents/Power/EmbeddingGAC.lean) | The embedding theorem, level C: the capability of the embedded model |
|  | [`Power/EmbeddingIP`](SafeAgents/Power/EmbeddingIP.lean) | The embedding theorem, levels I and P: the forms carry over to the embedded model |
|  | [`Power/EmbeddingLP`](SafeAgents/Power/EmbeddingLP.lean) | The embedding theorem, levels T and L: LP agrees under per-event aggregation |
|  | [`Power/EmbeddingOcc`](SafeAgents/Power/EmbeddingOcc.lean) | The embedding theorem, level L: the time integral and the sum per event differ by one factor |
|  | [`Power/EmbeddingPaperSetting`](SafeAgents/Power/EmbeddingPaperSetting.lean) | The embedding theorem, point (b): `PaperSetting` on the embedded model |
|  | [`Power/EmbeddingPath`](SafeAgents/Power/EmbeddingPath.lean) | The embedding theorem: the trajectories of the paper and the histories of the embedded model |
|  | [`Power/EmbeddingProduct`](SafeAgents/Power/EmbeddingProduct.lean) | The embedding theorem, point (b): independent humans are uncorrelated at the draws |
|  | [`Power/EmbeddingRank`](SafeAgents/Power/EmbeddingRank.lean) | The embedding theorem: the rank is a witness only |
|  | [`Power/LPBellman`](SafeAgents/Power/LPBellman.lean) | The Bellman equation of long-term power for `ρ = 1` (Round domain) |
|  | [`Power/LPBellmanLin`](SafeAgents/Power/LPBellmanLin.lean) | The positive sum of long-term power is the solution of the linear core (Round domain) |
|  | [`Power/PaperResultsLoss`](SafeAgents/Power/PaperResultsLoss.lean) | The loss of one human against the gains of others: the arithmetic |
|  | [`Power/PaperResultsMenu`](SafeAgents/Power/PaperResultsMenu.lean) | The optimal size of a menu: the function of the menu size |
|  | [`Power/PaperResultsMenuRound`](SafeAgents/Power/PaperResultsMenuRound.lean) | The optimal size of a menu: rounding the peak |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/Axioms/FirstIP34E`](Trial/Power/Axioms/FirstIP34E.lean) | The EMPO paper's formula (2) for individual power follows from corrected axioms (for the paper's capability; proves the last claim of FirstTheorems) |
| version | [`Power/Axioms/FirstIPVerdictZFaithful`](Trial/Power/Axioms/FirstIPVerdictZFaithful.lean) | Individual power on general models, composed only where the product is faithful: claims (states the axioms and the claim; the proof is in FirstIPVerdictZMain) |
| version | [`Power/Axioms/FirstIPVerdictZMain`](Trial/Power/Axioms/FirstIPVerdictZMain.lean) | The EMPO paper's formula (2) for individual power on general models, from axioms |
| version | [`Power/IPPointwiseRound`](Trial/Power/IPPointwiseRound.lean) | Individual power on models in rounds is not negative where every state lies in a goal (pointwise, used by no file; `SafeAgents.firstP_ip_nonneg` has it from the capability axioms) |
| version | [`Power/PaperResultsCor1`](Trial/Power/PaperResultsCor1.lean) | A loss of one person's power is not made up by gains of a few others, at any initial level |
| version | [`Power/RoundCapability`](Trial/Power/RoundCapability.lean) | Which axioms leave exactly the EMPO paper's capability in rounds (five axioms that leave exactly the capability of the EMPO paper in rounds) |
| version | [`Power/RoundCapabilityDelay`](Trial/Power/RoundCapabilityDelay.lean) | Capability in rounds without the axiom on consistent delay (the capabilities that are left without consistent delay: one factor for the last round, another for each earlier one) |
| version | [`Power/RoundCapabilityForms`](Trial/Power/RoundCapabilityForms.lean) | The first theorem on capability in both directions, and chances that multiply (the first theorem on capability in both directions; chances that multiply in place of failure scaling) |
| link | [`Power/Embedding`](Trial/Power/Embedding.lean) | The EMPO paper's acyclic models are the models in rounds, and its capability is ours there |
| link | [`Power/EmbeddingOcc`](Trial/Power/EmbeddingOcc.lean) | Long-term power as a sum over time and as a sum over events differ only by a factor (over any ordered field; SafeAgents/Power/EmbeddingOcc.lean has the real numbers) |
| verdicts | [`Power/Axioms/Findings`](Trial/Power/Axioms/Findings.lean) | Which axioms the EMPO paper's metrics meet and which they fail, level by level |
| verdicts | [`Power/Axioms/FirstIPVerdictZSat`](Trial/Power/Axioms/FirstIPVerdictZSat.lean) | Formula (2) for individual power meets the axioms that single it out on general models (so the theorem of FirstIPVerdictZMain is not empty) |
| verdicts | [`Power/Axioms/FirstLNecPaper`](Trial/Power/Axioms/FirstLNecPaper.lean) | The EMPO paper's metrics meet the axioms that leave the form of long-term power open (so `firstL_forms_not_selected` is not empty) |
| verdicts | [`Power/Axioms/IndependentBitsOneDate`](Trial/Power/Axioms/IndependentBitsOneDate.lean) | The two-stay step towards one-date release of independent bits (local two-stay endpoint step and finite-prefix concavity for one-date release, with theta=2 counterexample) |
| verdicts | [`Power/Axioms/IndependentBitsOneDateGlobalCounterexample`](Trial/Power/Axioms/IndependentBitsOneDateGlobalCounterexample.lean) | A global one-date counterexample for independent bits at exponent two (global one-date reduction false at theta=2: feasible split plan beats every oneDate plan for the actual infinite loss) |
| verdicts | [`Power/Axioms/IndependentBitsOneDateNonlocal`](Trial/Power/Axioms/IndependentBitsOneDateNonlocal.lean) | A nonlocal obstruction for the independent-bits one-date question (nonlocal endpoint obstruction for one-date release at theta=1: exact infinite-loss three-stay split beats both endpoints) |
| verdicts | [`Power/Axioms/IndependentBitsWait`](Trial/Power/Axioms/IndependentBitsWait.lean) | Independent bits: every least-loss plan holds most of them back (independent bits: every least-loss plan, also one in portions, uses them at most at a constant rate, so no two rates bound the wait) |
| verdicts | [`Power/Axioms/PaperP`](Trial/Power/Axioms/PaperP.lean) | Which axioms present power of the form −log₂ ∑ f(individual power) meets |
| verdicts | [`Power/Axioms/PaperT8b`](Trial/Power/Axioms/PaperT8b.lean) | At the end of two games of equal length the EMPO paper's long-term power adds (a corollary of `PaperTLTerminal` in Findings) |
| verdicts | [`Power/Axioms/RoughIndependentBitRepeatedWait`](Trial/Power/Axioms/RoughIndependentBitRepeatedWait.lean) | Repeated soft choices: an explicit hold-then-choose-again model (repeated soft choices: stationary hold-then-rechoose and finite-stock depletion bounds) |
| verdicts | [`Power/Axioms/RoughIndependentBitSoftWait`](Trial/Power/Axioms/RoughIndependentBitSoftWait.lean) | Mean waiting under a soft rule for independent bits (mean wait under the one-shot soft rule for independent bits) |
| verdicts | [`Power/Axioms/RoughSoftWaitBoundary`](Trial/Power/Axioms/RoughSoftWaitBoundary.lean) | The boundary `s = 1` of the repeated soft-rule scalar recurrence (boundary s=1 scalar contraction criteria and joint bits/horizon unboundedness, without equality-case boundedness) |
| verdicts | [`Power/Axioms/RoughSoftWaitContraction`](Trial/Power/Axioms/RoughSoftWaitContraction.lean) | An explicit uniform contraction witness for the repeated soft rule (the explicit contraction witness from the long-stay inequality, linear wait tails, and the fixed-horizon exponential obstruction) |
| verdicts | [`Power/Axioms/RoughSoftWaitLimits`](Trial/Power/Axioms/RoughSoftWaitLimits.lean) | Limits and portions for the repeated independent-bit rule (rule limits and portions: log-odds floor sufficient and stationary necessary, four rule variants with zero-credit/loss failure cases) |
| verdicts | [`Power/Axioms/RoughSoftWaitObstruction`](Trial/Power/Axioms/RoughSoftWaitObstruction.lean) | The long-stay obstruction for the repeated soft rule (the long-stay obstruction: unbounded mean wait over bits and horizons for s > 1 under a uniform contraction witness) |
| verdicts | [`Power/Axioms/RoughSoftWaitRecurrence`](Trial/Power/Axioms/RoughSoftWaitRecurrence.lean) | The repeated soft rule on independent bits: the exact backward recurrence (the exact backward recurrence of the repeated soft rule and the uniform bound on mean wait for beta < eta) |
| verdicts | [`Power/Axioms/RoughSoftWaitStationary`](Trial/Power/Axioms/RoughSoftWaitStationary.lean) | Stationary continuation equations for the repeated soft rule (horizon-first stationary continuation equations of the repeated soft rule and two-sided scalar wait-scale bounds, without convergence or limitE identification) |
| verdicts | [`Power/Axioms/SumForm`](Trial/Power/Axioms/SumForm.lean) | Which axioms individual power of the form log₂ ∑ φ(capability) meets |
| verdicts | [`Power/Axioms/TheoremCStock`](Trial/Power/Axioms/TheoremCStock.lean) | Theorem C, stated once: how long a stock is held back (the least-loss plan of a stock, stated once: how long nothing is used (in rounds, in continuous time, and the limit between them) and how many bits are held back) |
| verdicts | [`Power/Axioms/TwoRatesCycleAccountExact`](Trial/Power/Axioms/TwoRatesCycleAccountExact.lean) | Exactly when the accounts on a finite graph are bounded (exactly when the accounts of what people have counted on are bounded on a finite graph: no round at a state reached with credit has a product above one, or the product one and a gain) |
| verdicts | [`Power/LimitI`](Trial/Power/LimitI.lean) | How far the EMPO paper's individual power misses the composition axiom |
| verdicts | [`Power/LimitPTL`](Trial/Power/LimitPTL.lean) | How far the EMPO paper's present and long-term power miss the composition axioms |
| verdicts | [`Power/RoundCopy`](Trial/Power/RoundCopy.lean) | The EMPO paper's formulas do not change if the state also counts the rounds (the axiom is `AxiomRoundCopy` in `SafeAgents/Power/Axioms/RoundCopy.lean`) |
| verdicts | [`Power/Z2MatchGenMore`](Trial/Power/Z2MatchGenMore.lean) | On general models, formula (2) meets the weaker composition axiom of present power |
| needed | [`Power/Axioms/Counters`](Trial/Power/Axioms/Counters.lean) | Three counterexamples to claims on the form of individual power |
| needed | [`Power/Axioms/FirstIPVerdict`](Trial/Power/Axioms/FirstIPVerdict.lean) | The EMPO paper's Proposition 2 on individual power fails as stated: the counterexamples (under hypotheses that are theorems now; FirstIPVerdictUncond drops them and uses this file) |
| needed | [`Power/Axioms/FirstIPVerdictUncond`](Trial/Power/Axioms/FirstIPVerdictUncond.lean) | The EMPO paper's Proposition 2 on individual power fails as stated, and so does one repair (the final form of the verdicts of FirstIPVerdict) |
| needed | [`Power/Axioms/FirstIPVerdictZCap`](Trial/Power/Axioms/FirstIPVerdictZCap.lean) | Without laws for the policies assumed of the humans a capability can be any number |
| needed | [`Power/Axioms/FirstIPVerdictZEmpty`](Trial/Power/Axioms/FirstIPVerdictZEmpty.lean) | Two claims on individual power on general models are empty: nothing meets their axioms (`FirstTheoremIPZFaithful` is the repair with content) |
| needed | [`Power/Axioms/FirstIPVerdictZSub`](Trial/Power/Axioms/FirstIPVerdictZSub.lean) | Two conditions on faithful pairs of models cannot be left out |
| needed | [`Power/Axioms/FirstIPVerdictZWait`](Trial/Power/Axioms/FirstIPVerdictZWait.lean) | The delay axiom for individual power may be asked only for relevant humans |
| needed | [`Power/Axioms/FirstPRound`](Trial/Power/Axioms/FirstPRound.lean) | A claim that singles out the mean form of present power on models in rounds is false (the repair is `FirstTheoremPRoundMeanNonneg` in SafeAgents/Power/Axioms/FirstPRoundMean.lean) |
| needed | [`Power/Axioms/FirstPRoundPaper`](Trial/Power/Axioms/FirstPRoundPaper.lean) | The false claim on the mean form of present power, refuted with the EMPO paper's metrics (its two hypotheses are theorems now, so the claim is false outright; uses FirstPRound) |
| needed | [`Power/Axioms/FirstTRound`](Trial/Power/Axioms/FirstTRound.lean) | A claim that singles out the form of trajectory power on models in rounds is false (the repair is `FirstTheoremTRoundSC` in SafeAgents/Power/Axioms/FirstTSC.lean) |
| needed | [`Power/PaperResultsMenuNearest`](Trial/Power/PaperResultsMenuNearest.lean) | The optimal size of a menu is not always the nearest integer to the peak |
| needed | [`Power/RoundCapabilityNeeded`](Trial/Power/RoundCapabilityNeeded.lean) | Each of the axioms on capability in rounds is needed (one capability for each of the axioms of RoundCapability) |
| needed | [`Power/Z2MatchGen`](Trial/Power/Z2MatchGen.lean) | On general models, formula (2) fails the composition axioms asked for all pairs (also defines the weaker axiom that Z2MatchGenMore studies) |
| example | [`Power/RemarksGames`](Trial/Power/RemarksGames.lean) | Small facts about pairs of games, discounted sums and capabilities (copies of goals beside a game that stands still, entries of a table of aggregates, a discounted sum of powers) |
| tools | [`Power/Axioms/FirstIPVerdictZGadget`](Trial/Power/Axioms/FirstIPVerdictZGadget.lean) | The model used in the proof of formula (2) for individual power on general models (used in FirstIPVerdictZProof) |
| tools | [`Power/Axioms/FirstIPVerdictZProof`](Trial/Power/Axioms/FirstIPVerdictZProof.lean) | First part of the proof of formula (2) for individual power on general models (used in FirstIPVerdictZMain) |
| tools | [`Power/Axioms/FirstIPVerdictZRec`](Trial/Power/Axioms/FirstIPVerdictZRec.lean) | General models in which the records of the humans obey their laws, and an empty claim (its domain is used further; its claim is empty, the later form is `FirstTheoremIPZFaithful`) |
| tools | [`Power/Axioms/FirstTheorems`](Trial/Power/Axioms/FirstTheorems.lean) | Three statements of the EMPO paper's Proposition 2 on individual power (states three claims: two refuted in FirstIPVerdictUncond, one proved in FirstIP34E) |
| tools | [`Power/Axioms/Parallel`](Trial/Power/Axioms/Parallel.lean) | Composition axioms on general models, and two claims on individual power that are empty (its two claims hold emptily; the later form is `FirstTheoremIPZFaithful`) |
| tools | [`Power/IPPointwiseLog`](Trial/Power/IPPointwiseLog.lean) | Individual power of a goal set over the reals, as a relation (used by TrajCountPower) |
|  | [`Power/Axioms/AccountFactorComparison`](Trial/Power/Axioms/AccountFactorComparison.lean) | Strict comparison of accounts in their step factors |
|  | [`Power/Axioms/AccountScaleComparison`](Trial/Power/Axioms/AccountScaleComparison.lean) | Gauge scaling and comparison of step-by-step accounts |
|  | [`Power/Axioms/ContinuousStockInfiniteHorizon`](Trial/Power/Axioms/ContinuousStockInfiniteHorizon.lean) | Infinite-horizon quadrature for the continuous-stock plan |
|  | [`Power/Axioms/ContinuousStockQuadrature`](Trial/Power/Axioms/ContinuousStockQuadrature.lean) | Quadrature and conservation for the continuous-stock plan |
|  | [`Power/Axioms/CrossThetaBalancedGeneral`](Trial/Power/Axioms/CrossThetaBalancedGeneral.lean) | General-exponent comparisons on balanced three-round slices |
|  | [`Power/Axioms/CrossThetaEightNinthsEighteenthGeneral`](Trial/Power/Axioms/CrossThetaEightNinthsEighteenthGeneral.lean) | General-exponent cross-discount comparisons at `a = 8/9`, `g = 1/18` |
|  | [`Power/Axioms/CrossThetaElevenTwelfthsTwentyFourthGeneral`](Trial/Power/Axioms/CrossThetaElevenTwelfthsTwentyFourthGeneral.lean) | General-exponent cross-discount comparisons at `a = 11/12`, `g = 1/24` |
|  | [`Power/Axioms/CrossThetaFifteenSixteenthsThirtySecondGeneral`](Trial/Power/Axioms/CrossThetaFifteenSixteenthsThirtySecondGeneral.lean) | General-exponent cross-discount comparisons at `a = 15/16`, `g = 1/32` |
|  | [`Power/Axioms/CrossThetaFiveEighthsThirtySecondGeneral`](Trial/Power/Axioms/CrossThetaFiveEighthsThirtySecondGeneral.lean) | General-exponent cross-discount comparisons at `a = 5/8`, `g = 1/32` |
|  | [`Power/Axioms/CrossThetaFiveSixthsSixteenthGeneral`](Trial/Power/Axioms/CrossThetaFiveSixthsSixteenthGeneral.lean) | General-exponent cross-discount comparisons at `a = 5/6`, `g = 1/16` |
|  | [`Power/Axioms/CrossThetaFixedStock`](Trial/Power/Axioms/CrossThetaFixedStock.lean) | Fixed-stock cumulative-use comparisons across exponents |
|  | [`Power/Axioms/CrossThetaFourFifthsThirtySecondGeneral`](Trial/Power/Axioms/CrossThetaFourFifthsThirtySecondGeneral.lean) | General-exponent cross-discount comparisons at `a = 4/5`, `g = 1/32` |
|  | [`Power/Axioms/CrossThetaFreshFiveRoundSlice`](Trial/Power/Axioms/CrossThetaFreshFiveRoundSlice.lean) | Cross-exponent comparisons on a fresh five-round rational slice |
|  | [`Power/Axioms/CrossThetaFreshFourRoundSlice`](Trial/Power/Axioms/CrossThetaFreshFourRoundSlice.lean) | Cross-discount comparisons on a fresh four-round rational slice |
|  | [`Power/Axioms/CrossThetaFreshThreeRoundSlice`](Trial/Power/Axioms/CrossThetaFreshThreeRoundSlice.lean) | Cross-exponent comparisons on a fresh rational three-round slice |
|  | [`Power/Axioms/CrossThetaNineTenthsTwentiethGeneral`](Trial/Power/Axioms/CrossThetaNineTenthsTwentiethGeneral.lean) | General-exponent cross-discount comparisons at `a = 9/10`, `g = 1/20` |
|  | [`Power/Axioms/CrossThetaNonBalancedGeneral`](Trial/Power/Axioms/CrossThetaNonBalancedGeneral.lean) | General-exponent cross-discount comparisons on a non-balanced three-round slice |
|  | [`Power/Axioms/CrossThetaSevenEighthsGeneral`](Trial/Power/Axioms/CrossThetaSevenEighthsGeneral.lean) | General-exponent cross-discount comparisons on a non-balanced three-round slice |
|  | [`Power/Axioms/CrossThetaSeventeenEighteenthsThirtySixthGeneral`](Trial/Power/Axioms/CrossThetaSeventeenEighteenthsThirtySixthGeneral.lean) | General-exponent cross-discount comparisons at `a = 17/18`, `g = 1/36` |
|  | [`Power/Axioms/CrossThetaSuffixUse`](Trial/Power/Axioms/CrossThetaSuffixUse.lean) | Cross-exponent suffix-use comparisons on the worked three-round slice |
|  | [`Power/Axioms/CrossThetaThirteenFourteenthsTwentyEighthGeneral`](Trial/Power/Axioms/CrossThetaThirteenFourteenthsTwentyEighthGeneral.lean) | General-exponent cross-discount comparisons at `a = 13/14`, `g = 1/28` |
|  | [`Power/Axioms/CrossThetaThreeFifthsThirtySecondGeneral`](Trial/Power/Axioms/CrossThetaThreeFifthsThirtySecondGeneral.lean) | General-exponent cross-discount comparisons at `a = 3/5`, `g = 1/32` |
|  | [`Power/Axioms/CrossThetaThreeQuartersSixteenthGeneral`](Trial/Power/Axioms/CrossThetaThreeQuartersSixteenthGeneral.lean) | General-exponent cross-discount comparisons at `a = 3/4`, `g = 1/16` |
|  | [`Power/Axioms/CrossThetaTwoThirdsSixteenthGeneral`](Trial/Power/Axioms/CrossThetaTwoThirdsSixteenthGeneral.lean) | General-exponent cross-discount comparisons at `a = 2/3`, `g = 1/16` |
|  | [`Power/Axioms/CrossTupleCumulativeUse`](Trial/Power/Axioms/CrossTupleCumulativeUse.lean) | Cross-tuple cumulative-use comparisons of canonical plans |
|  | [`Power/Axioms/FixedStateValueScale`](Trial/Power/Axioms/FixedStateValueScale.lean) | Scale and one-round formulas for the fixed-state value |
|  | [`Power/Axioms/GeneralNoBanBoxTruncation`](Trial/Power/Axioms/GeneralNoBanBoxTruncation.lean) | Uniform sharp-rate truncation throughout the general strict-no-ban regime |
|  | [`Power/Axioms/IndependentBitReleaseTime`](Trial/Power/Axioms/IndependentBitReleaseTime.lean) | The large-bit short-stay release time |
|  | [`Power/Axioms/PlanCumulativeDiscountStatics`](Trial/Power/Axioms/PlanCumulativeDiscountStatics.lean) | Cumulative stock use across two discount parameters |
|  | [`Power/Axioms/PlanCumulativeGainStatics`](Trial/Power/Axioms/PlanCumulativeGainStatics.lean) | Cumulative stock use across two gain parameters |
|  | [`Power/Axioms/PlanCumulativeStockStatics`](Trial/Power/Axioms/PlanCumulativeStockStatics.lean) | Stock statics of cumulative canonical-plan use |
|  | [`Power/Axioms/PlanCumulativeUse`](Trial/Power/Axioms/PlanCumulativeUse.lean) | Cumulative stock use across horizons |
|  | [`Power/Axioms/PlanHorizonComparison`](Trial/Power/Axioms/PlanHorizonComparison.lean) | Exact common-date comparisons of canonical plans across horizons |
|  | [`Power/Axioms/PlanHorizonExchangePrice`](Trial/Power/Axioms/PlanHorizonExchangePrice.lean) | Exchange brackets and optimal price across adjacent horizons |
|  | [`Power/Axioms/PlanHorizonGrowth`](Trial/Power/Axioms/PlanHorizonGrowth.lean) | Exact one-step horizon growth of the canonical plan |
|  | [`Power/Axioms/PlanHorizonMonotonicity`](Trial/Power/Axioms/PlanHorizonMonotonicity.lean) | Strict horizon monotonicity of the canonical two-rates plan |
|  | [`Power/Axioms/PlanLossAccounting`](Trial/Power/Axioms/PlanLossAccounting.lean) | Loss accounting by dated stock use |
|  | [`Power/Axioms/PlanPrefixAccounting`](Trial/Power/Axioms/PlanPrefixAccounting.lean) | Count-form accounting for prefixes of a round plan |
|  | [`Power/Axioms/PlanPriceCoordinateAccounting`](Trial/Power/Axioms/PlanPriceCoordinateAccounting.lean) | Optimal-price coupling to coordinates on the canonical active tail |
|  | [`Power/Axioms/PlanResidualAccounting`](Trial/Power/Axioms/PlanResidualAccounting.lean) | Residual-stock accounting for the canonical round plan |
|  | [`Power/Axioms/PlanSuffixAccounting`](Trial/Power/Axioms/PlanSuffixAccounting.lean) | Exact residual, suffix and canonical-plan accounting identities |
|  | [`Power/Axioms/PlanSupportAndUseDynamics`](Trial/Power/Axioms/PlanSupportAndUseDynamics.lean) | Support, active dates and dated-use dynamics of the canonical plan |
|  | [`Power/Axioms/PlanSupportDiscountStatics`](Trial/Power/Axioms/PlanSupportDiscountStatics.lean) | Discount statics of the canonical active support |
|  | [`Power/Axioms/PlanTruncationSharpness`](Trial/Power/Axioms/PlanTruncationSharpness.lean) | Sharp plan-coordinate truncation asymptotics |
|  | [`Power/Axioms/PlanUseDynamics`](Trial/Power/Axioms/PlanUseDynamics.lean) | Sharp geometric truncation asymptotics for dated use |
|  | [`Power/Axioms/PlanUseHorizonMonotonicity`](Trial/Power/Axioms/PlanUseHorizonMonotonicity.lean) | Horizon monotonicity of dated use |
|  | [`Power/Axioms/PlanUseStatics`](Trial/Power/Axioms/PlanUseStatics.lean) | Stock and horizon statics of plan coordinates, use and active dates |
|  | [`Power/Axioms/PlanValueMonotonicity`](Trial/Power/Axioms/PlanValueMonotonicity.lean) | Strict horizon dynamics of the canonical ban and optimal value |
|  | [`Power/Axioms/ReciprocalGeomSum`](Trial/Power/Axioms/ReciprocalGeomSum.lean) | A quantitative surplus for reciprocal geometric say-sums |
|  | [`Power/Axioms/StockChainTerminalLoss`](Trial/Power/Axioms/StockChainTerminalLoss.lean) | Terminal-inclusive losses for the concrete stock chain |
|  | [`Power/Axioms/StockFixedStateStockStrict`](Trial/Power/Axioms/StockFixedStateStockStrict.lean) | Exact stock monotonicity of the fixed-state two-rates value |
|  | [`Power/Axioms/TFormsAxiomT7a`](Trial/Power/Axioms/TFormsAxiomT7a.lean) | The second and third forms of Proposition 5 satisfy (T7a) |
|  | [`Power/Axioms/TwoRates`](Trial/Power/Axioms/TwoRates.lean) | Two rates: the sums of a mere wait |
|  | [`Power/Axioms/TwoRatesAStatics`](Trial/Power/Axioms/TwoRatesAStatics.lean) | Comparative statics in the count discount of the two-rates round value |
|  | [`Power/Axioms/TwoRatesAccount`](Trial/Power/Axioms/TwoRatesAccount.lean) | Two rates: the account of a mere wait (Section 9) |
|  | [`Power/Axioms/TwoRatesAccountAcyclic`](Trial/Power/Axioms/TwoRatesAccountAcyclic.lean) | Two rates: the account on finite plays and acyclic finite hierarchies |
|  | [`Power/Axioms/TwoRatesAccountComparison`](Trial/Power/Axioms/TwoRatesAccountComparison.lean) | Comparison principles for the step-by-step account |
|  | [`Power/Axioms/TwoRatesAccountFinite`](Trial/Power/Axioms/TwoRatesAccountFinite.lean) | Accounts on finite plays and height-bounded hierarchies |
|  | [`Power/Axioms/TwoRatesAccountFiniteSharpness`](Trial/Power/Axioms/TwoRatesAccountFiniteSharpness.lean) | Sharpness of the finite-play account bounds |
|  | [`Power/Axioms/TwoRatesAccountRegimes`](Trial/Power/Axioms/TwoRatesAccountRegimes.lean) | Constant-increment accounts: exact values and the three rate regimes |
|  | [`Power/Axioms/TwoRatesAssetMarginal`](Trial/Power/Axioms/TwoRatesAssetMarginal.lean) | Marginal value of a delayed release on a mere wait |
|  | [`Power/Axioms/TwoRatesAssetValue`](Trial/Power/Axioms/TwoRatesAssetValue.lean) | Exact value of a delayed release on a mere wait |
|  | [`Power/Axioms/TwoRatesBanComparison`](Trial/Power/Axioms/TwoRatesBanComparison.lean) | Comparisons between the initial-ban and no-ban round candidates |
|  | [`Power/Axioms/TwoRatesBanOptimality`](Trial/Power/Axioms/TwoRatesBanOptimality.lean) | Necessary and sufficient optimality conditions for the explicit ban candidate |
|  | [`Power/Axioms/TwoRatesBanPlan`](Trial/Power/Axioms/TwoRatesBanPlan.lean) | The initial-ban regime for Theorem C in rounds |
|  | [`Power/Axioms/TwoRatesBanned`](Trial/Power/Axioms/TwoRatesBanned.lean) | The banned-start regime for Theorem C in rounds |
|  | [`Power/Axioms/TwoRatesBindingGain`](Trial/Power/Axioms/TwoRatesBindingGain.lean) | A small later loss still makes a promise pay |
|  | [`Power/Axioms/TwoRatesBindingGainGeneral`](Trial/Power/Axioms/TwoRatesBindingGainGeneral.lean) | Binding gain for a general unit volume and every positive horizon |
|  | [`Power/Axioms/TwoRatesCandFeasibility`](Trial/Power/Axioms/TwoRatesCandFeasibility.lean) | Feasibility of the explicit no-ban candidate across the ban threshold |
|  | [`Power/Axioms/TwoRatesCandidateStatics`](Trial/Power/Axioms/TwoRatesCandidateStatics.lean) | Horizon and discount statics of the no-ban round candidate |
|  | [`Power/Axioms/TwoRatesChoice`](Trial/Power/Axioms/TwoRatesChoice.lean) | A reduced two-rates stock choice under the soft candidate rule |
|  | [`Power/Axioms/TwoRatesChoiceBounded`](Trial/Power/Axioms/TwoRatesChoiceBounded.lean) | Bounded promise sums for contracting choice counts |
|  | [`Power/Axioms/TwoRatesChoiceWait`](Trial/Power/Axioms/TwoRatesChoiceWait.lean) | Two rates: choices during the wait in the hierarchy of one model |
|  | [`Power/Axioms/TwoRatesChoices`](Trial/Power/Axioms/TwoRatesChoices.lean) | Two rates: choices during the wait and counts that grow |
|  | [`Power/Axioms/TwoRatesContinuousCertificate`](Trial/Power/Axioms/TwoRatesContinuousCertificate.lean) | The global marginal-price certificate for the continuous-stock plan |
|  | [`Power/Axioms/TwoRatesContinuousLeastLoss`](Trial/Power/Axioms/TwoRatesContinuousLeastLoss.lean) | Statement and API compatibility for continuous-stock least loss |
|  | [`Power/Axioms/TwoRatesContinuousLeastLossAudit`](Trial/Power/Axioms/TwoRatesContinuousLeastLossAudit.lean) | An independent scaling audit for continuous-stock least loss |
|  | [`Power/Axioms/TwoRatesContinuousLeastLossAux`](Trial/Power/Axioms/TwoRatesContinuousLeastLossAux.lean) | Analytic lemmas for the continuous-stock least-loss comparison |
|  | [`Power/Axioms/TwoRatesContinuousLeastLossBounds`](Trial/Power/Axioms/TwoRatesContinuousLeastLossBounds.lean) | Least-loss optimality of the continuous-stock plan |
|  | [`Power/Axioms/TwoRatesContinuousLeastLossFinal`](Trial/Power/Axioms/TwoRatesContinuousLeastLossFinal.lean) | Final least-loss comparison for the continuous-stock plan |
|  | [`Power/Axioms/TwoRatesContinuousLeastLossFinalExplicit`](Trial/Power/Axioms/TwoRatesContinuousLeastLossFinalExplicit.lean) | Explicit-plan facts for the continuous least-loss comparison |
|  | [`Power/Axioms/TwoRatesContinuousMarginal`](Trial/Power/Axioms/TwoRatesContinuousMarginal.lean) | The marginal-price certificate for the continuous-stock plan |
|  | [`Power/Axioms/TwoRatesContinuousOptimality`](Trial/Power/Axioms/TwoRatesContinuousOptimality.lean) | Explicit value and loss quadrature for the continuous-stock certificate |
|  | [`Power/Axioms/TwoRatesContinuousOptimalityAnalytic`](Trial/Power/Axioms/TwoRatesContinuousOptimalityAnalytic.lean) | Analytic infrastructure for the continuous-stock variational problem |
|  | [`Power/Axioms/TwoRatesContinuousStatics`](Trial/Power/Axioms/TwoRatesContinuousStatics.lean) | Comparative statics of the continuous-stock threshold |
|  | [`Power/Axioms/TwoRatesContinuousTheoremC`](Trial/Power/Axioms/TwoRatesContinuousTheoremC.lean) | The piecewise-exponential plan of the continuous-stock model |
|  | [`Power/Axioms/TwoRatesConvexity`](Trial/Power/Axioms/TwoRatesConvexity.lean) | Convexity and uniqueness for the two-rates round stock |
|  | [`Power/Axioms/TwoRatesCriticalContribution`](Trial/Power/Axioms/TwoRatesCriticalContribution.lean) | Critical boundedness by vertex contributions |
|  | [`Power/Axioms/TwoRatesCycleAccount`](Trial/Power/Axioms/TwoRatesCycleAccount.lean) | Accounts on finite plays in finite graphs with cycles |
|  | [`Power/Axioms/TwoRatesCycleAccountBellman`](Trial/Power/Axioms/TwoRatesCycleAccountBellman.lean) | Cyclic two-rate accounts: products and Bellman certificates |
|  | [`Power/Axioms/TwoRatesCycleAccountBounded`](Trial/Power/Axioms/TwoRatesCycleAccountBounded.lean) | Uniform bounds for two-rate accounts on finite cyclic graphs |
|  | [`Power/Axioms/TwoRatesCycleAccountBoundedAux`](Trial/Power/Axioms/TwoRatesCycleAccountBoundedAux.lean) | Bounded cyclic accounts: algebraic audit lemmas |
|  | [`Power/Axioms/TwoRatesCycleAccountBoundedPaths`](Trial/Power/Axioms/TwoRatesCycleAccountBoundedPaths.lean) | Bounded two-rate accounts on finite cyclic graphs |
|  | [`Power/Axioms/TwoRatesCycleAccountCritical`](Trial/Power/Axioms/TwoRatesCycleAccountCritical.lean) | Critical two-rate cycle accounts |
|  | [`Power/Axioms/TwoRatesCycleAccountCriticalAux`](Trial/Power/Axioms/TwoRatesCycleAccountCriticalAux.lean) | The critical case for cyclic two-rate accounts |
|  | [`Power/Axioms/TwoRatesCycleAccountCriticalBounded`](Trial/Power/Axioms/TwoRatesCycleAccountCriticalBounded.lean) | Boundedness in the critical two-rates case |
|  | [`Power/Axioms/TwoRatesCycleAccountUnbounded`](Trial/Power/Axioms/TwoRatesCycleAccountUnbounded.lean) | Accounts on finite directed graphs with cycles |
|  | [`Power/Axioms/TwoRatesCycleErasure`](Trial/Power/Axioms/TwoRatesCycleErasure.lean) | Cycle erasure for accounts on finite directed graphs |
|  | [`Power/Axioms/TwoRatesDateStatics`](Trial/Power/Axioms/TwoRatesDateStatics.lean) | Comparative statics in the date of a two-rates round continuation |
|  | [`Power/Axioms/TwoRatesDiscountLimits`](Trial/Power/Axioms/TwoRatesDiscountLimits.lean) | Boundary limits of the two-rates round discount parameter |
|  | [`Power/Axioms/TwoRatesFixedStateBoundary`](Trial/Power/Axioms/TwoRatesFixedStateBoundary.lean) | Fixed-state value at the feasibility boundary |
|  | [`Power/Axioms/TwoRatesFixedStateExistence`](Trial/Power/Axioms/TwoRatesFixedStateExistence.lean) | Existence of least-loss plans with a fixed initial count |
|  | [`Power/Axioms/TwoRatesFixedStateFeasibility`](Trial/Power/Axioms/TwoRatesFixedStateFeasibility.lean) | Sharp feasibility boundaries for fixed-state round plans |
|  | [`Power/Axioms/TwoRatesFixedStateGeneralGlobal`](Trial/Power/Axioms/TwoRatesFixedStateGeneralGlobal.lean) | The global fixed-stock minimiser of the two-round value for general `θ` |
|  | [`Power/Axioms/TwoRatesFixedStateGeneralMinimizer`](Trial/Power/Axioms/TwoRatesFixedStateGeneralMinimizer.lean) | The exact fixed-stock minimiser of the two-round value for every `θ > 0` |
|  | [`Power/Axioms/TwoRatesFixedStateGrowing`](Trial/Power/Axioms/TwoRatesFixedStateGrowing.lean) | Fixed-state plans with a growing count-discount factor |
|  | [`Power/Axioms/TwoRatesFixedStateMinimizer`](Trial/Power/Axioms/TwoRatesFixedStateMinimizer.lean) | The exact fixed-stock minimiser of the two-round value at `θ = 1` |
|  | [`Power/Axioms/TwoRatesFixedStateRegimes`](Trial/Power/Axioms/TwoRatesFixedStateRegimes.lean) | The two regimes of the two-round fixed-state optimum |
|  | [`Power/Axioms/TwoRatesFixedStateStockValue`](Trial/Power/Axioms/TwoRatesFixedStateStockValue.lean) | Fixed-state least-loss value as a function of the stock bound |
|  | [`Power/Axioms/TwoRatesFixedStateStructure`](Trial/Power/Axioms/TwoRatesFixedStateStructure.lean) | Structure of least-loss plans with a fixed initial count |
|  | [`Power/Axioms/TwoRatesFixedStateValueConvexity`](Trial/Power/Axioms/TwoRatesFixedStateValueConvexity.lean) | Convexity of the fixed-state least-loss value in the initial count |
|  | [`Power/Axioms/TwoRatesFixedStateValueGeometry`](Trial/Power/Axioms/TwoRatesFixedStateValueGeometry.lean) | Endpoint geometry of the fixed-state least-loss value |
|  | [`Power/Axioms/TwoRatesFixedStateValueNotMonotone`](Trial/Power/Axioms/TwoRatesFixedStateValueNotMonotone.lean) | The fixed-stock two-round value is not globally monotone in the initial count |
|  | [`Power/Axioms/TwoRatesGammaRange`](Trial/Power/Axioms/TwoRatesGammaRange.lean) | The A–C range in discount factors |
|  | [`Power/Axioms/TwoRatesGeneralAccount`](Trial/Power/Axioms/TwoRatesGeneralAccount.lean) | The account along a general play |
|  | [`Power/Axioms/TwoRatesGeneralHorizonBellman`](Trial/Power/Axioms/TwoRatesGeneralHorizonBellman.lean) | State-based Bellman recursion for finite-horizon stock plans |
|  | [`Power/Axioms/TwoRatesGeneralHorizonRecursion`](Trial/Power/Axioms/TwoRatesGeneralHorizonRecursion.lean) | Recursive finite-horizon Bellman certificates for fixed-state stock plans |
|  | [`Power/Axioms/TwoRatesGeneralMinimizerGlobal`](Trial/Power/Axioms/TwoRatesGeneralMinimizerGlobal.lean) | The global fixed-stock minimiser of the two-round value for every `θ > 0` |
|  | [`Power/Axioms/TwoRatesGeneralOptimality`](Trial/Power/Axioms/TwoRatesGeneralOptimality.lean) | General marginal and exchange-bracket optimality conditions |
|  | [`Power/Axioms/TwoRatesHoldFirst`](Trial/Power/Axioms/TwoRatesHoldFirst.lean) | Holding at date zero, then following a shorter plan |
|  | [`Power/Axioms/TwoRatesHoldFirstFeasibility`](Trial/Power/Axioms/TwoRatesHoldFirstFeasibility.lean) | Exact feasibility and closed forms for hold-first round plans |
|  | [`Power/Axioms/TwoRatesHorizonAsymptotics`](Trial/Power/Axioms/TwoRatesHorizonAsymptotics.lean) | Quantitative large-horizon asymptotics in the two-rates round model |
|  | [`Power/Axioms/TwoRatesHorizonTail`](Trial/Power/Axioms/TwoRatesHorizonTail.lean) | Unbounded-horizon limits of the two-rates round closed forms |
|  | [`Power/Axioms/TwoRatesHorizonTruncation`](Trial/Power/Axioms/TwoRatesHorizonTruncation.lean) | Explicit geometric truncation bounds for the two-rates optimal value |
|  | [`Power/Axioms/TwoRatesIndependentBits`](Trial/Power/Axioms/TwoRatesIndependentBits.lean) | Independent bits under delay and growth |
|  | [`Power/Axioms/TwoRatesInfMarginal`](Trial/Power/Axioms/TwoRatesInfMarginal.lean) | Marginal certificates at the unbounded horizon |
|  | [`Power/Axioms/TwoRatesInitialAccount`](Trial/Power/Axioms/TwoRatesInitialAccount.lean) | Section 9: the initial account needed to honour a finite-horizon promise |
|  | [`Power/Axioms/TwoRatesLaws`](Trial/Power/Axioms/TwoRatesLaws.lean) | Two rates: waits of all laws |
|  | [`Power/Axioms/TwoRatesMetric`](Trial/Power/Axioms/TwoRatesMetric.lean) | Two-rates normalisation of the paper's long-term power |
|  | [`Power/Axioms/TwoRatesOptimalBan`](Trial/Power/Axioms/TwoRatesOptimalBan.lean) | Optimality and full-stock use for the two-rates round problem |
|  | [`Power/Axioms/TwoRatesOptimalDiscountEndpoints`](Trial/Power/Axioms/TwoRatesOptimalDiscountEndpoints.lean) | Discount endpoints and comparative statics of the canonical round optimum |
|  | [`Power/Axioms/TwoRatesOptimalHorizon`](Trial/Power/Axioms/TwoRatesOptimalHorizon.lean) | The unbounded-horizon limit of the optimal two-rates round plan |
|  | [`Power/Axioms/TwoRatesOptimalHorizonStatics`](Trial/Power/Axioms/TwoRatesOptimalHorizonStatics.lean) | The canonical infinite-horizon optimum and its comparative statics |
|  | [`Power/Axioms/TwoRatesOptimalHorizonTruncation`](Trial/Power/Axioms/TwoRatesOptimalHorizonTruncation.lean) | Geometric truncation for the canonical two-rates optimum |
|  | [`Power/Axioms/TwoRatesOptimalPolicy`](Trial/Power/Axioms/TwoRatesOptimalPolicy.lean) | The canonical optimal plan in the general-horizon two-rates choice rule |
|  | [`Power/Axioms/TwoRatesOptimalPolicyMixing`](Trial/Power/Axioms/TwoRatesOptimalPolicyMixing.lean) | Exact finite-horizon stock-choice probabilities |
|  | [`Power/Axioms/TwoRatesOptimalStatics`](Trial/Power/Axioms/TwoRatesOptimalStatics.lean) | Comparative statics of the optimal two-rates round value |
|  | [`Power/Axioms/TwoRatesPlanDynamics`](Trial/Power/Axioms/TwoRatesPlanDynamics.lean) | Sharp plan-coordinate truncation and stabilisation of the optimal ban |
|  | [`Power/Axioms/TwoRatesPlanScaleTruncation`](Trial/Power/Axioms/TwoRatesPlanScaleTruncation.lean) | Stock-scale invariance of optimal-plan truncation |
|  | [`Power/Axioms/TwoRatesPlanStatics`](Trial/Power/Axioms/TwoRatesPlanStatics.lean) | Plan-level comparative statics for the two-rates round problem |
|  | [`Power/Axioms/TwoRatesPlanTruncation`](Trial/Power/Axioms/TwoRatesPlanTruncation.lean) | Geometric truncation bounds for optimal plan coordinates |
|  | [`Power/Axioms/TwoRatesPlayAccount`](Trial/Power/Axioms/TwoRatesPlayAccount.lean) | Two rates: the account along a general play and periodic factors |
|  | [`Power/Axioms/TwoRatesPolicy`](Trial/Power/Axioms/TwoRatesPolicy.lean) | Two rates: what the candidate rules do on the stock |
|  | [`Power/Axioms/TwoRatesReleaseBackward`](Trial/Power/Axioms/TwoRatesReleaseBackward.lean) | Backward induction for a finite-horizon release/wait asset |
|  | [`Power/Axioms/TwoRatesReleaseTime`](Trial/Power/Axioms/TwoRatesReleaseTime.lean) | The short-stay optimal release time |
|  | [`Power/Axioms/TwoRatesReleaseWaitDominance`](Trial/Power/Axioms/TwoRatesReleaseWaitDominance.lean) | Wait dominance in the finite-horizon release/wait recursion |
|  | [`Power/Axioms/TwoRatesReleaseWaitStrict`](Trial/Power/Axioms/TwoRatesReleaseWaitStrict.lean) | Strict global optimality of waiting in the finite-horizon release problem |
|  | [`Power/Axioms/TwoRatesRequiredFloor`](Trial/Power/Axioms/TwoRatesRequiredFloor.lean) | Section 9: required initial capital for every intermediate floor |
|  | [`Power/Axioms/TwoRatesRoundClosedForms`](Trial/Power/Axioms/TwoRatesRoundClosedForms.lean) | Closed forms for the two-rates round candidates |
|  | [`Power/Axioms/TwoRatesRoundKChoice`](Trial/Power/Axioms/TwoRatesRoundKChoice.lean) | The date-0 choice on a `K`-round two-rates stock |
|  | [`Power/Axioms/TwoRatesRoundSuffixChoice`](Trial/Power/Axioms/TwoRatesRoundSuffixChoice.lean) | Choices between suffix plans at an arbitrary round date |
|  | [`Power/Axioms/TwoRatesRounds`](Trial/Power/Axioms/TwoRatesRounds.lean) | Two rates: Theorem C in rounds — the exchange condition |
|  | [`Power/Axioms/TwoRatesScaleInvariance`](Trial/Power/Axioms/TwoRatesScaleInvariance.lean) | Scale invariance of the two-rates round problem |
|  | [`Power/Axioms/TwoRatesSharpTruncation`](Trial/Power/Axioms/TwoRatesSharpTruncation.lean) | Sharp geometric asymptotics for the canonical two-rates optimum |
|  | [`Power/Axioms/TwoRatesStatePath`](Trial/Power/Axioms/TwoRatesStatePath.lean) | Two rates: the account along a path versus a state-only account |
|  | [`Power/Axioms/TwoRatesStepAccount`](Trial/Power/Axioms/TwoRatesStepAccount.lean) | Section 9: the recursive-contract account on a mere wait |
|  | [`Power/Axioms/TwoRatesStepRule`](Trial/Power/Axioms/TwoRatesStepRule.lean) | Section 9: the step-by-step account rule as a finite telescope |
|  | [`Power/Axioms/TwoRatesStoppingChoice`](Trial/Power/Axioms/TwoRatesStoppingChoice.lean) | Section 9(C): finite-horizon Bellman choice on a finite chain |
|  | [`Power/Axioms/TwoRatesSuffixDP`](Trial/Power/Axioms/TwoRatesSuffixDP.lean) | A dynamic-programming splice for general-horizon round plans |
|  | [`Power/Axioms/TwoRatesSuffixDPConverse`](Trial/Power/Axioms/TwoRatesSuffixDPConverse.lean) | The converse Bellman splice on a fixed prefix |
|  | [`Power/Axioms/TwoRatesThetaStatics`](Trial/Power/Axioms/TwoRatesThetaStatics.lean) | Comparative statics in the loss exponent on small-stock round problems |
|  | [`Power/Axioms/TwoRatesUniformStockTruncation`](Trial/Power/Axioms/TwoRatesUniformStockTruncation.lean) | Uniform stock-scale truncation bounds for the two-rates optimum |
|  | [`Power/Axioms/TwoRatesVaryingAccount`](Trial/Power/Axioms/TwoRatesVaryingAccount.lean) | Section 9(A): varying step factors, with the indexing made precise |
|  | [`Power/Axioms/TwoRatesWait`](Trial/Power/Axioms/TwoRatesWait.lean) | Two rates: the mere wait in the metric of the main theorem |
|  | [`Power/Axioms/TwoRatesWorkedProbabilities`](Trial/Power/Axioms/TwoRatesWorkedProbabilities.lean) | Exact probabilities for the two worked two-rates choices |
|  | [`Power/Axioms/TwoRoundBoundaryDerivatives`](Trial/Power/Axioms/TwoRoundBoundaryDerivatives.lean) | One-sided derivatives of the two-round minimiser at the regime boundary |
|  | [`Power/Axioms/TwoRoundBoundaryMinimizerOneSided`](Trial/Power/Axioms/TwoRoundBoundaryMinimizerOneSided.lean) | One-sided derivatives of the packaged two-round minimiser |
|  | [`Power/Axioms/TwoRoundMinimizerStatics`](Trial/Power/Axioms/TwoRoundMinimizerStatics.lean) | Comparative statics of the explicit two-round fixed-stock minimiser |
|  | [`Power/Axioms/TwoRoundMinimizerStockStatics`](Trial/Power/Axioms/TwoRoundMinimizerStockStatics.lean) | Stock comparative statics of the exact two-round minimiser |
|  | [`Power/Axioms/TwoRoundMinimumValueAStatics`](Trial/Power/Axioms/TwoRoundMinimumValueAStatics.lean) | The two-round minimum value and its count-discount statics |
|  | [`Power/Axioms/UniformBanBox`](Trial/Power/Axioms/UniformBanBox.lean) | A uniform truncation bound on a compact strict-ban box |
|  | [`Power/Axioms/UniformBoxTruncation`](Trial/Power/Axioms/UniformBoxTruncation.lean) | A uniform truncation bound on an explicit two-rates parameter box |
|  | [`Power/Axioms/UniformDiscountStockTruncation`](Trial/Power/Axioms/UniformDiscountStockTruncation.lean) | Uniform no-ban truncation with varying discount and stock |
|  | [`Power/Axioms/UniformNoBanBox`](Trial/Power/Axioms/UniformNoBanBox.lean) | Uniform truncation throughout the small-discount no-ban regime |
|  | [`Power/Axioms/WaitWeightBinomialConvolutions`](Trial/Power/Axioms/WaitWeightBinomialConvolutions.lean) | Binomial generating transforms and binomial convolutions of wait weights |
|  | [`Power/Axioms/WaitWeightCasoratian`](Trial/Power/Axioms/WaitWeightCasoratian.lean) | The exact Casoratian of the wait-weight recurrence |
|  | [`Power/Axioms/WaitWeightConvexityAudit`](Trial/Power/Axioms/WaitWeightConvexityAudit.lean) | Horizon convexity of wait weights: counterexamples and a sharp repair |
|  | [`Power/Axioms/WaitWeightCrossConvolution`](Trial/Power/Axioms/WaitWeightCrossConvolution.lean) | Cross and alternating convolutions of wait weights |
|  | [`Power/Axioms/WaitWeightCrossRatio`](Trial/Power/Axioms/WaitWeightCrossRatio.lean) | Telescoping sum and cross-ratio product laws for wait weights |
|  | [`Power/Axioms/WaitWeightDecomposition`](Trial/Power/Axioms/WaitWeightDecomposition.lean) | Decomposition of wait weights at an arbitrary split |
|  | [`Power/Axioms/WaitWeightEighteenthMomentAndNinthBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightEighteenthMomentAndNinthBinomialIndexMoments.lean) | Eighteenth wait-weight moment and ninth index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightEighthMomentAndWeightedConvolutions`](Trial/Power/Axioms/WaitWeightEighthMomentAndWeightedConvolutions.lean) | Eighth wait-weight moment, weighted convolutions and alternating weighted sums |
|  | [`Power/Axioms/WaitWeightEleventhMoment`](Trial/Power/Axioms/WaitWeightEleventhMoment.lean) | Eleventh wait-weight moment |
|  | [`Power/Axioms/WaitWeightFifteenthMomentAndSixthBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightFifteenthMomentAndSixthBinomialIndexMoments.lean) | Fifteenth wait-weight moment and sixth index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightFoldBridge`](Trial/Power/Axioms/WaitWeightFoldBridge.lean) | Wait-weight coordinates for the stock losses and fold thresholds |
|  | [`Power/Axioms/WaitWeightFourteenthMomentAndFifthBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightFourteenthMomentAndFifthBinomialIndexMoments.lean) | Fourteenth wait-weight moment and fifth index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightFourthMoment`](Trial/Power/Axioms/WaitWeightFourthMoment.lean) | Fourth- and fifth-moment identities and weighted cumulative sums for wait weights |
|  | [`Power/Axioms/WaitWeightGapAudit`](Trial/Power/Axioms/WaitWeightGapAudit.lean) | Gap audit: scaling and order-free bounds for `waitWeight` |
|  | [`Power/Axioms/WaitWeightHorizonMonotonicity`](Trial/Power/Axioms/WaitWeightHorizonMonotonicity.lean) | Horizon monotonicity of wait weights: a counterexample and a repair |
|  | [`Power/Axioms/WaitWeightMinMax`](Trial/Power/Axioms/WaitWeightMinMax.lean) | Min–max envelopes for wait weights |
|  | [`Power/Axioms/WaitWeightMomentsAndProduct`](Trial/Power/Axioms/WaitWeightMomentsAndProduct.lean) | Second-moment and product identities for wait weights |
|  | [`Power/Axioms/WaitWeightNewIdentities`](Trial/Power/Axioms/WaitWeightNewIdentities.lean) | New exact identities and comparison laws for wait weights |
|  | [`Power/Axioms/WaitWeightNineteenthMomentAndTenthBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightNineteenthMomentAndTenthBinomialIndexMoments.lean) | Nineteenth wait-weight moment and tenth index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightNinthMoment`](Trial/Power/Axioms/WaitWeightNinthMoment.lean) | Ninth-moment identities for wait weights |
|  | [`Power/Axioms/WaitWeightRatioAudit`](Trial/Power/Axioms/WaitWeightRatioAudit.lean) | Exact one-step residuals and ratio forms for wait weights |
|  | [`Power/Axioms/WaitWeightRatioLimits`](Trial/Power/Axioms/WaitWeightRatioLimits.lean) | Division-free wait-weight factorisation and ratio limits |
|  | [`Power/Axioms/WaitWeightResidualIdentities`](Trial/Power/Axioms/WaitWeightResidualIdentities.lean) | Residual factorisations and lagged Casoratians for wait weights |
|  | [`Power/Axioms/WaitWeightSecondBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightSecondBinomialIndexMoments.lean) | Second index-weighted binomial moments of wait weights |
|  | [`Power/Axioms/WaitWeightSecondOrder`](Trial/Power/Axioms/WaitWeightSecondOrder.lean) | The second-order recurrence for wait weights |
|  | [`Power/Axioms/WaitWeightSeventeenthMomentAndEighthBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightSeventeenthMomentAndEighthBinomialIndexMoments.lean) | Seventeenth wait-weight moment and eighth index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightSeventhMoment`](Trial/Power/Axioms/WaitWeightSeventhMoment.lean) | Seventh-moment identities for wait weights |
|  | [`Power/Axioms/WaitWeightSixteenthMomentAndSeventhBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightSixteenthMomentAndSeventhBinomialIndexMoments.lean) | Sixteenth wait-weight moment and seventh index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightSixthMoment`](Trial/Power/Axioms/WaitWeightSixthMoment.lean) | Sixth-moment identities, alternating weighted sums and weighted convolutions for wait weights |
|  | [`Power/Axioms/WaitWeightSumConvolution`](Trial/Power/Axioms/WaitWeightSumConvolution.lean) | Finite generating sums, alternating sums and a convolution law for wait weights |
|  | [`Power/Axioms/WaitWeightTenthMomentAndWeightedBinomials`](Trial/Power/Axioms/WaitWeightTenthMomentAndWeightedBinomials.lean) | Tenth wait-weight moment and index-weighted binomial generating identities |
|  | [`Power/Axioms/WaitWeightThirdMoment`](Trial/Power/Axioms/WaitWeightThirdMoment.lean) | Third-moment identities for wait weights |
|  | [`Power/Axioms/WaitWeightThirteenthMomentAndFourthBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightThirteenthMomentAndFourthBinomialIndexMoments.lean) | Thirteenth wait-weight moment and fourth index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightTwelfthMomentAndThirdBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightTwelfthMomentAndThirdBinomialIndexMoments.lean) | Twelfth wait-weight moment and third index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightTwentiethMomentAndEleventhBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightTwentiethMomentAndEleventhBinomialIndexMoments.lean) | Twentieth wait-weight moment and eleventh index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightTwentyFirstMomentAndTwelfthBinomialIndexMoments`](Trial/Power/Axioms/WaitWeightTwentyFirstMomentAndTwelfthBinomialIndexMoments.lean) | Twenty-first wait-weight moment and twelfth index-weighted binomial moments |
|  | [`Power/Axioms/WaitWeightWeightedSelfConvolution`](Trial/Power/Axioms/WaitWeightWeightedSelfConvolution.lean) | Weighted self-convolution and mixed weighted sums of wait weights |
|  | [`Power/Axioms/WorkedGeneralNoBanFiftyFiveSixtyFourths`](Trial/Power/Axioms/WorkedGeneralNoBanFiftyFiveSixtyFourths.lean) | A rational worked instance in the general strict-no-ban box |
|  | [`Power/Axioms/WorkedGeneralThetaMinimiser`](Trial/Power/Axioms/WorkedGeneralThetaMinimiser.lean) | A worked rational instance of the general-`θ` two-round minimiser at `θ = 3` |
|  | [`Power/Axioms/WorkedSharpTruncation`](Trial/Power/Axioms/WorkedSharpTruncation.lean) |  |
|  | [`Power/Axioms/WorkedSharpTruncationEightNinths`](Trial/Power/Axioms/WorkedSharpTruncationEightNinths.lean) | A third rational worked instance of sharp plan truncation |
|  | [`Power/Axioms/WorkedSharpTruncationFifteenSixteenths`](Trial/Power/Axioms/WorkedSharpTruncationFifteenSixteenths.lean) | A second rational worked instance of sharp plan truncation |

### Moves that take time: the SemiMarkov and the Tick domain

The same where moves have durations.

* **Main theorem** [`smFirstTheoremGACEnd_uncond`](SafeAgents/Power/Axioms/UncondQ1.lean#L41): Level C, SemiMarkov domain: `smFirstTheoremGACEnd` without a named hypothesis.
* **Main theorem** [`smFirstTheoremIPC01`](SafeAgents/Power/Axioms/SMIPC01LogClaim.lean#L33): The first theorem of the level I with (C01) [proved]: `smFirstTheoremIPC01Static` with the static multiples `smStaticMultiples` of the level C.
* **Main theorem** [`smFirstTheoremPSum_uncond`](SafeAgents/Power/Axioms/UncondQ1.lean#L70): Level P, SemiMarkov domain: `smFirstTheoremPSum` without a named hypothesis.
* **Main theorem** [`smFirstTheoremTEv_uncond`](SafeAgents/Power/Axioms/UncondQ1.lean#L87): Level T, SemiMarkov domain: `smFirstTheoremTEv` without a named hypothesis.
* **Main theorem** [`smFirstTheoremLEv_uncond`](SafeAgents/Power/Axioms/UncondQ1.lean#L107): Level L, SemiMarkov domain: `smFirstTheoremLEv` without a named hypothesis.
* **Read first**: The two domains are in the library (`SafeAgents/Models/Domains/SemiMarkovModel.lean`, `TickModel.lean`). Here: `SMLevels`; `SMSplit…` and `SMInst…` treat ways to split a wait.
* Notes: [`semi-markov-domain`](notes/semi-markov-domain.md), [`tick-domain`](notes/tick-domain.md), [`phase-a-g-semimarkov`](notes/phase-a-g-semimarkov.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/LevelCEnd`](Trial/Power/LevelCEnd.lean) | Claims on models with durations, with each step read at the end of the event (states the empty claims of LevelCSelection, TickReadings, SemiMarkovReadings anew) |
| version | [`Power/P5aExpClaims`](Trial/Power/P5aExpClaims.lean) | If scaling all capabilities keeps the order of present power, its sum is of exponentials |
| version | [`Power/SMSplitGoalVerdict`](Trial/Power/SMSplitGoalVerdict.lean) | Splitting a wait with the goals kept: the repaired claims hold (proves the claims of SMSplitGoalUnit) |
| version | [`Power/Z2Match`](Trial/Power/Z2Match.lean) | Composition axioms asked only where the capabilities multiply: statements (states the claims; Z2MatchProof decides them) |
| version | [`Power/Z2MatchEnd`](Trial/Power/Z2MatchEnd.lean) | Individual and present power from axioms, composed only where capabilities multiply (eight claims, six proved here; the others in Z2MatchEndMean and Z2MatchEndNot) |
| version | [`Power/Z2MatchEndMean`](Trial/Power/Z2MatchEndMean.lean) | With whole time steps, formula (2) for individual power forces the capability's power form |
| version | [`Power/Z2MatchEndRescale`](Trial/Power/Z2MatchEndRescale.lean) | With whole time steps, formula (2) holds for a rescaled capability |
| version | [`Power/Z2MatchProof`](Trial/Power/Z2MatchProof.lean) | Individual and present power composed only where capabilities multiply: the proofs (proves the claims of Z2Match; two of them fail without a sign condition) |
| verdicts | [`Power/LevelCSelection`](Trial/Power/LevelCSelection.lean) | Candidate axioms for the form of a capability on models with durations, with verdicts (its 25 claims on the form hold emptily; LevelCEnd states them anew, steps read at the event's end) |
| needed | [`Power/I6nI2aNot`](Trial/Power/I6nI2aNot.lean) | Two claims that a pair of axioms of individual power exclude each other are false |
| needed | [`Power/SMCounter`](Trial/Power/SMCounter.lean) | On models with durations a claim on weighted present power fails: the counterexample (SMCounterP4 completes the disproof) |
| needed | [`Power/SMCounterP4`](Trial/Power/SMCounterP4.lean) | A claim on the form of weighted present power on models with durations is false (the final form of the verdict of SMCounter; its hypotheses are theorems now) |
| needed | [`Power/SMCounterWF`](Trial/Power/SMCounterWF.lean) | A stronger variant of the false claim on weighted present power is false too (also follows from SMCounterP4: this variant implies the claim that is false there) |
| needed | [`Power/SMFirstIP`](Trial/Power/SMFirstIP.lean) | Two claims on the form of individual power on models with durations are false (the repairs `SMFirstTheoremIPSepC01`, `SMFirstTheoremIPC01` are proved in the core library) |
| needed | [`Power/SMFirstTEv`](Trial/Power/SMFirstTEv.lean) | A claim on which sequences of present power a model with durations can realise is false (the first two of its three theorems are proved without the hypothesis in SMFirstTEvClaim) |
| needed | [`Power/SMInstClaims`](Trial/Power/SMInstClaims.lean) | Two claims on trajectory power read at every instant are false |
| needed | [`Power/SMInstTCoupledEx`](Trial/Power/SMInstTCoupledEx.lean) | Splitting a wait: one coupling of the goals leaves no path of power, another gives one |
| needed | [`Power/SMSplitGoal`](Trial/Power/SMSplitGoal.lean) | Splitting a wait with the humans' goals kept: definitions, and two claims that are false (defines the splits that the other SMSplitGoal files use; SMSplitGoalVerdict has the repairs) |
| needed | [`Power/Z2Empty`](Trial/Power/Z2Empty.lean) | Four claims on a component that is decided at once are empty: nothing meets their axioms |
| needed | [`Power/Z2EmptyEnd`](Trial/Power/Z2EmptyEnd.lean) | Eight more claims on a component that is decided at once are empty |
| needed | [`Power/Z2MatchEndNot`](Trial/Power/Z2MatchEndNot.lean) | With whole time steps one claim on formula (2) fails: a capability without the power form |
| needed | [`Power/Z2MatchEndStrict`](Trial/Power/Z2MatchEndStrict.lean) | The composition axiom asked only where capabilities multiply is strictly weaker |
| example | [`Power/SemiMarkovExamples`](Trial/Power/SemiMarkovExamples.lean) | Examples of the SemiMarkov domain |
| example | [`Power/TickExamples`](Trial/Power/TickExamples.lean) | Examples of the Tick domain |
| example | [`Power/Z2MatchEndModel`](Trial/Power/Z2MatchEndModel.lean) | The axioms of the claims in Z2MatchEnd can be met together (so the claims of Z2MatchEnd are not empty) |
| example | [`Power/Z2MatchModel`](Trial/Power/Z2MatchModel.lean) | The axioms of the claims in Z2Match can be met together (so the claims of Z2Match are not empty) |
| tools | [`Power/SMInstTCoupled`](Trial/Power/SMInstTCoupled.lean) | Splitting a wait while the humans' goals stay coupled: the possible definitions compared (SMInstTCoupledEx has the results on them) |
| tools | [`Power/SMLevels`](Trial/Power/SMLevels.lean) | Three claims on the forms of individual and present power on models with durations (states three claims, all false (SMFirstIP, SMCounterP4); their repairs are in the core library) |
| tools | [`Power/SMSplitGoalCover`](Trial/Power/SMSplitGoalCover.lean) | Splitting a wait with the goals kept: the repaired claims follow from weak coverage (used in SMSplitGoalVerdict) |
| tools | [`Power/SMSplitGoalGac`](Trial/Power/SMSplitGoalGac.lean) | Splitting a wait with the goals kept: capabilities stay the same, so weak coverage holds (used in SMSplitGoalVerdict) |
| tools | [`Power/SMSplitGoalSit`](Trial/Power/SMSplitGoalSit.lean) | Splitting a wait with the goals kept: the split model and its laws |
| tools | [`Power/SMSplitGoalUnit`](Trial/Power/SMSplitGoalUnit.lean) | Splitting a wait with the goals kept: the repaired claims side by side (states the repaired claims; the proofs are in SMSplitGoalVerdict) |
| tools | [`Power/SemiMarkovReadings`](Trial/Power/SemiMarkovReadings.lean) | The EMPO paper's formulas and five claims on axioms of power, on models with durations (its five claims are decided in LevelCEnd, I6nI2aNot, P5aExpClaims and Z2Empty) |
| tools | [`Power/TickReadings`](Trial/Power/TickReadings.lean) | Five claims on axioms of capability, individual and present power, with whole time steps (its five claims are decided in LevelCEnd, I6nI2aNot, P5aExpClaims and Z2Empty) |
| tools | [`Power/Z2MatchEndMap`](Trial/Power/Z2MatchEndMap.lean) | A capability changed by a function: what carries over |

### Goals as trajectories: which count of possibilities

If a goal is a course of events, which weighted count of courses do the axioms leave?

* **Main theorem** [`firstTheoremCountTree`](SafeAgents/Power/Axioms/CountTreeFirst.lean#L1053): `FirstTheoremCountTree` holds: with `countG_form` the realised rule (`countRecAt_rule`) is the local rule of `V_θ` (`n2CountTheta_localRule`), and the two counts agree by induction on the rank.
* **Main theorem** [`firstTheoremCountGraph`](SafeAgents/Power/Axioms/CountGraph.lean#L225): `FirstTheoremCountGraph` holds: on 𝒟₀ the count is `V_θ` (`firstTheoremCountTree`); at a state of a graph, by induction on the rank, the pairs are those of `V_θ`, every such multiset is realised on 𝒟₀ (`countReal_gen`; a lone successor has the aim probability 1, `RoundModel.aimProb_only`), and ….
* **Main theorem** [`firstTheoremCountKinds`](SafeAgents/Power/CountKindThm.lean#L95): `FirstTheoremCountKinds` holds: `firstTheoremCountKindRule` gives a discount and an exponent for each kind, and `kind_one_exponent` makes the exponents agree.
* **Read first**: `TrajCount` (the count), `TrajCountAxioms`, `CountKind…` (events of several kinds), `CountInfo…` (partial observability).
* Notes: [`phase-b-trajectory-count`](notes/phase-b-trajectory-count.md), [`goals`](notes/goals.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (6) | [`Power/CountKind`](SafeAgents/Power/CountKind.lean) | Events of different kinds, 2: a rule for each kind of event |
| R (2) | [`Power/CountKindExp`](SafeAgents/Power/CountKindExp.lean) | Events of different kinds, 3: (C1) forces one exponent for all kinds |
| R (1) | [`Power/CountKindThm`](SafeAgents/Power/CountKindThm.lean) | Events of different kinds, 4: the characterisation |
| P | [`Power/CountInfoB4`](SafeAgents/Power/CountInfoB4.lean) | Question B4: REC leaves no choice of the events of a trajectory goal |
| tools | [`Power/CountSM`](SafeAgents/Power/CountSM.lean) | The count on models with durations: the axioms (definitions only; the theorem is in CountSMUnique) |
| tools | [`Power/CountSMCounts`](SafeAgents/Power/CountSMCounts.lean) | The count on models with durations: the counts that are compared (definitions of the counts, with their recursions) |
| tools | [`Power/TrajCount`](SafeAgents/Power/TrajCount.lean) | The weighted count of trajectories on a finite model (definitions; its powContribution is goalContribution of IPPointwiseGen, another name) |
|  | [`Power/TrajCountNonneg`](SafeAgents/Power/TrajCountNonneg.lean) | The kernel to the next waypoint is not negative |
|  | [`Power/TrajCountPaths`](SafeAgents/Power/TrajCountPaths.lean) | The solution of `V = 1 + K V` as a sum over paths |
|  | [`Power/TrajCountRank`](SafeAgents/Power/TrajCountRank.lean) | Rank facts for the weighted trajectory count |
|  | [`Power/TrajCountReach`](SafeAgents/Power/TrajCountReach.lean) | The reach capability at the next waypoint, and uniqueness for a listed kernel |
|  | [`Power/TrajCountSeq`](SafeAgents/Power/TrajCountSeq.lean) | The capability of a waypoint sequence, by its first leg (boundary values 0) |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/CountAct`](Trial/Power/CountAct.lean) | Which weight of an action does its split into copies force? |
| version | [`Power/CountActModel`](Trial/Power/CountActModel.lean) | The count with weights on actions at one state, and aims when several robots act (trees are in CountActTree; the aim probability with several robots stands only here) |
| version | [`Power/CountActTree`](Trial/Power/CountActTree.lean) | The count with weights on actions, on trees |
| version | [`Power/CountInfo`](Trial/Power/CountInfo.lean) | The count under partial observation, with world states as the events of a goal (beside the reading with observed states in CountInfoObs) |
| version | [`Power/CountInfoBlind`](Trial/Power/CountInfoBlind.lean) | Observed states as events: the recursion axiom alone gives the paths of world states (gives the recursion; the count that solves it is in CountInfoCell) |
| version | [`Power/CountInfoC1`](Trial/Power/CountInfoC1.lean) | Observed states as events: which count depends on their probabilities alone? |
| version | [`Power/CountInfoCell`](Trial/Power/CountInfoCell.lean) | Observed states as events: the one count that the recursion axiom selects |
| version | [`Power/CountInfoObs`](Trial/Power/CountInfoObs.lean) | The count under partial observation, with observed states as the events of a goal (beside the reading with world states in CountInfo) |
| version | [`Power/CountKindRobots`](Trial/Power/CountKindRobots.lean) | Several robots that act at once count as one robot with joint actions (count theorem = firstTheoremCountGraphN2 with joint actions; only lemma isPolicy_robots is new) |
| version | [`Power/CountRand`](Trial/Power/CountRand.lean) | The count where a move takes a random time: two rules, each from its own axiom (two rules side by side: chance over the wait, or the capability of the wait) |
| version | [`Power/CountRandCap`](Trial/Power/CountRandCap.lean) | A move of random time: the axiom read through the mean discount of the count (gives the same rule as the axiom on chance in CountRand) |
| version | [`Power/CountSMFirst`](Trial/Power/CountSMFirst.lean) | The count on models with durations: the split of a wait forces the discount (gives the two functions of the wait; CountSMUnique adds that the count is the only one) |
| version | [`Power/CountSMUnique`](Trial/Power/CountSMUnique.lean) | The count on models with durations: the axioms leave one count |
| link | [`Power/CountActLink`](Trial/Power/CountActLink.lean) | Splitting an action anywhere in a tree keeps the count; the link to models in rounds (the split at any depth of a tree; unit weights give the count of the Round domain) |
| link | [`Power/TrajCountAgree`](Trial/Power/TrajCountAgree.lean) | The weighted count of trajectories is the sum over the goals, for a natural exponent (recursion against integral over goals; natural exponent, any contribution function) |
| link | [`Power/TrajCountListed`](Trial/Power/TrajCountListed.lean) | Three definitions of the count over a list of goals agree |
| link | [`Power/TrajCountPower`](Trial/Power/TrajCountPower.lean) | The weighted trajectory count and individual power, `2^(I_h) = V_h` |
| link | [`Power/TrajCountReal`](Trial/Power/TrajCountReal.lean) | The weighted count of trajectories is the sum over the goals, for any real exponent (from TrajCountAgree, for the contribution with a real exponent) |
| link | [`Power/TrajCountRound`](Trial/Power/TrajCountRound.lean) | The weighted trajectory count is the weighted count of the Round domain |
| link | [`Power/TrajCountRoundPower`](Trial/Power/TrajCountRoundPower.lean) | The count of the Round domain realises the weighted trajectory count |
| link | [`Power/TrajCountTree`](Trial/Power/TrajCountTree.lean) | The weighted trajectory count on a tree is the count of the state goals |
| verdicts | [`Power/CountInfoBelief`](Trial/Power/CountInfoBelief.lean) | Observed states as events: the recursion of the count on beliefs about the hidden state |
| verdicts | [`Power/CountInfoLinear`](Trial/Power/CountInfoLinear.lean) | Observed states as events: for exponent 1 the count meets the recursion axiom (together with CountInfoRec: exactly for exponent 1) |
| verdicts | [`Power/CountKindSplitCount`](Trial/Power/CountKindSplitCount.lean) | When the count with durations does not see that a round has two sub-rounds |
| verdicts | [`Power/CountRandSplit`](Trial/Power/CountRandSplit.lean) | A move of random time: both rules let a wait be split into two waits (so this axiom does not decide between the two rules) |
| verdicts | [`Power/CountSMReadings`](Trial/Power/CountSMReadings.lean) | The count on models with durations: which of two counts meets the axioms |
| verdicts | [`Power/TrajCountAxioms`](Trial/Power/TrajCountAxioms.lean) | The axioms of the EMPO paper for the weighted trajectory count (mostly TrajCountGoalAxioms applied to trajectory goals; the scaling of capabilities stands only here) |
| verdicts | [`Power/TrajCountGoalAxioms`](Trial/Power/TrajCountGoalAxioms.lean) | The axioms of the EMPO paper for a goal set with volumes |
| needed | [`Power/CountInfoRec`](Trial/Power/CountInfoRec.lean) | Observed states as events: two axioms on the count agree only for exponent 1 (no count meets both axioms for another exponent) |
| needed | [`Power/TrajCountAxiomsNot`](Trial/Power/TrajCountAxiomsNot.lean) | Axioms of the EMPO paper that the weighted trajectory count does not satisfy |
| example | [`Power/TrajCountTreeModel`](Trial/Power/TrajCountTreeModel.lean) | The hypotheses of the tree theorems hold on the trees of the Round domain (a check that the hypotheses of the tree theorems can hold together) |
| tools | [`Power/CountInfoChain`](Trial/Power/CountInfoChain.lean) | Chain models with a map from states to observations |
| tools | [`Power/CountInfoFork`](Trial/Power/CountInfoFork.lean) | Two ways to observe the same fork, the models of a counterexample (the models of the proof in CountInfoRec) |
| tools | [`Power/CountInfoPaths`](Trial/Power/CountInfoPaths.lean) | Sequences of goals as paths of the graph (for CountInfoC1) |
| tools | [`Power/CountInfoTree`](Trial/Power/CountInfoTree.lean) | The tree of all sequences of labels (for CountInfoC1) |
| tools | [`Power/CountKindSplit`](Trial/Power/CountKindSplit.lean) | A round played in two sub-rounds, such as two agents who move one after the other (the counts of such a round are in CountKindSplitCount) |
| tools | [`Power/TrajCountGraph`](Trial/Power/TrajCountGraph.lean) | The graph of the waypoints of a game form |
| tools | [`Power/TrajCountSmallTrees`](Trial/Power/TrajCountSmallTrees.lean) | The weighted trajectory count on two small trees (for the counterexamples in TrajCountAxiomsNot) |

### Renaming, and the order of simultaneous events

Do the metrics ignore names, and the order in which simultaneous moves are written?

* **Read first**: `Relabel`, `RelabelModels`; `Models/Reorder`.
* Notes: [`power-axiomatics`](notes/power-axiomatics.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`Power/RelabelLinear`](SafeAgents/Power/RelabelLinear.lean) | Linear metrics along maps of models |
|  | [`Models/RelabelPolicy`](SafeAgents/Models/RelabelPolicy.lean) | Closing a model along maps of signatures and states |
|  | [`Power/RelabelSeq`](SafeAgents/Power/RelabelSeq.lean) | The capability of a waypoint sequence along maps of models |
|  | [`Power/RelabelWaypoint`](SafeAgents/Power/RelabelWaypoint.lean) | The kernel to the next waypoint along a map of models |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Power/RelabelCountW`](Trial/Power/RelabelCountW.lean) | Relabelling on the Round domain, counts on graphs and counts with masses |
| version | [`Power/RelabelRound`](Trial/Power/RelabelRound.lean) | Relabelling on models in rounds: capability, individual power, present power (invariance at each level follows from what the level depends on) |
| version | [`Power/RelabelRoundTL`](Trial/Power/RelabelRoundTL.lean) | Relabelling on models in rounds: power along a trajectory and long-term power |
| version | [`Power/RelabelSM`](Trial/Power/RelabelSM.lean) | Relabelling on the SemiMarkov domain |
| version | [`Power/RelabelTick`](Trial/Power/RelabelTick.lean) | Invariance under relabelling on the Tick domain |
| verdicts | [`Models/ReorderGoals`](Trial/Models/ReorderGoals.lean) | The capability of a goal under reorderings of hidden sub-moves |
| verdicts | [`Models/ReorderMetrics`](Trial/Models/ReorderMetrics.lean) | Linear metrics under reorderings of hidden sub-moves (false for all linear metrics (counterexample), true for goal-attainment capability) |
| verdicts | [`Models/ReorderPerm`](Trial/Models/ReorderPerm.lean) | Every order of a simultaneous event is a reordering (any number of players in one event) |
| verdicts | [`Power/RelabelLevels`](Trial/Power/RelabelLevels.lean) | Relabelling changes no level of power above the capability, on the general layer (the forms of the paper meet the axioms of invariance) |
| verdicts | [`Power/RelabelModelsClosure`](Trial/Power/RelabelModelsClosure.lean) | The relations of relabelling are reflexive, symmetric and transitive (a check of the definition: "relabelled" is an equivalence relation; no file uses it) |
| verdicts | [`Power/RelabelTraj`](Trial/Power/RelabelTraj.lean) | The weighted trajectory count is invariant under relabelling |
| verdicts | [`Power/RelabelUnique`](Trial/Power/RelabelUnique.lean) | A model has exactly one relabelled model along given bijections (a check of the definition: there is exactly one relabelled model; no file uses it) |
| needed | [`Power/RelabelReader`](Trial/Power/RelabelReader.lean) | A capability object that is not invariant under relabelling |
| tools | [`Models/Reorder`](Trial/Models/Reorder.lean) | Two players who move at once: the order of one pair of hidden moves does not matter (one pair, movers independent; a case of IsHiddenSwapAt in ReorderSwap (isHiddenSwapAt)) |
| tools | [`Models/ReorderChain`](Trial/Models/ReorderChain.lean) | The law of the n-th waypoint depends only on the law of the next waypoint |
| tools | [`Models/ReorderClosure`](Trial/Models/ReorderClosure.lean) | The reordering of hidden sub-moves as a relation (any number of swaps; what the metrics do is in ReorderMetrics) |
| tools | [`Models/ReorderSwap`](Trial/Models/ReorderSwap.lean) | Models that differ by swapped pairs, and their waypoint chains (the general relation between two such models) |
| tools | [`Power/Relabel`](Trial/Power/Relabel.lean) | Relabelling of models, signatures and game forms (defines the relation; every linear metric is invariant) |
| tools | [`Power/RelabelModels`](Trial/Power/RelabelModels.lean) | Relabelling of profiles, joint policies, goal sets, records and world models (defines the relation for whole models; goal-attainment capability is invariant) |
| tools | [`Power/RelabelPath`](Trial/Power/RelabelPath.lean) | Relabelling of moves, histories and path laws |
| tools | [`Power/RelabelRoundClosure`](Trial/Power/RelabelRoundClosure.lean) | Relabelling on models in rounds is an equivalence relation |
| tools | [`Power/RelabelRoundCount`](Trial/Power/RelabelRoundCount.lean) | Relabelling on models in rounds: the count on trees (its theorem is the case of trees of roundAxiomRelabelCount_of_axiomCN1_dag) |

### Two plays side by side

What is the product of two models, with rounds, clocks or ticks?

* **Read first**: `Relations`, `Clocks`, `Product`, `SemiMarkovProduct`, `TickProduct`; the others are counter-models.
* Notes: [`parallel-evolution`](notes/parallel-evolution.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| needed | [`Parallel/Clocks`](Trial/Parallel/Clocks.lean) | Two plays with clocks side by side: two claims that fail, with counterexamples (what holds is in SafeAgents/Models/Domains/Parallel/Clocks) |
| needed | [`Parallel/OffMenu`](Trial/Parallel/OffMenu.lean) | Two plays side by side: claims that fail if a believed policy leaves the menu (refutes three claims each of TickProduct and SemiMarkovProduct) |
| needed | [`Parallel/OriginalCap`](Trial/Parallel/OriginalCap.lean) | Two plays side by side: a claim on the capability for a pair of goals that fails (if no wait has a discount above 1 the claim holds: SafeAgents/Power/Axioms/ParUnitCap) |
| needed | [`Parallel/Product`](Trial/Parallel/Product.lean) | Two plays side by side: the product may end inside an event, a counterexample (what holds is in SafeAgents/Models/Domains/Parallel/Product) |
| needed | [`Parallel/Relations`](Trial/Parallel/Relations.lean) | Two plays side by side: what holds between the product and its parts, and what fails (refutes four claims; its positive theorems wrap those of ParSyncRoundMain and ParPathTimeSampling) |
| needed | [`Parallel/SemiMarkovProduct`](Trial/Parallel/SemiMarkovProduct.lean) | Two plays side by side on the SemiMarkov domain: claims that fail, with counterexamples (the claims of TickProduct, for real times) |
| needed | [`Parallel/StuckEvent`](Trial/Parallel/StuckEvent.lean) | A component that stops in the middle of an event: the counter-model of the race product (used by Relations) |
| needed | [`Parallel/SubMoveWait`](Trial/Parallel/SubMoveWait.lean) | Two plays side by side: with a wait inside an event the capabilities do not multiply (refutes the repaired claim ParAGacDecidedOfWaypointEnd of Relations) |
| needed | [`Parallel/TickProduct`](Trial/Parallel/TickProduct.lean) | Two plays side by side on the Tick domain: claims that fail, with counterexamples (what holds is in SafeAgents/Models/Domains/Parallel/TickProduct) |
| example | [`Parallel/Examples`](Trial/Parallel/Examples.lean) | Examples of the parallel product over ℚ |
| covered | [`Parallel/UnitDiscount`](Trial/Parallel/UnitDiscount.lean) | Two plays side by side: the claim on pairs of goals holds if no discount is above 1 (contained in `SafeAgents.parA_gac_pair_ge_of_waypointEnd_of_subUnit`; the theorem named asks for less; here also the check that the counterexample to the original claim is outside) |

## Steerability

### Prevention along a path

How well can an overseer prevent things step by step, against the best that is possible?

* **Main theorem** [`Steerability.eventProp3a`](SafeAgents/Steer/EventProp3.lean#L125): Proposition 3 (a) for goals read event by event: the capability of a greedy overseer is at most the optimal one.
* [`Steerability.eventGoalMet_congr`](Trial/Steer/VersionsMoveOut.lean#L110): A goal on moves cannot tell two histories apart in which the robot makes the same moves in each event.
* **Read first**: `Sequential` (goals of prevention for whole paths), `EventCells`, `EventCap`, `EventGreedy` (read event by event). `VersionsMoveOut`: goals on what came out, not only on what the robot did.
* Notes: [`steerability`](notes/steerability.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (2) | [`Steer/EventCap`](SafeAgents/Steer/EventCap.lean) | The capability of a prevention goal read event by event |
| R (5) | [`Steer/EventCells`](SafeAgents/Steer/EventCells.lean) | Trajectory prevention goals event by event, the definitions |
| R (2) | [`Steer/EventGreedy`](SafeAgents/Steer/EventGreedy.lean) | The greedy overseer for goals read event by event |
| R (3) | [`Steer/Sequential`](SafeAgents/Steer/Sequential.lean) | Steerability over trajectory prevention goals |
| P | [`Steer/EventMove`](SafeAgents/Steer/EventMove.lean) | One move with an optimising mover, technical lemmas |
| P | [`Steer/EventProp3`](SafeAgents/Steer/EventProp3.lean) | Proposition 3 of the steerability note for goals read event by event |
| P | [`Steer/SequentialAux`](SafeAgents/Steer/SequentialAux.lean) | Steerability over trajectory prevention goals, auxiliary lemmas |
| P | [`Steer/SequentialImage`](SafeAgents/Steer/SequentialImage.lean) | The values of the image of the note's model as an event game form |
| version | [`Steer/SequentialCount`](SafeAgents/Steer/SequentialCount.lean) | The note's sequential model: the greedy recursion against the sum over the goals (integer exponents; EventChainPow has this for any chain of steps, with lemmas from here) |
| version | [`Steer/SequentialProp3`](SafeAgents/Steer/SequentialProp3.lean) | The note's sequential model: bounds by a greedy overseer and by the worst path (parts (a) and (e) of Proposition 3 of the steerability note) |
| version | [`Steer/SequentialReal`](SafeAgents/Steer/SequentialReal.lean) | The note's sequential model: the same comparison for real exponents, and steerability (EventChainPow has this for any chain of steps, with lemmas from here) |
| link | [`Steer/SequentialExact`](SafeAgents/Steer/SequentialExact.lean) | The exact capability satisfies the note's recursions (if the robot does not react within the step, or is deterministic) |
| tools | [`Steer/EventChain`](SafeAgents/Steer/EventChain.lean) | A greedy overseer over a chain of steps: the recursion against the sum over the goals (for goals read event by event; any power with Jensen's inequality) |
| tools | [`Steer/EventChainPow`](SafeAgents/Steer/EventChainPow.lean) | A greedy overseer over a chain of steps: the comparison for integer and real exponents (for goals read event by event) |
| tools | [`Steer/EventLaw`](SafeAgents/Steer/EventLaw.lean) | The law of one event and the recursion from event to event |
| tools | [`Steer/SequentialAttain`](SafeAgents/Steer/SequentialAttain.lean) | The optimum over trajectory prevention goals is attained (an overseer who reads only its information reaches the optimum, goals move by move) |
| tools | [`Steer/SequentialBounds`](SafeAgents/Steer/SequentialBounds.lean) | Laws and bounds of the note's sequential model |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Steer/EventObserve`](Trial/Steer/EventObserve.lean) | What the overseer has to observe for goals read event by event (counterpart of SequentialAttain, with a counterexample if only the state is observed) |
| version | [`Steer/EventSteer`](Trial/Steer/EventSteer.lean) | Steerability with goals read event by event (beside the steerability with goals read move by move; equal under EventAgree) |
| link | [`Steer/EventAgree`](Trial/Steer/EventAgree.lean) | Goals read event by event and goals read move by move (under the condition of one robot move per event) |
| link | [`Steer/EventImage`](Trial/Steer/EventImage.lean) | The note's sequential model with goals read event by event |
| link | [`Steer/SequentialWorst`](Trial/Steer/SequentialWorst.lean) | The worst-path product on the image of the note's model |
| link | [`Steer/VersionsMoveOut`](Trial/Steer/VersionsMoveOut.lean) | Goals of the overseer on what came out of the robot's moves (goals on moves are the goals on results that ignore the results) |
| needed | [`Steer/EventLiteral`](Trial/Steer/EventLiteral.lean) | A greedy recursion that promises more than the overseer can do, with a counterexample (the statement that holds is eventProp3a in EventProp3) |
| example | [`Steer/EventEx`](Trial/Steer/EventEx.lean) | Exact examples of goals read event by event (also shows where the two readings of a goal in EventAgree differ) |
| example | [`Steer/VersionsMoveOutDoor`](Trial/Steer/VersionsMoveOutDoor.lean) | The same moves, but not the same results: a door that may open (a robot that always pushes a door which may stay shut) |

### One robot

Which axioms leave the prevention steerability of one robot?

* **Main theorem** [`Steerability.prop1b`](SafeAgents/Steer/StrategicForm.lean#L335): Proposition 1(b) of the note, in bits, in both directions: with the unit `S [1/2] = −1` the factor is 1.
* [`Steerability.delayForm_iff`](Trial/Steer/VersionsDelay.lean#L141): The axioms with a shift for delay hold exactly for `κ ∑ log₂ x_i` with a `κ > 0`.
* [`Steerability.steerHardest_verdicts`](Trial/Steer/VersionsHardest.lean#L193): The verdicts for the version in which the hardest goal counts once more: the order of the goals does not matter; it rises with each capability and is continuous; what two lists share matters; a goal that is certain adds nothing; delay keeps the order; single goals add up over independent parts; the ….
* **Read first**: `Strategic` (definitions), `StrategicProps`, `StrategicForm`; `StrategicNull…` add the axiom that all robots that ignore the overseer count alike. `VersionsHardest`, `VersionsDelay`: two other lists for one robot.
* Notes: [`steerability`](notes/steerability.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (4) | [`Steer/Strategic`](SafeAgents/Steer/Strategic.lean) | Steerability in the strategic setting |
| R (1) | [`Steer/StrategicForm`](SafeAgents/Steer/StrategicForm.lean) | The form of one robot's prevention steerability |
| P | [`Steer/StrategicLists`](SafeAgents/Steer/StrategicLists.lean) | List lemmas for steerability in the strategic setting |
| P | [`Steer/StrategicProps`](SafeAgents/Steer/StrategicProps.lean) | Propositions 2, 7(c), 9(a) and equation (16) of the steerability note |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Steer/StrategicFormAtt`](Trial/Steer/StrategicFormAtt.lean) | The form of one robot's attainment steerability (goals that the robot reaches something, beside StrategicForm on goals of prevention) |
| version | [`Steer/StrategicFormAttCont`](Trial/Steer/StrategicFormAttCont.lean) | Continuity is not needed for the attainment form (the list of StrategicFormAtt without continuity, which follows) |
| version | [`Steer/StrategicFormPref`](Trial/Steer/StrategicFormPref.lean) | Which exponents the axioms on preference between goals leave |
| version | [`Steer/StrategicNull`](Trial/Steer/StrategicNull.lean) | The null axiom (robots that ignore the overseer count alike), for attainment goals (the axiom leaves only the exponent 1) |
| version | [`Steer/StrategicNullPrev`](Trial/Steer/StrategicNullPrev.lean) | The null axiom (robots that ignore the overseer count alike), for prevention goals |
| version | [`Steer/StrategicNullPrevAdd`](Trial/Steer/StrategicNullPrevAdd.lean) | The null axiom with single-goal additivity, prevention goals (the value is then a logarithm of the share that the overseer can move) |
| version | [`Steer/VersionsDelay`](Trial/Steer/VersionsDelay.lean) | One robot: delay shifts steerability by an amount that may depend on the number of goals (delay shifts S by an amount that may depend on the number of goals) |
| version | [`Steer/VersionsHardest`](Trial/Steer/VersionsHardest.lean) | One robot: the goal that is hardest to reach counts once more (steerability in which the hardest goal counts once more; verdicts on all axioms for one robot) |
| link | [`Steer/StrategicNullEx`](Trial/Steer/StrategicNullEx.lean) | The attainment steerability with and without the null axiom (also: at exponent 1 the value is at least the Shannon capacity) |
| link | [`Steer/StrategicObsModel`](Trial/Steer/StrategicObsModel.lean) | The overseer as the player of a power model (the overseer's power is the robot's attainment steerability) |
| verdicts | [`Steer/StrategicDiscount`](Trial/Steer/StrategicDiscount.lean) | Discounting the attainment steerability |
| tools | [`Steer/StrategicRange`](Trial/Steer/StrategicRange.lean) | Which capabilities and which values a robot can have (the domain of the axioms: which lists of capabilities occur) |
| tools | [`Steer/StrategicSupp`](Trial/Steer/StrategicSupp.lean) | The laws of a strategic setting at the outcomes that occur |

### A fleet of robots

Which axioms leave the aggregate over several robots, with kinds and with weights?

* **Main theorem** [`Steerability.fleet_iff`](SafeAgents/Steer/StrategicFleetSuff.lean#L232): The characterisation of F with the unit fixed: if in addition a single robot of steerability 1 has the aggregate 1, the functional is `fleet ξ` itself.
* **Main theorem** [`Steerability.kindForm_iff`](SafeAgents/Steer/StrategicKinds.lean#L437): The characterisation for robots of several kinds: a functional on fleets of robots with a kind and a steerability has the form with one requirement for each kind iff it satisfies the axioms and is, for a single robot of a fixed kind, additive up to a constant.
* **Main theorem** [`Steerability.kind_sP8_iff`](SafeAgents/Steer/StrategicKinds.lean#L449): (sP8) for a robot of every kind leaves no weights (finding on Proposition 14 of the note): if the aggregate of a single robot of any fixed kind is additive in its steerability, then the aggregate is the anonymous F, up to a positive factor.
* **Main theorem** [`Steerability.powerWeight_iff`](SafeAgents/Steer/StrategicPower.lean#L179): Proposition 15 from axioms, in both directions: a functional on fleets of robots with a power in `P` and a real steerability is `−(κ/ξ) log₂ ∑_r 2^(−ξ (S_r − κ′ I_r))` with `κ, ξ > 0` and `κ′ ≥ 0` iff it satisfies the fleet axioms with the power as the kind (`KindAxioms`), a single robot of more ….
* [`Steerability.fleetCost_iff`](Trial/Steer/VersionsFleetCost.lean#L160): The same with the unit: if a single robot with `S = 1` gives `F = 1`, exactly `fleetCost δ ξ` with one `ξ > 0` is left.
* [`Steerability.requirementForm_iff`](Trial/Steer/VersionsRequirement.lean#L215): The steerability of a fleet whose requirements are a power of the power: exactly `−(κ/ξ) log₂ ∑_r 2^(−ξ (S_r − κ' I_r^p))` meets the axioms for robots of several kinds with the power as the kind, "more power never raises `F`", "a robot of steerability 0 has at most `F = 0`" and the law for the ….
* **Read first**: `StrategicFleetAxioms`, `StrategicFleetSuff`, `StrategicKinds`, `StrategicPower`. `StrategicProp…`, `StrategicProd…`, `StrategicJoint…` and `StrategicUncomp` follow the propositions of the steerability note on several robots. `VersionsFleetCost`: every further robot costs something; `VersionsRequirement`: the requirement as a power of the power.
* Notes: [`steerability`](notes/steerability.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (9) | [`Steer/StrategicFleetAxioms`](SafeAgents/Steer/StrategicFleetAxioms.lean) | The axioms for the fleet aggregate F |
| R (4) | [`Steer/StrategicKinds`](SafeAgents/Steer/StrategicKinds.lean) | The fleet axioms for robots of several kinds |
| P | [`Steer/StrategicFleetNec`](SafeAgents/Steer/StrategicFleetNec.lean) | The axioms imply the form of the fleet aggregate |
| P | [`Steer/StrategicFleetSep`](SafeAgents/Steer/StrategicFleetSep.lean) | Fleet functionals of separable form and the fleet axioms |
| P | [`Steer/StrategicFleetShift`](SafeAgents/Steer/StrategicFleetShift.lean) | The shift law of a fleet functional |
| P | [`Steer/StrategicFleetSuff`](SafeAgents/Steer/StrategicFleetSuff.lean) | The characterisation of the fleet aggregate F |
| P | [`Steer/StrategicFleetZero`](SafeAgents/Steer/StrategicFleetZero.lean) | The fleet axioms for values at most 0 |
| P | [`Steer/StrategicFleetZeroNec`](SafeAgents/Steer/StrategicFleetZeroNec.lean) | The characterisation of F⁰ on values at most 0 |
| P | [`Steer/StrategicPower`](SafeAgents/Steer/StrategicPower.lean) | Weights by power |
| P | [`Steer/StrategicWeight`](SafeAgents/Steer/StrategicWeight.lean) | Fleet aggregation without anonymity: the weighted aggregate |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Steer/StrategicFleetZeroCont`](Trial/Steer/StrategicFleetZeroCont.lean) | Fleet aggregate for values at most 0: continuity follows from the other axioms (the lists of StrategicFleetZeroNec and StrategicForm without continuity, which follows) |
| version | [`Steer/StrategicProp7b`](Trial/Steer/StrategicProp7b.lean) | The one fleet value that extends one robot's and does not change when robots merge (Proposition 7(b) of the steerability note) |
| version | [`Steer/StrategicWeightNec`](Trial/Steer/StrategicWeightNec.lean) | The fleet axioms without anonymity give the weighted aggregate (anonymity left out, so each robot has a weight; also: anonymity follows from (sP6)) |
| version | [`Steer/VersionsFleetCost`](Trial/Steer/VersionsFleetCost.lean) | Several robots: every further robot costs an amount of its own (F minus an amount for each further robot) |
| version | [`Steer/VersionsRequirement`](Trial/Steer/VersionsRequirement.lean) | The requirement for a robot as a power of its power (the requirement as a power of the robot's power) |
| link | [`Steer/StrategicJoint`](Trial/Steer/StrategicJoint.lean) | Attainment steerability of a fleet as a whole, against that of its robots (Proposition 8(b), (c) of the steerability note, any fleet) |
| link | [`Steer/StrategicJointPrev`](Trial/Steer/StrategicJointPrev.lean) | Prevention steerability of a fleet as a whole, against that of its robots (its prop9b is weaker than prop9b_all in StrategicJointPrevMono) |
| link | [`Steer/StrategicJointPrevMono`](Trial/Steer/StrategicJointPrevMono.lean) | Joint-cell prevention is never harder than a robot's own prevention (stronger than Proposition 9(b) of the note, for every exponent) |
| link | [`Steer/StrategicJointPrevProd`](Trial/Steer/StrategicJointPrevProd.lean) | Prevention capabilities of a fleet of independent robots, from those of each robot (Proposition 9(b), (c) of the steerability note) |
| link | [`Steer/StrategicJointPrevSim`](Trial/Steer/StrategicJointPrevSim.lean) | To prevent something in every robot at once: the value for a fleet of independent robots (Proposition 9(c) of the steerability note) |
| link | [`Steer/StrategicProp8`](Trial/Steer/StrategicProp8.lean) | In a fleet of independent robots the joint attainment steerability is the sum (Proposition 8(a) of the steerability note) |
| verdicts | [`Steer/StrategicUncomp`](Trial/Steer/StrategicUncomp.lean) | Can other robots make up for one robot's loss of steerability? (Proposition 6 of the steerability note; about the aggregate over a fleet) |
| needed | [`Steer/StrategicFleetIndep`](Trial/Steer/StrategicFleetIndep.lean) | The six axioms of the fleet aggregate F are independent |
| needed | [`Steer/StrategicJointEx`](Trial/Steer/StrategicJointEx.lean) | Two robots under one command, and two robots with a shared coin (the bounds of StrategicJoint are sharp, and fail if the robots are not independent) |
| needed | [`Steer/StrategicJointNoise`](Trial/Steer/StrategicJointNoise.lean) | Noise in another robot: for which exponents a fleet is as steerable as each robot (the robots' values do not determine the fleet's; exact range of the exponent) |
| needed | [`Steer/StrategicObs`](Trial/Steer/StrategicObs.lean) | Which lists of steerabilities a fleet can have (for prevention the values are the numbers at most 0, so a claim of the note fails) |
| example | [`Steer/StrategicFreeRobot`](Trial/Steer/StrategicFreeRobot.lean) | A robot whose behaviour the overseer selects freely: its values, alone and in a fleet |
| example | [`Steer/StrategicJointPrevEx`](Trial/Steer/StrategicJointPrevEx.lean) | Prevention values of two robots under one command, and of two with a shared coin (also refutes a sentence of the note on the shared coin) |
| tools | [`Steer/StrategicIndep`](Trial/Steer/StrategicIndep.lean) | Independent behaviours on the strategic setting |
| tools | [`Steer/StrategicProdCoord`](Trial/Steer/StrategicProdCoord.lean) | The robots of a product fleet keep their capabilities |
| tools | [`Steer/StrategicProdLaw`](Trial/Steer/StrategicProdLaw.lean) | The product law of a product fleet (for StrategicProp8 and StrategicProdCoord) |
| tools | [`Steer/StrategicWeightSize`](Trial/Steer/StrategicWeightSize.lean) | The weighted aggregate for fleets of one size (main step for StrategicWeightNec) |

## Responsibility, ambiguity, groups

### Our models as trees of the responsibility library

Do the theorems of the responsibility library hold on our models?

* **Main theorem** [`Resp.treeView_wf`](SafeAgents/Resp/Unfold.lean#L1699): the view of a well-formed model under a profile that is a policy is a well-formed tree, if no label recurs along a history among the decision moves of the opened players (question D8).
* **Main theorem** [`Resp.viewRb_lbods_allAgents`](SafeAgents/Resp/ApplyVoid.lean#L414): variant 1: all deciding movers together bear exactly 1 on a model without uncertainty, for every play in an outcome set that they can avoid.
* **Main theorem** [`Resp.noVoid_clbodm`](SafeAgents/Resp/ApplyVoid.lean#L376): variant 0 has no voids on a model without uncertainty.
* [`Resp.share_gap_eq_lots`](Trial/Resp/VersionsLots.lean#L247): The gap is exactly the part due to the lots: for an event that has happened, that all players together could have avoided for sure, on a tree without ambiguity.
* [`Resp.lots_mean_eq`](Trial/Resp/VersionsLotsMean.lean#L227): If every lot shows in what is decided after it, what the lots add has the mean 0, whatever the players do and however ambiguity is settled.
* **Read first**: `Unfold` (the view as a tree), `UnfoldClosed`, `Apply` and `ApplyVoid` (the theorems). `VersionsLots…`: the part of an outcome that is due to lots.
* Notes: [`responsibility-bridge`](notes/responsibility-bridge.md), [`responsibility_theory`](notes/responsibility_theory.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`Resp/Apply`](SafeAgents/Resp/Apply.lean) | Theorems of the responsibility library on unfolded models |
| R (1) | [`Resp/ApplyVoid`](SafeAgents/Resp/ApplyVoid.lean) | No responsibility voids on models without uncertainty |
| R (8) | [`Resp/Unfold`](SafeAgents/Resp/Unfold.lean) | The unfolding into the responsibility library's own trees |
| R (5) | [`Resp/UnfoldClosed`](SafeAgents/Resp/UnfoldClosed.lean) | The closed model of the unfolding, with ambiguity resolved per history |
| P | [`Resp/ApplyPlay`](SafeAgents/Resp/ApplyPlay.lean) | Plays and leaves of the tree view; no responsibility without an own decision |
| P | [`Resp/UnfoldAttain`](SafeAgents/Resp/UnfoldAttain.lean) | Every resolution of the unfolded tree belongs to a resolution per history |
| P | [`Resp/UnfoldLike`](SafeAgents/Resp/UnfoldLike.lean) | The likelihoods of the unfolded tree are those of the closed model |
| P | [`Resp/UnfoldMark`](SafeAgents/Resp/UnfoldMark.lean) | The probability of reaching a node of a tree, and events that mark a node |
| P | [`Resp/UnfoldParts`](SafeAgents/Resp/UnfoldParts.lean) | Partial histories and the parts of one move of the unfolding |
| P | [`Resp/UnfoldRes`](SafeAgents/Resp/UnfoldRes.lean) | The resolution of the unfolded tree that belongs to a resolution per history |
| tools | [`Resp/UnfoldReach`](SafeAgents/Resp/UnfoldReach.lean) | The probabilities of reaching the nodes of the unfolded tree |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| link | [`Resp/ApplyReading`](Trial/Resp/ApplyReading.lean) | Two measures of responsibility read as conditional probabilities of the model (variants 1 and 3) |
| link | [`Resp/Embed`](Trial/Resp/Embed.lean) | The embedding of a tree of the responsibility library into an event game form (the other direction, from models to trees, is in Unfold) |
| link | [`Resp/EmbedRoundTrip`](Trial/Resp/EmbedRoundTrip.lean) | A tree turned into a model and back is the same tree up to renaming |
| link | [`Resp/UnfoldCore`](Trial/Resp/UnfoldCore.lean) | When the likelihoods in a model's tree are the probabilities of the model (they agree if ambiguity is resolved per draw, or on tree-shaped models) |
| link | [`Resp/UnfoldProfile`](Trial/Resp/UnfoldProfile.lean) | The unfolded tree and the path law of a profile |
| link | [`Resp/VersionsLots`](Trial/Resp/VersionsLots.lean) | All players together, history by history: what they bear and what the lots add (the gap of responsibility is what the lots (and ambiguity) add, for each history) |
| link | [`Resp/VersionsLotsMean`](Trial/Resp/VersionsLotsMean.lean) | The mean of what the lots add to what all players bear together (the mean of what the lots add; it is 0 only if every lot is seen by those who decide after it) |
| verdicts | [`Resp/ApplyDominant`](Trial/Resp/ApplyDominant.lean) | No responsibility along a dominant plan, on unfolded models (holds for two of the five measures (variants 3 and 4)) |
| verdicts | [`Resp/ApplyGroups`](Trial/Resp/ApplyGroups.lean) | The responsibility of two groups together on unfolded models |
| verdicts | [`Resp/ApplySafe`](Trial/Resp/ApplySafe.lean) | Responsibility that a group can avoid, on unfolded models (holds for the variants 2 and 4) |
| verdicts | [`Resp/ApplyVariants`](Trial/Resp/ApplyVariants.lean) | Which axioms the five measures of responsibility meet on our models |
| needed | [`Resp/UnfoldPerState`](Trial/Resp/UnfoldPerState.lean) | Resolution of ambiguity per history and per draw differ |
| example | [`Resp/ApplyCheck`](Trial/Resp/ApplyCheck.lean) | One choice between a good and a bad end: the degrees of responsibility, computed (also shows that the hypotheses of the theorems can hold together) |
| example | [`Resp/Examples`](Trial/Resp/Examples.lean) | Embedded library examples and evaluated degrees |
| example | [`Resp/RecallCheck`](Trial/Resp/RecallCheck.lean) | A check of perfect group recall and the toy as a separating example |
| example | [`Resp/UnfoldToy`](Trial/Resp/UnfoldToy.lean) | The toy model unfolded into a tree of the responsibility library, by the kernel |
| tools | [`Resp/ApplyNode`](Trial/Resp/ApplyNode.lean) | Every possible decision draw is a node of the tree view (for ApplyReading) |
| tools | [`Resp/ApplyReach`](Trial/Resp/ApplyReach.lean) | Every node of the tree view can be reached without changing the play after it (for ApplyReading) |
| tools | [`Resp/ApplyRecall`](Trial/Resp/ApplyRecall.lean) | Complete information of a group, in the model and in the tree view (also a counterexample: to know the history alone is not enough) |
| tools | [`Resp/EmbedRenaming`](Trial/Resp/EmbedRenaming.lean) | Tools to compare a tree with the tree that its image gives back (for EmbedRoundTrip) |
| tools | [`Resp/Recall`](Trial/Resp/Recall.lean) | The recall predicates of an event game form (definitions of recall for single players and groups, and which implies which) |
| tools | [`Resp/UnfoldAt`](Trial/Resp/UnfoldAt.lean) | The likelihood from a node is a conditional probability in the closed model |

### Moves without probabilities, and groups that act as one

What is a value if the chances of a move are unknown, and what can a group do that shares its information?

* [`Groups.pooling_adds_nothing_iff`](Trial/Groups/Pooling.lean#L395): When pooling adds nothing: a characterisation.
* **Read first**: `Ambiguity/WorstCase`, `Ambiguity/Hidden`, `Groups/Pooling`.
* Notes: [`ambiguity`](notes/ambiguity.md), [`groups`](notes/groups.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Ambiguity/Hidden`](Trial/Ambiguity/Hidden.lean) | Ambiguity about whole trajectories: one hidden choice at the start (which of several models is right is not known; WorstCase treats each move separately) |
| version | [`Ambiguity/WorstCase`](Trial/Ambiguity/WorstCase.lean) | Ambiguity: the worst case is computed state by state (each move resolved separately; Hidden treats one choice for the whole play) |
| version | [`Groups/Pooling`](Trial/Groups/Pooling.lean) | Groups of agents: own information and pooled information |
| needed | [`Ambiguity/ForwardEx`](Trial/Ambiguity/ForwardEx.lean) | Responsibility and the place of an ambiguity: two examples (the reduction of Hidden does not carry over to responsibility) |
| needed | [`Ambiguity/RobustEx`](Trial/Ambiguity/RobustEx.lean) | A policy that is best against ambiguity now need not be best later (no policy is best from both states; the minimum at each state gives other numbers) |
| example | [`Ambiguity/PowerEx`](Trial/Ambiguity/PowerEx.lean) | Power under ambiguity: three versions that differ |
| example | [`Groups/GroupInfoEx`](Trial/Groups/GroupInfoEx.lean) | Groups of agents: what a group cannot tell apart, an example |
| example | [`Groups/PoolingEx`](Trial/Groups/PoolingEx.lean) | Two members and one coin: what pooled information adds, with exact numbers |

## Beliefs and inference

### What an AI player remembers and believes

When is the memory of an AI player a posterior, and when do two AI players agree?

* **Main theorem** [`Mind.agree_iff_propOn`](SafeAgents/Mind/ShareAgree.lean#L275): agreement, characterised (first reading): two AI players with one likelihood hold the same posterior after every shared record of positive probability under *both* priors iff the priors are proportional, without division, on each set of hypotheses that some record leaves possible.
* [`Mind.ReadingLaws.merge_iff_propOn`](Trial/Mind/VersionsAgreeIff.lean#L78): The beliefs merge almost surely under each law of the readings that both hold possible exactly if they are proportional on each set of hypotheses that give the readings the same law.
* [`Mind.isBeliefAt_errWorld_iff`](Trial/Mind/VersionsSensorSame.lean#L143): The memories have the same right beliefs.
* [`Mind.keepOld_order`](Trial/Mind/VersionsKeepOld.lean#L148): When the order does not matter for `keepOld`: always, except if each perception alone is possible and the two together are not.
* [`Mind.bayesLikeliest_subset`](Trial/Mind/VersionsLawSet.lean#L73): The second set is a part of the first.
* [`Mind.finer_never_worse`](Trial/Mind/VersionsSlowMemory.lean#L85): Without delay a finer memory never does harm.
* **Read first**: `Belief`, `BeliefExact`, `ShareAgree`; `VersionsAgree` and `VersionsAgreeIff` (agreement in the long run), `VersionsSensor` and `VersionsSensorSame` (sensors with errors). `VersionsKeepOld`, `VersionsLawSet`, `VersionsSlowMemory`: three other ways to update or remember.
* Notes: [`mind`](notes/mind.md), [`updating-axioms`](notes/updating-axioms.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (13) | [`Mind/Belief`](SafeAgents/Mind/Belief.lean) | The AI player's memory and its updating rules |
| R (4) | [`Mind/ShareAgree`](SafeAgents/Mind/ShareAgree.lean) | Two AI players that share all data: when their posteriors agree |
| P | [`Mind/BeliefExact`](SafeAgents/Mind/BeliefExact.lean) | A Bayes filter is a belief given the memory |
| P | [`Mind/BeliefFactor`](SafeAgents/Mind/BeliefFactor.lean) | The own policy factors out of the filter |
| P | [`Mind/BeliefMarkov`](SafeAgents/Mind/BeliefMarkov.lean) | The state with the memory is Markov |
| P | [`Mind/BeliefOcc`](SafeAgents/Mind/BeliefOcc.lean) | The fibres of the occupation measure are the filter |
| P | [`Mind/BeliefPath`](SafeAgents/Mind/BeliefPath.lean) | The occupation measure and the filter in the law of the paths |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Mind/Embedded`](Trial/Mind/Embedded.lean) | An embedded AI player (the memory as a part of the state of the world, with a small exact example) |
| version | [`Mind/ShareEvent`](Trial/Mind/ShareEvent.lean) | Sharing between two AI players, stated with the filter (ShareAgree with the likelihood that the filter gives, and two ways of sharing) |
| version | [`Mind/VersionsAgree`](Trial/Mind/VersionsAgree.lean) | In the long run a belief learns the law of the readings, and nothing else (the limit of a belief after many readings) |
| version | [`Mind/VersionsAgreeFinite`](Trial/Mind/VersionsAgreeFinite.lean) | When two AI players come to agree in the long run: finitely many readings (the same for finitely many readings) |
| version | [`Mind/VersionsAgreeIff`](Trial/Mind/VersionsAgreeIff.lean) | When two AI players come to agree in the long run (when two beliefs merge) |
| version | [`Mind/VersionsKeepOld`](Trial/Mind/VersionsKeepOld.lean) | To keep the old belief when something impossible is perceived (keep the old belief after something impossible, or go back to a fixed one; what depends on the order) |
| version | [`Mind/VersionsLawSet`](Trial/Mind/VersionsLawSet.lean) | A memory that stands for a set of laws (a set of laws: update all of them, or only those under which the record was most likely) |
| version | [`Mind/VersionsSensor`](Trial/Mind/VersionsSensor.lean) | A sensor with errors of its own can be moved into the world (sensors with errors of their own) |
| version | [`Mind/VersionsSlowMemory`](Trial/Mind/VersionsSlowMemory.lean) | Remembering takes time (a look into the memory takes time; more memory can be worse) |
| link | [`Mind/HypothesesMean`](Trial/Mind/HypothesesMean.lean) | Power if the model is uncertain: hypothesis known to the humans, or hidden from them |
| link | [`Mind/HypothesesReal`](Trial/Mind/HypothesesReal.lean) | Model uncertainty in the aggregate: the count with a real exponent (the inequality of HypothesesMean (natural exponents) for real exponents at least 1) |
| link | [`Mind/VersionsSensorFilter`](Trial/Mind/VersionsSensorFilter.lean) | Errors of the sensor or of the world: the same belief after each record (the same belief after each record, with an example) |
| link | [`Mind/VersionsSensorSame`](Trial/Mind/VersionsSensorSame.lean) | Errors of the sensor or of the world: the same plays, beliefs and values (the same beliefs and values as with the errors in the world) |
| verdicts | [`Mind/BeliefRecall`](Trial/Mind/BeliefRecall.lean) | An AI player whose memory is all that it has seen has perfect recall |
| verdicts | [`Mind/RecallNotEnough`](Trial/Mind/RecallNotEnough.lean) | Perfect recall alone does not make the posterior independent of the own policy (PerfectRecall alone does not make the posterior independent of the own policy: blind one-move route I counterexample with legal lifted policies) |
| example | [`Mind/HypothesesEx`](Trial/Mind/HypothesesEx.lean) | Hidden hypotheses: exact examples over ℚ (shows that the inequality of HypothesesMean can be strict) |
| example | [`Mind/ShareEventEx`](Trial/Mind/ShareEventEx.lean) | Sharing between two AI players: one small model, exact over ℚ |
| example | [`Mind/VersionsAgreeEx`](Trial/Mind/VersionsAgreeEx.lean) | To agree in the long run: two examples (beliefs that merge and never agree; a law that nobody expected) |
| example | [`Mind/VersionsAgreeStep`](Trial/Mind/VersionsAgreeStep.lean) | To agree in the long run: independent readings are not enough, they must be repeated (laws that change from step to step) |
| tools | [`Mind/VersionsAgreeLaw`](Trial/Mind/VersionsAgreeLaw.lean) | Independent readings: what a long record says about the hypotheses (independent readings; for VersionsAgree) |

### Models inside models

Does a model code that may contain itself have exactly one value?

* **Main theorem** [`Mind.fixedPoint_model_existsUnique`](SafeAgents/Mind/CodeFixedPointModel.lean#L373): (fixed-point construction) codes that may contain themselves have exactly one value, if inner values are discounted: if in the meaning of every code the expected total weight on inner values is at most `q < 1`.
* [`Mind.Union.existsUnique_of_nested`](Trial/Mind/VersionsUnion.lean#L116): Every code has exactly one value if there are no endless chains of codes, for models of different make.
* [`Mind.Union.existsUnique_of_lt_one`](Trial/Mind/VersionsUnion.lean#L163): Every code has exactly one value if inner values count little enough, for finitely many models of different make, also if models contain themselves: in each model the total weight of the inner values that are read, signs left aside, is on average at most some number smaller than 1.
* **Read first**: `Code`, `CodeInner`, `CodeFixedPointModel`. `VersionsUnion`: models of different make.
* Notes: [`mind`](notes/mind.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`Mind/Code`](SafeAgents/Mind/Code.lean) | Model codes |
| R (2) | [`Mind/CodeFixedPointModel`](SafeAgents/Mind/CodeFixedPointModel.lean) | MARKED fixed-point construction, for codes with a meaning |
| R (2) | [`Mind/CodeInner`](SafeAgents/Mind/CodeInner.lean) | Linear values that read the values of inner models |
| P | [`Mind/CodeFixedPoint`](SafeAgents/Mind/CodeFixedPoint.lean) | MARKED fixed-point construction for models that contain themselves |
| version | [`Mind/CodeDepth`](SafeAgents/Mind/CodeDepth.lean) | How deep models are nested inside models, and when cutting the nesting off is exact |
| version | [`Mind/CodeOrder`](SafeAgents/Mind/CodeOrder.lean) | Which references between codes allow inner models to be evaluated (also: the hypothesis RefersBelow of Code holds only if there is no code at all) |
| tools | [`Mind/CodeFinite`](SafeAgents/Mind/CodeFinite.lean) | Finitely many reachable beliefs, memories and codes |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Mind/VersionsUnion`](Trial/Mind/VersionsUnion.lean) | Models of different make, as one family (models inside models that differ in make, not only in data) |
| example | [`Mind/CodeFixedPointEx`](Trial/Mind/CodeFixedPointEx.lean) | Examples for codes that refer to codes, and to themselves |
| tools | [`Mind/VersionsUnionForm`](Trial/Mind/VersionsUnionForm.lean) | Models of different make, side by side (for VersionsUnion) |

### Assistance games

Can an assistance game be solved with the belief as the robot's memory?

* **Main theorem** [`CIRL.cirlStep_exact_rule`](SafeAgents/CIRL/BeliefPost.lean#L334): the posterior rule is exact in the assistance game: under every rule of the AI player on its memory, the memory written by `cirlStep` from the prior is a posterior of the label.
* **Main theorem** [`CIRL.Kitchen.reduction_rounds`](SafeAgents/CIRL/KitchenBelief.lean#L111): the reduction at the start, for every number of rounds: with the history (C0) and with the tilted belief (C1a) as the robot's memory, the value of the belief form at the start of `n` rounds is the mean over the prior of the values of the two labels.
* [`CIRL.right_iff_alike`](Trial/CIRL/VersionsBeliefOnly.lean#L232): The value read from the plain belief is right for all rewards and all values of the ends exactly if at each move that can come next discount times factor is alike for all labels that are possible after it, if the state after a move tells which move it was.
* [`CIRL.present_label_exact`](Trial/CIRL/VersionsWishes.lean#L91): The belief about the present wish is right if the filter predicts with the moves of the wish.
* [`CIRL.exists_best_rules`](Trial/CIRL/VersionsTeam.lean#L361): A best choice of rules exists, it needs no lots, and no choice with lots is better, if nobody in the team ever meets the same information twice.
* [`CIRL.tendsto_belief`](Trial/CIRL/VersionsHesitate.lean#L125): In the limit the density of the waiting time enters the belief.
* **Read first**: `Utility`, `Belief`; `Kitchen` is the worked example. `VersionsWishes`, `VersionsTeam`, `VersionsHesitate`: wishes that change, both rules chosen together, the time of an act as a sign.
* Notes: [`assistance-games`](notes/assistance-games.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (18) | [`CIRL/Belief`](SafeAgents/CIRL/Belief.lean) | The AI player's belief about the label, the belief form and route A |
| R (1) | [`CIRL/BeliefPost`](SafeAgents/CIRL/BeliefPost.lean) | The posterior rule is exact |
| R (44) | [`CIRL/Kitchen`](SafeAgents/CIRL/Kitchen.lean) | The kitchen, an assistance game with four movers |
| R (8) | [`CIRL/Utility`](SafeAgents/CIRL/Utility.lean) | Utility goals, the label, the prior and the values of an assistance game |
| P | [`CIRL/BeliefAlg`](SafeAgents/CIRL/BeliefAlg.lean) | Weighted lists behind the reduction of the belief value |
| P | [`CIRL/BeliefDefect`](SafeAgents/CIRL/BeliefDefect.lean) | The defect of a memory as a posterior |
| P | [`CIRL/BeliefMean`](SafeAgents/CIRL/BeliefMean.lean) | The value of the belief form is the mean of the values of the labels |
| P | [`CIRL/KitchenBelief`](SafeAgents/CIRL/KitchenBelief.lean) | The kitchen as a decision process on beliefs, for any number of rounds |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`CIRL/VersionsBelief`](Trial/CIRL/VersionsBelief.lean) | The corrected belief and the plain one, with one discount and one factor for all labels (one discount and one factor for all labels) |
| version | [`CIRL/VersionsBeliefOnly`](Trial/CIRL/VersionsBeliefOnly.lean) | When values that are read from the plain belief are right: alike weights are needed (the converse) |
| version | [`CIRL/VersionsBeliefRight`](Trial/CIRL/VersionsBeliefRight.lean) | When values that are read from the plain belief are right: alike weights suffice (values read from the plain belief: when they are right) |
| version | [`CIRL/VersionsHesitate`](Trial/CIRL/VersionsHesitate.lean) | How long somebody hesitates tells something, too (waiting in short steps: the time until an act enters the belief) |
| version | [`CIRL/VersionsTeam`](Trial/CIRL/VersionsTeam.lean) | A best pair of rules, if both read the same reward (principal and robot choose both rules together, with the same reward; example: VersionsTeamEx) |
| version | [`CIRL/VersionsWishes`](Trial/CIRL/VersionsWishes.lean) | Wishes that change during the play (moves may change what the principal wants; the belief about the present wish, with an example) |
| verdicts | [`CIRL/HiddenWorldOptimal`](Trial/CIRL/HiddenWorldOptimal.lean) | Optimal finite-horizon rules on hidden-state beliefs (optimal finite-horizon rules on hidden-state beliefs: pure argmax attains greatest sophV among menu-legal belief-based rules) |
| verdicts | [`CIRL/HiddenWorldPath`](Trial/CIRL/HiddenWorldPath.lean) | Path-law values of optimal hidden-belief rules (path-law value of the optimal finite-horizon hidden-belief rule and greatest fixed-procedure path-law value) |
| verdicts | [`CIRL/RoughJoinedStrands`](Trial/CIRL/RoughJoinedStrands.lean) | A person's beliefs about a robot that learns the person's wish (a small exact assistance-game model with beliefs about a robot learning a wish, power before and after, and the rule within limits) |
| example | [`CIRL/VersionsBeliefEx`](Trial/CIRL/VersionsBeliefEx.lean) | Two errors of the plain belief that cancel (two errors that cancel) |
| example | [`CIRL/VersionsBeliefTwo`](Trial/CIRL/VersionsBeliefTwo.lean) | Two buttons: a small assistance game in which the plain belief errs twice (the model that VersionsBeliefEx uses) |
| example | [`CIRL/VersionsTeamEx`](Trial/CIRL/VersionsTeamEx.lean) | Two examples on best pairs of rules (for VersionsTeam: lots can help if one player meets the same information twice; and acting to show a wish) |
| tools | [`CIRL/VersionsBeliefStep`](Trial/CIRL/VersionsBeliefStep.lean) | One step of the values that are read from the plain belief (for VersionsBeliefRight and VersionsBeliefOnly) |

### Active inference, and how to be satisfied with enough

How do the forms of the expected free energy compare, and what does a rule guarantee that stops at enough?

* **Main theorem** [`Mind.bayes_believesSuccessors`](SafeAgents/Mind/Inference.lean#L897): `bayes` believes only successors.
* **Main theorem** [`Mind.classicalEFE_le_sum_cost`](SafeAgents/Mind/InferenceRealJensen.lean#L171): classical at most sophisticated (Jensen): for one fixed behaviour with exact beliefs the classical expected free energy is at most the mean of the costs at the beliefs.
* [`Mind.riskStates_eq`](Trial/Mind/VersionsRiskStates.lean#L162): The risk on states is the risk on perceptions plus the mean distance of the predicted and the preferred law of the state given the perception.
* [`Mind.CostTime.timeEFE_le`](Trial/Mind/VersionsCostTime.lean#L241): Counted by time with a discount, the predicted cost of a policy is at most the mean cost at the beliefs, each cost discounted by its time.
* [`Mind.BeliefError.classicalEFE_le_add_error`](Trial/Mind/VersionsBeliefError.lean#L309): The predicted cost of a policy is at most what the agent computes at its beliefs, plus the error.
* [`Mind.OthersSeen.efeCost_merged`](Trial/Mind/VersionsOthersSeen.lean#L132): The cost with the moves of others is the present cost in the merged model.
* **Read first**: `Inference`, `InferenceReal…`, `Satisfice`. `VersionsCostTime`, `VersionsBeliefError`, `VersionsOthersSeen`: costs by time, wrong beliefs, moves of others that are perceived.
* Notes: [`active-inference`](notes/active-inference.md), [`aspiration`](notes/aspiration.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (11) | [`Mind/Inference`](SafeAgents/Mind/Inference.lean) | Active inference for any updating rule |
| R (3) | [`Mind/InferenceRealJensen`](SafeAgents/Mind/InferenceRealJensen.lean) | The expected free energy with the real logarithm, 4: classical against sophisticated, for one fixed behaviour |
| P | [`Mind/InferenceOcc`](SafeAgents/Mind/InferenceOcc.lean) | The occupation measure and linear metrics |
| P | [`Mind/InferenceReal`](SafeAgents/Mind/InferenceReal.lean) | The expected free energy with the real logarithm, 1: the risk term |
| P | [`Mind/InferenceRealInfo`](SafeAgents/Mind/InferenceRealInfo.lean) | The expected free energy with the real logarithm, 2: the reading by information |
| P | [`Mind/SatisficeTotals`](SafeAgents/Mind/SatisficeTotals.lean) | Satisficing active inference, 1: the classical expected free energy through totals of linear metrics |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Mind/InferenceRealHuman`](Trial/Mind/InferenceRealHuman.lean) | Expected free energy of a person with a goal: when it ranks one action before another (with an example of looking against going) |
| version | [`Mind/InferenceRealHumanModel`](Trial/Mind/InferenceRealHumanModel.lean) | A goal-conditioned expected-free-energy behaviour as a human model (goal-conditioned expected-free-energy behaviour as a HumanModel, with well-formedness, uncorrelatedness and aimed-policy legality) |
| version | [`Mind/Satisfice`](Trial/Mind/Satisfice.lean) | Active inference that stops at enough: between two attained values each value is attained (main result of three files; applies the guarantee for aspirations in Aspiration/RuleGuarantee) |
| version | [`Mind/VersionsBeliefError`](Trial/Mind/VersionsBeliefError.lean) | Beliefs that are a little wrong (beliefs that are a little wrong: how far the predicted cost is off) |
| version | [`Mind/VersionsBeliefErrorLine`](Trial/Mind/VersionsBeliefErrorLine.lean) | No constant times the distance bounds the error of a wrong belief (when a constant times the distance bounds that error, and when not) |
| version | [`Mind/VersionsCostTime`](Trial/Mind/VersionsCostTime.lean) | Costs that count by time (costs count by time with a factor for each unit; the bound on the predicted cost) |
| version | [`Mind/VersionsOthersSeen`](Trial/Mind/VersionsOthersSeen.lean) | What the agent perceives of the moves of others counts, too (what is perceived of the moves of others counts, too: the present cost in a merged model) |
| version | [`Mind/VersionsRiskStatesCost`](Trial/Mind/VersionsRiskStatesCost.lean) | The cost of an action if the agent has preferences about states (the cost of an action with preferences about states, with an example) |
| link | [`Mind/InferenceBayes`](Trial/Mind/InferenceBayes.lean) | A Bayesian player that reads its own action: recursive and linear value of a plan agree (shows that this player meets the hypotheses of InferenceFixed) |
| link | [`Mind/InferenceFixed`](Trial/Mind/InferenceFixed.lean) | When the recursive (sophisticated) value of a fixed plan is its linear value (a general form and three sets of hypotheses side by side) |
| link | [`Mind/InferenceRule`](Trial/Mind/InferenceRule.lean) | The value that a decision rule reads is the linear value of its own play (for a rule that reads its values, where InferenceFixed treats a fixed plan) |
| link | [`Mind/InferenceSelf`](Trial/Mind/InferenceSelf.lean) | A Bayesian player with a model of its own behaviour: recursive and linear value agree (beside InferenceBayes; also: it fails if the self-model excludes the action played) |
| link | [`Mind/VersionsRiskStates`](Trial/Mind/VersionsRiskStates.lean) | Active inference with preferences about states in the place of perceptions (risk on states against risk on perceptions) |
| verdicts | [`Mind/InferenceExactDraws`](Trial/Mind/InferenceExactDraws.lean) | Exact beliefs at own draws are conditional laws (exact beliefs at own draws are labelled-fibre posteriors; indexed normalised beliefs are exact, with an unindexed counterexample) |
| needed | [`Mind/InferenceCounter`](Trial/Mind/InferenceCounter.lean) | A fixed procedure whose sophisticated value is not its linear value (the claims that hold are in InferenceFixed) |
| example | [`Mind/SatisficeEx`](Trial/Mind/SatisficeEx.lean) | Active inference that stops at enough: a level that only randomised behaviour meets |
| example | [`Mind/VersionsCostTimeEx`](Trial/Mind/VersionsCostTimeEx.lean) | The two counts can order two policies differently (for VersionsCostTime: the two counts order two policies differently) |
| tools | [`Mind/InferenceFuel`](Trial/Mind/InferenceFuel.lean) | A horizon beyond the longest play does not change the recursive value (for InferenceFixed) |
| tools | [`Mind/InferenceTower`](Trial/Mind/InferenceTower.lean) | The tower law for posteriors, and small facts on the form with a mind |
| tools | [`Mind/SatisficeLength`](Trial/Mind/SatisficeLength.lean) | Active inference that stops at enough: episodes with a fixed number of moves (for Satisfice) |
| tools | [`Mind/VersionsBeliefErrorLaw`](Trial/Mind/VersionsBeliefErrorLaw.lean) | How much an entropy changes when a law changes a little (for VersionsBeliefError) |
| tools | [`Mind/VersionsCostTimeLaw`](Trial/Mind/VersionsCostTimeLaw.lean) | The predicted cost of some own moves is at most the mean cost at the beliefs (for VersionsCostTime) |

## Hierarchies of models

### Two-level models and options

When is a coarse model exact for policies over options of the fine one?

* **Main theorem** [`BldgExample.mixed_exact`](SafeAgents/Levels/HierarchyOptionsEx.lean#L160): the exactness theorem on the example: with the inputs computed from the fine form, the coarse value of the reward minus the effort under `mixed` at two rounds left in room 0 is the value of the induced behaviour, from both positions.
* **Main theorem** [`linValueRepl_macro_mean`](SafeAgents/Levels/HierarchyOptionsMean.lean#L115): the macro model is exact on average for policies over its options (plan task 6.2, the form under unresolvability): when the options keep the cell weights, the coarse value with the inputs `macroInputs` under the policy over options `σc` is, at every coarse state `xc`, the mean over its cell weight ….
* [`optionsValue_le_leaveEarly`](Trial/Levels/VersionsLeaveEarly.lean#L266): No state loses value under a policy over options: where the policy over options chooses, the value is at most the mean, over the option that it draws, of the value with changes to better options on the way.
* [`RecordModel.coarseValue_eq_mean`](Trial/Levels/VersionsRecord.lean#L288): With weights that remember the coarse value is the mean of the fine ones, for every rule that chooses options by the record, for every number of options and at every record.
* [`OpenOthers.leastValue_isLeast`](Trial/Levels/VersionsLeast.lean#L168): The least value of the whole play is the one taken step by step, if the others may choose anew in each step.
* [`StopRule.coarseValue_eq`](Trial/Levels/VersionsStopping.lean#L119): The coarse value is the value of the behaviour that draws options which end by themselves.
* **Read first**: `Hierarchy`, `HierarchyOptions`, `HierarchyOptionsMean`. `VersionsRecord`, `VersionsLeast`, `VersionsStopping`: coarse states with a record, the least value for all that others do, options with a stopping rule.
* Notes: [`two-level-models`](notes/two-level-models.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (42) | [`Levels/Hierarchy`](SafeAgents/Levels/Hierarchy.lean) | Two-level models, the hierarchy |
| R (6) | [`Levels/HierarchyOptions`](SafeAgents/Levels/HierarchyOptions.lean) | Policies over options and the behaviour that they induce |
| R (3) | [`Levels/HierarchyOptionsEx`](SafeAgents/Levels/HierarchyOptionsEx.lean) | A policy over options on the building example |
| R (1) | [`Levels/HierarchyOptionsMean`](SafeAgents/Levels/HierarchyOptionsMean.lean) | The macro model is exact on average for policies over its options |
| P | [`Levels/HierarchyOptionsCells`](SafeAgents/Levels/HierarchyOptionsCells.lean) | When the inputs of a macro model are the fine data |
| P | [`Levels/HierarchyOptionsExact`](SafeAgents/Levels/HierarchyOptionsExact.lean) | The macro model is exact for policies over its options |
| P | [`Levels/HierarchyOptionsValue`](SafeAgents/Levels/HierarchyOptionsValue.lean) | The value of a policy over options |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Levels/HierarchyOptionsMem`](Trial/Levels/HierarchyOptionsMem.lean) | The running option as a memory of the fine form (another reading of the behaviour that a policy over options induces, without an added move) |
| version | [`Levels/VersionsLeast`](Trial/Levels/VersionsLeast.lean) | Least values taken step by step (the least value for all behaviours of others: step by step, or for the whole play) |
| version | [`Levels/VersionsLeaveEarly`](Trial/Levels/VersionsLeaveEarly.lean) | Options that may be broken off early (options that may be broken off) |
| version | [`Levels/VersionsRecord`](Trial/Levels/VersionsRecord.lean) | Weights that remember how a coarse state was entered (a coarse state that records options and coarse states: exact on average without an assumption) |
| version | [`Levels/VersionsStopping`](Trial/Levels/VersionsStopping.lean) | Options that end by themselves (options that end by a rule of their own) |
| verdicts | [`Levels/HierarchyOptionsWF`](Trial/Levels/HierarchyOptionsWF.lean) | The fine form with options is an admissible model (checks of the definitions in HierarchyOptions; no file uses it) |
| verdicts | [`Levels/HierarchyWF`](Trial/Levels/HierarchyWF.lean) | A coarse model that is built from a fine one meets the laws of a model (check of the definition in Hierarchy; no file uses it) |
| example | [`Levels/HierarchyOptionsExMean`](Trial/Levels/HierarchyOptionsExMean.lean) | Exact on average, not at each state: the discounted building example |
| example | [`Levels/VersionsLeaveEarlyEx`](Trial/Levels/VersionsLeaveEarlyEx.lean) | Two doors, seen on the way (the model that VersionsLeaveEarlyGain uses) |
| example | [`Levels/VersionsLeaveEarlyGain`](Trial/Levels/VersionsLeaveEarlyGain.lean) | An example where it pays to break an option off (breaking off an option is worth more than any policy over options) |
| tools | [`Levels/HierarchyWeight`](Trial/Levels/HierarchyWeight.lean) | The discounted steps of a coarse model are mixtures of those of the fine one |
| tools | [`Levels/VersionsStoppingForm`](Trial/Levels/VersionsStoppingForm.lean) | Options that end by themselves: the model with a mark (for VersionsStopping) |
| tools | [`Levels/VersionsStoppingLaws`](Trial/Levels/VersionsStoppingLaws.lean) | Options that end by themselves: the present hypotheses hold for the model with a mark (for VersionsStopping) |

### Bounds on coarse models, and updates

Which bounds does a coarse model give, and what happens to them if a part is refined?

* **Main theorem** [`isLeast_coarseGamma`](SafeAgents/Levels/BracketLike.lean#L94): `γ` is the least likelihood over the policies of the open movers, where every draw is made from one state.
* **Read first**: `BracketRead`, `BracketLike`; `UpdateStep`, `UpdateAccum`.
* Notes: [`error-bounds`](notes/error-bounds.md), [`model-revision`](notes/model-revision.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`Levels/BracketLike`](SafeAgents/Levels/BracketLike.lean) | Brackets for the guaranteed and the minimax likelihood of an outcome set |
| R (6) | [`Levels/BracketRead`](SafeAgents/Levels/BracketRead.lean) | A coarse model whose steps are read by functions, with state-wise optima |
| R (2) | [`Levels/Revision`](SafeAgents/Levels/Revision.lean) | Model revision at one blind spot |
| P | [`Levels/BracketSaddle`](SafeAgents/Levels/BracketSaddle.lean) | The state-wise optimum as the value of a game of state policies |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Levels/UpdateAccum`](Trial/Levels/UpdateAccum.lean) | Replacing and accumulating the inputs of refined steps (to keep the old bound beside the new one always narrows; to replace it need not (UpdateDrop)) |
| version | [`Levels/UpdateStep`](Trial/Levels/UpdateStep.lean) | One refinement inside a whole coarse model (one refined step; UpdateAccum treats several) |
| verdicts | [`Levels/BracketInfo`](Trial/Levels/BracketInfo.lean) | Likelihood optima on information states (likelihood optima on information states: one-sided gamma and mu bounds, agreement under InfoSeparates, and a finite strict-gap example) |
| verdicts | [`Levels/BracketInfoBeyond`](Trial/Levels/BracketInfoBeyond.lean) | Information policies beyond state separation (information-policy optima beyond separation: attainment iff for gamma and ReadsInfo/AllReadInfo sufficient conditions for gamma and mu caps) |
| verdicts | [`Levels/BracketInfoGaps`](Trial/Levels/BracketInfoGaps.lean) | Exact information-policy values in the hidden-state example (exact information-policy gamma and mu values in the hidden five-state example: non-separating information gives no universal both-info order) |
| verdicts | [`Levels/BracketPath`](Trial/Levels/BracketPath.lean) | Fixed-policy bracket values are core linear values (fixed information-policy bracket values are core linear values and terminal path-law probabilities) |
| verdicts | [`Levels/BracketTreeRoot`](Trial/Levels/BracketTreeRoot.lean) | Root tree-view identities and a guaranteed-likelihood bound (root tree-view identity and lower bound for guaranteed likelihood, with tree-shaped representative and root gamma bound) |
| needed | [`Levels/UpdateDrop`](Trial/Levels/UpdateDrop.lean) | A replaced input can lower the computed lower bound |

### Discretised time

How far is a model with time steps from one with waits of any law?

* **Main theorem** [`Discretise.waitValue_roundUp_mem`](SafeAgents/Levels/DiscreteModel.lean#L183): A whole model in discretised time, for every law of the waits: every wait is rounded up to the grid with the step `δ`.
* [`Discretise.waitValue_roundNear_mem`](Trial/Levels/VersionsRounding.lean#L240): A whole model with each wait rounded to the nearest multiple of the step, for every law of the waits: the value changes at most by the factor `e^(n ω δ/2)` up or down.
* **Read first**: `DiscreteWait`, `DiscreteModel`; `DiscreteClocks` for several clocks.
* Notes: [`error-bounds`](notes/error-bounds.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`Levels/DiscreteModel`](SafeAgents/Levels/DiscreteModel.lean) | A whole acyclic model in discretised time |
| R (1) | [`Levels/DiscreteWait`](SafeAgents/Levels/DiscreteWait.lean) | A wait in discretised time |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Levels/VersionsRounding`](Trial/Levels/VersionsRounding.lean) | Waits rounded to the nearest multiple of the step (waits rounded to the nearest multiple) |
| link | [`Levels/DiscreteClocks`](Trial/Levels/DiscreteClocks.lean) | Several clocks, and events that coincide in one step (error bounds between moves one at a time and moves in one step) |
| needed | [`Levels/DiscreteCount`](Trial/Levels/DiscreteCount.lean) | If time is cut into steps, the empty steps change the power count (refutes that the error of the count goes to 0 with the length of the steps) |
| example | [`Levels/DiscreteClocksEx`](Trial/Levels/DiscreteClocksEx.lean) | Examples for several clocks (the bound of DiscreteClocks has the right order; also refutes a claim on its constant) |
| example | [`Levels/VersionsRoundingEx`](Trial/Levels/VersionsRoundingEx.lean) | Rounding to the nearest multiple: both factors are right (neither of the two factors can be improved) |
| tools | [`Levels/DiscreteTV`](Trial/Levels/DiscreteTV.lean) | Two Markov models with finitely many states, compared step by step |

### Families of models of partial scope

What do models that each cover a part of the world say together?

* [`countFamily_wellPosed_iff`](Trial/Levels/FamilyCountValue.lean#L206): When the count in a finite family is well posed, where in every model the terms of the waypoints of a state add up to at most 1: exactly if from every place play can reach an exit at which no link is used, or a state at which they add up to less than 1.
* **Read first**: `Family`, `FamilyConsistent`, `FamilyContained`; `FamilyCompound` reads a hierarchy of refinements as a family.
* Notes: [`model-families`](notes/model-families.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Levels/FamilyConsistent`](Trial/Levels/FamilyConsistent.lean) | A consistent family of models: its values are those of reality (every real state is described rightly; FamilyMean asks this only in the mean) |
| version | [`Levels/FamilyContained`](Trial/Levels/FamilyContained.lean) | A family of models that only contains reality: what it gives are bounds (bounds with finite play; for counts whose links lead back see FamilyCountBounds) |
| version | [`Levels/FamilyCountBounds`](Trial/Levels/FamilyCountBounds.lean) | Bounds of the count of a family (no finite play is asked for, so links may lead back) |
| version | [`Levels/FamilyCountSum`](Trial/Levels/FamilyCountSum.lean) | When the count of a family is a sum over sequences |
| version | [`Levels/FamilyDataRows`](Trial/Levels/FamilyDataRows.lean) | A coarse model is consistent with reality, one datum at a time (also: landing and waiting time apart are not enough) |
| version | [`Levels/FamilyMean`](Trial/Levels/FamilyMean.lean) | A family that is consistent in the mean (also: right landing laws alone are not enough) |
| version | [`Levels/FamilyPosed`](Trial/Levels/FamilyPosed.lean) | When the joined system of a family is well posed (exact conditions for exactly one value; used by most files of the topic) |
| version | [`Levels/FamilySide`](Trial/Levels/FamilySide.lean) | Two models side by side: when the part that both describe has one value |
| link | [`Levels/FamilyCompound`](Trial/Levels/FamilyCompound.lean) | A hierarchy of refinements as a family of models |
| link | [`Levels/FamilyCompoundCount`](Trial/Levels/FamilyCompoundCount.lean) | The metric on a hierarchy of refinements as values of families (the metric of Power/CompoundMetric) |
| link | [`Levels/FamilyCount`](Trial/Levels/FamilyCount.lean) | Two ways to count at the passage from one model to another (they agree for all rows exactly if the entry state is certain) |
| link | [`Levels/FamilyCountGoals`](Trial/Levels/FamilyCountGoals.lean) | Which goals the two ways of counting at a hand-over count |
| link | [`Levels/FamilyCountRead`](Trial/Levels/FamilyCountRead.lean) | What the human knows in the two ways of counting at a hand-over (also refutes a reading of the first way of counting) |
| link | [`Levels/FamilyCountValue`](Trial/Levels/FamilyCountValue.lean) | The count of trajectory goals as a value of a family |
| link | [`Levels/FamilyStep`](Trial/Levels/FamilyStep.lean) | How a game form gives a model of a family, and hand-overs at single steps (how a game form gives a model of a family; hand-overs at a step instead of a state) |
| verdicts | [`Levels/FamilyCountAggregation`](Trial/Levels/FamilyCountAggregation.lean) | Finite-play aggregation for macro counts (macro-count aggregation over finite joined plays: boundedness iff well posed and nonnegative, value as supremum of finite cuts) |
| needed | [`Levels/FamilyCountLoops`](Trial/Levels/FamilyCountLoops.lean) | A well posed family whose value is no count |
| example | [`Levels/FamilyCycle`](Trial/Levels/FamilyCycle.lean) | Families of models whose links lead back: examples |
| example | [`Levels/FamilyExamples`](Trial/Levels/FamilyExamples.lean) | A fine short-term model inside one coarse state |
| example | [`Levels/FamilyExamplesStep`](Trial/Levels/FamilyExamplesStep.lean) | A fine model beneath one coarse step (also general: replacing the step and handing over give the same value) |
| tools | [`Levels/Family`](Trial/Levels/Family.lean) | Families of models of partial scope: the definitions (all files of the topic use it; also: two ways to join the models give one value) |
| tools | [`Levels/FamilyData`](Trial/Levels/FamilyData.lean) | The data of a coarse model and of reality, one by one (for FamilyDataRows) |

### Players that stand for several humans

What is lost if one player stands for many humans or for a group?

* [`Entity.note_standsFor_iff`](Trial/Levels/EntityValue.lean#L299): The metric of the published note.
* **Read first**: `EntityValue` (many humans), `EntityTeam` (a group that acts as one), `EntityRelay` and `EntityResp` (degrees of responsibility), `EntityBirths`.
* Notes: [`entities`](notes/entities.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Levels/EntityBirths`](Trial/Levels/EntityBirths.lean) | One player for a group whose members are born and die (EntityValue treats one moment, this file lives over time) |
| version | [`Levels/EntityStream`](Trial/Levels/EntityStream.lean) | A player that stands for many humans: when one stream of values suffices (for the two orders that begin with the time of each life; other orders in EntityValue) |
| version | [`Levels/EntityValue`](Trial/Levels/EntityValue.lean) | A player that stands for many humans: which one value of power it gets |
| link | [`Levels/Entity`](Trial/Levels/Entity.lean) | Two-level models, an entity as a player (definitions of what it means that an entity acts for its members, and brackets) |
| link | [`Levels/EntityBounds`](Trial/Levels/EntityBounds.lean) | A player that stands for many humans: the mean power in place of the right value |
| link | [`Levels/EntityCount`](Trial/Levels/EntityCount.lean) | A player that acts for a group as one: the count of goals and realisability |
| link | [`Levels/EntityLeast`](Trial/Levels/EntityLeast.lean) | A player that stands for many humans: the smallest power, and errors over whole lives |
| link | [`Levels/EntityRelayOne`](Trial/Levels/EntityRelayOne.lean) | When members cover the plans of their player; one move in place of two |
| link | [`Levels/EntityRelayRaise`](Trial/Levels/EntityRelayRaise.lean) | A player for a group: responsibility measured by the raise of the guaranteed likelihood (the variant 1 of the responsibility library) |
| link | [`Levels/EntityRelayRisk`](Trial/Levels/EntityRelayRisk.lean) | A player that acts for a group as one: the risk taken (the variant 3 of the responsibility library) |
| link | [`Levels/EntityRelaySure`](Trial/Levels/EntityRelaySure.lean) | A player for a group: responsibility by strict causation is that of its members (whatever the members know; the variant 0 of the responsibility library) |
| link | [`Levels/EntityResp`](Trial/Levels/EntityResp.lean) | A player that acts for a group as one: degrees of responsibility (one move in place of two; EntityRelay treats any number of moves) |
| link | [`Levels/EntityRoundsUse`](Trial/Levels/EntityRoundsUse.lean) | An entity and its members in a two-level model with rounds: their degrees |
| link | [`Levels/EntityTeam`](Trial/Levels/EntityTeam.lean) | A player that acts for a group as one: the group's power against the right value |
| needed | [`Levels/EntityTeamEx`](Trial/Levels/EntityTeamEx.lean) | A player that acts for a group as one: how far its power can be from the right value (no bound on the difference in EntityTeam) |
| example | [`Levels/EntityRelayEx`](Trial/Levels/EntityRelayEx.lean) | Two examples on players and members that know different things (shows that the inequality of EntityRelayRisk can be strict) |
| tools | [`Levels/EntityRelay`](Trial/Levels/EntityRelay.lean) | A player that acts for a group as one: its tree and the tree of its members (any number of moves of members in place of one move of the player) |
| tools | [`Levels/EntityRisk`](Trial/Levels/EntityRisk.lean) | A degree of responsibility as the sum of the risks that the group's acts take (the variant 3 of the responsibility library; for EntityRelayRisk) |
| tools | [`Levels/EntityRounds`](Trial/Levels/EntityRounds.lean) | From two-level models to the library's trees: rounds with finitely many options (the conclusions are in EntityRoundsUse) |
| tools | [`Levels/EntityRoundsTree`](Trial/Levels/EntityRoundsTree.lean) | The two trees of a two-level model with rounds (the conclusions are in EntityRoundsUse) |

## Other layers

### Continuous states and times

Do the finite definitions agree with those by measures, and how far is a model that is cut?

* **Main theorem** [`agreement`](SafeAgents/Measurable/Agree.lean#L349): The theorem of agreement (plan task 7.2): a well-formed finite form over ℝ on countably many states agrees with its image `G.toKernelForm`, for every specification of the power quantities.
* **Main theorem** [`agreement_laws`](SafeAgents/Measurable/Agree.lean#L404): The theorem of agreement for the core's laws of waits: a well-formed finite form over ℝ whose waits are laws of the finite family, discounted by their standard weights at the rates `ωH` (the capabilities) and `ωR` (long-term power), agrees with the measurable form in which every wait is a ….
* **Main theorem** [`Truncate.cut_error_horizon`](SafeAgents/Measurable/TruncateHorizon.lean#L275): The error of a cut under a time horizon.
* [`Truncate.cut_error_mean`](Trial/Measurable/VersionsCut.lean#L130): The error of a cut at the `n`-th event, with at most `m` events in the mean, is at most `R m/n`.
* [`CompactMenu.exists_best`](Trial/Measurable/VersionsCompact.lean#L135): A best behaviour exists: it draws no lots and reads only the state and the number of moves left.
* [`CompactMenu.tendsto_bestOn`](Trial/Measurable/VersionsCompact.lean#L165): Finer and finer finite menus have best values that tend to the best value.
* **Read first**: `Form`, `Embed`, `Agree`; `Truncate…` for errors; `FlowModel` and `Walk…` are an example. `VersionsCompact`: actions from a compact space.
* Notes: [`measurable-layer`](notes/measurable-layer.md), [`error-bounds`](notes/error-bounds.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (14) | [`Measurable/Agree`](SafeAgents/Measurable/Agree.lean) | Agreement of the finite and the measurable layer for the power quantities |
| R (1) | [`Measurable/Clock`](SafeAgents/Measurable/Clock.lean) | The exponential clock on the measurable layer |
| R (2) | [`Measurable/Embed`](SafeAgents/Measurable/Embed.lean) | The finite layer embeds in the measurable layer |
| R (23) | [`Measurable/Form`](SafeAgents/Measurable/Form.lean) | The measurable layer: the event game form with Mathlib's kernels |
| R (3) | [`Measurable/Stated`](SafeAgents/Measurable/Stated.lean) | The finite family as measures |
| R (1) | [`Measurable/TruncateCut`](SafeAgents/Measurable/TruncateCut.lean) | A model cut after `n` events, and waits at a bounded rate |
| R (1) | [`Measurable/TruncateHorizon`](SafeAgents/Measurable/TruncateHorizon.lean) | A model cut after `n` events, with a time horizon |
| R (1) | [`Measurable/TruncatePoisson`](SafeAgents/Measurable/TruncatePoisson.lean) | The tail of the Poisson law |
| P | [`Measurable/ProofsClock`](SafeAgents/Measurable/ProofsClock.lean) | The race of the measurable layer: memorylessness and the race of the rests |
| P | [`Measurable/ProofsCons`](SafeAgents/Measurable/ProofsCons.lean) | Histories of the measurable layer: adding a move is measurable |
| P | [`Measurable/ProofsFamily`](SafeAgents/Measurable/ProofsFamily.lean) | The finite family as measures: a well-formed law is a probability |
| P | [`Measurable/ProofsLaplace`](SafeAgents/Measurable/ProofsLaplace.lean) | The finite family as measures: the Laplace weight is the standard weight |
| P | [`Measurable/ProofsPath`](SafeAgents/Measurable/ProofsPath.lean) | E6: the path law of the embedded form |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Measurable/TruncateHazard`](Trial/Measurable/TruncateHazard.lean) | A model cut after `n` events, if the world ends at a random time (TruncateHorizon has a fixed time horizon instead) |
| version | [`Measurable/VersionsCompact`](Trial/Measurable/VersionsCompact.lean) | Actions that form a continuum, such as the angle of a steering wheel (actions from a compact space: a best behaviour exists; limits of finite menus) |
| version | [`Measurable/VersionsCut`](Trial/Measurable/VersionsCut.lean) | Cutting off a play, with a bound on the mean number of events (a cut, if only the mean number of events is bounded) |
| link | [`Measurable/LongTerm`](Trial/Measurable/LongTerm.lean) | Long-term power over real time, for `ρ = 1` (the integral over time equals the discounted sum over the stays between events) |
| verdicts | [`Measurable/FlowModel`](Trial/Measurable/FlowModel.lean) | Motion along a flow with random events at a bounded rate has all four named properties (the four properties are defined in Occupation; no file uses it) |
| verdicts | [`Measurable/ProofsLaws`](Trial/Measurable/ProofsLaws.lean) | In a continuous model the laws of one move and of whole paths are probabilities (proofs of three statements of Stated; no file uses it) |
| needed | [`Measurable/OccupationNot`](Trial/Measurable/OccupationNot.lean) | Two motions that lack a named property (the properties are defined in Occupation) |
| example | [`Measurable/VersionsCutEx`](Trial/Measurable/VersionsCutEx.lean) | The bound on a cut with a mean number of events is reached (the bound is reached for each n) |
| example | [`Measurable/WalkForm`](Trial/Measurable/WalkForm.lean) | A continuous example: a person rides on a line; the model |
| example | [`Measurable/WalkPower`](Trial/Measurable/WalkPower.lean) | A continuous example: a person rides on a line; power in closed form |
| tools | [`Measurable/Occupation`](Trial/Measurable/Occupation.lean) | The two kernels of a model of motion and their four named properties (also: a bounded rate of events excludes infinitely many events in finite time) |
| tools | [`Measurable/ProofsValue`](Trial/Measurable/ProofsValue.lean) | In a continuous model a linear metric is a measurable function of the state (for the example in WalkForm) |
| tools | [`Measurable/VersionsCompactAhead`](Trial/Measurable/VersionsCompactAhead.lean) | Actions that form a continuum: the model, and one move ahead (for VersionsCompact) |

### The model in the robot's head against reality

How wrong are the values if the robot's model is wrong?

* **Main theorem** [`InterpMap.CommutesOpen.filter_exact`](SafeAgents/Analyst/BeliefImage.lean#L234): Bayes' rule in a coarser model gives exact beliefs in reality: if the map commutes, the sensor reads the image only and the AI player's filter is Bayes' rule in its model, the belief at every memory state is the exact posterior, in reality, of the state of the model that is the case.
* **Main theorem** [`InterpMap.Comparable.gac_error_le`](SafeAgents/Analyst/Misspec.lean#L451): a misspecification bound for a capability: with a tolerance `ε` per event and weights of at most `q`, the capability of a goal in the model differs from the capability in reality, for the goal and boundary values pulled back along the map, by at most `errBound q ε n = q ε ∑_{i<n} (q (1 - ε))^i`, ….
* **Main theorem** [`InterpMap.ComparableOn.gac_error_le`](SafeAgents/Analyst/Partial.lean#L314): the bound for a capability whose model fits on a part of the states.
* **Main theorem** [`MisspecExample.chain_error`](SafeAgents/Analyst/MisspecEx.lean#L273): the bound is attained: the model's capability exceeds the one of reality by exactly `errBound q ε n`, for every discount factor, every misspecification `ε` per move and every number of events.
* [`InterpMap.Comparable.gac_error_le_met_sum`](Trial/Analyst/VersionsErrorGac.lean#L138): The error of a capability is at most the mean sum of the numbers met on the real play.
* **Read first**: `Interp`, `Misspec`, `Partial`, `Several`.
* Notes: [`analyst`](notes/analyst.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`Analyst/BeliefImage`](SafeAgents/Analyst/BeliefImage.lean) | Exact beliefs along an interpretation map |
| R (3) | [`Analyst/Interp`](SafeAgents/Analyst/Interp.lean) | Interpretation maps and exactness |
| R (1) | [`Analyst/Misspec`](SafeAgents/Analyst/Misspec.lean) | A bound for misspecified models |
| R (7) | [`Analyst/MisspecEx`](SafeAgents/Analyst/MisspecEx.lean) | The misspecification bounds are attained |
| R (2) | [`Analyst/MisspecLaws`](SafeAgents/Analyst/MisspecLaws.lean) | The distance of two finite laws, and one step of an error bound |
| R (2) | [`Analyst/Partial`](SafeAgents/Analyst/Partial.lean) | Interpretation maps that fit on a part of the states |
| version | [`Analyst/MisspecCount`](SafeAgents/Analyst/MisspecCount.lean) | The misspecification bound with a horizon, with discounting, and for the power count (other forms of the bound in Misspec; natural exponents) |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| version | [`Analyst/Compose`](Trial/Analyst/Compose.lean) | Interpretation maps compose, and their errors add (the bound of Misspec for a model reached through a level in between) |
| version | [`Analyst/RealExp`](Trial/Analyst/RealExp.lean) | The misspecification bound for the power count with real exponents (MisspecCount has natural exponents) |
| version | [`Analyst/Several`](Trial/Analyst/Several.lean) | Several AI players inside one reality (for a family of AI players what Mind.withMind is for one) |
| version | [`Analyst/VersionsError`](Trial/Analyst/VersionsError.lean) | How far off a model is, with a number for each state (how far off a model is, with a number for each state) |
| version | [`Analyst/VersionsErrorGac`](Trial/Analyst/VersionsErrorGac.lean) | How far off a capability is, with a number for each state (the same for capabilities) |
| version | [`Analyst/VersionsErrorModel`](Trial/Analyst/VersionsErrorModel.lean) | How far off a capability is, with the mean over the plays of the model (the same with the plays of the model) |
| version | [`Analyst/VersionsLawReading`](Trial/Analyst/VersionsLawReading.lean) | Reality read in a model where each real state stands for a law on model states (a law on model states in the place of one model state) |
| version | [`Analyst/VersionsWeightError`](Trial/Analyst/VersionsWeightError.lean) | Waiting weights that differ along an interpretation map (P13, first half) (waiting weights that differ along an interpretation map: WeightGapAt and a linear-metric error bound by the mean met sum, with mean move-law identity and nonnegativity) |
| version | [`Analyst/VersionsWeightGac`](Trial/Analyst/VersionsWeightGac.lean) | Capabilities and power counts when only the waiting weights differ (P13) (capabilities and power counts with unequal waiting weights: mean met-sum and rank-gap error bounds) |
| version | [`Analyst/VersionsWeightSharpness`](Trial/Analyst/VersionsWeightSharpness.lean) | Sharpness of the unequal-weight error bounds (sharpness witnesses for unequal-weight linear, capability and count bounds on a one-move form) |
| example | [`Analyst/SeveralEx`](Trial/Analyst/SeveralEx.lean) | Two AI players in one reality, with different models and memories |
| example | [`Analyst/TwoAI`](Trial/Analyst/TwoAI.lean) | Two embedded AI players with different models and principals (one message changes what one of the two does) |
| example | [`Analyst/VersionsErrorEx`](Trial/Analyst/VersionsErrorEx.lean) | The bounds with a number for each state: reached, and compared (the bounds reached and compared) |
| example | [`Analyst/VersionsErrorWay`](Trial/Analyst/VersionsErrorWay.lean) | A family of ways home, for the bounds with a number for each state (the model that VersionsErrorEx uses) |
| example | [`Analyst/VersionsLawReadingEx`](Trial/Analyst/VersionsLawReadingEx.lean) | A coin that the model tosses before reality does (no map fits, and the best bets differ) |

### Worked examples with exact numbers

Do the definitions compute what was worked out by hand?

* **Read first**: `Grid`, `Design`; `Power…` are the numbers of the EMPO metrics.
* Notes: [`design-examples`](notes/design-examples.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
|  | [`Examples/Lumping`](SafeAgents/Examples/Lumping.lean) | Aggregation can overstate a count: an acyclic example |
|  | [`Examples/Toy`](SafeAgents/Examples/Toy.lean) | A toy model over `ℚ` |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| needed | [`Examples/Design`](Trial/Examples/Design.lean) | Counterexamples behind the design: what a power count depends on, with exact numbers (e.g. the options of a model do not determine its count; also a rule that is not optimal) |
| example | [`Examples/EvalRemedy`](Trial/Examples/EvalRemedy.lean) | Test: Lean computes the reachable states and a capability on a grid with 2,440 states (the evaluators are in the core now; only their checks on the grid are left here) |
| example | [`Examples/Grid`](Trial/Examples/Grid.lean) | A generated grid model for the table evaluator |
| example | [`Examples/PowerPolicy`](Trial/Examples/PowerPolicy.lean) | A worked example in which the robot follows the paper's power-law policy (exponent 2, and the robot's action matters, unlike in PowerRound) |
| example | [`Examples/PowerPolicyModel`](Trial/Examples/PowerPolicyModel.lean) | A worked example in which the robot follows the power-law policy: the model (for PowerPolicy) |
| example | [`Examples/PowerRound`](Trial/Examples/PowerRound.lean) | A worked example in rounds: two humans, one robot, all levels of power as fractions |
| example | [`Examples/PowerRoundPaper`](Trial/Examples/PowerRoundPaper.lean) | The worked example in rounds, read in the quantities of the paper, without logarithms (exponent 1, the paper asks for more than 1; its definitions serve PowerPolicy) |
| example | [`Examples/PowerRoundWF`](Trial/Examples/PowerRoundWF.lean) | The worked example in rounds meets the laws of a model (for PowerRound) |
| tools | [`Examples/PowerCount`](Trial/Examples/PowerCount.lean) | Power and long-term power without logarithms, for models in rounds (countPower is powerCount of IPPointwise with the capability as an input; the rest only here) |

## Foundations

### The core

What is a model of a world with several players, chance and moves that take time?

* **Read first**: `Core/Dist/FinDist` (finite laws of chance), `Core/Wait` (how long a move takes), `Core/Linear` (values computed backwards from the end), `Core/Fin` (the event game form, policies, the law of a play), `Core/Eval` (exact numbers by the kernel).
* Notes: [`model-design`](notes/model-design.md), [`what-belongs-where`](notes/what-belongs-where.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (20) | [`Core/Dist/FinDist`](SafeAgents/Core/Dist/FinDist.lean) | Weighted lists: the data and computing form of finite measures (choice L1) |
| R (11) | [`Core/Dist/Meas`](SafeAgents/Core/Dist/Meas.lean) | Finite measures: the reference layer (choice L1) |
| R (2) | [`Core/Eval`](SafeAgents/Core/Eval.lean) | Evaluation: the table evaluator and its agreement lemma |
| R (55) | [`Core/Fin`](SafeAgents/Core/Fin.lean) | The finite event game form (choices L2, L3, L4, L7) |
| R (10) | [`Core/Linear`](SafeAgents/Core/Linear.lean) | The recursion on the rank and the linear solution operator: reference layer (choice L5) |
| R (15) | [`Core/Wait`](SafeAgents/Core/Wait.lean) | Laws of waiting times |
|  | [`Core/Dist`](SafeAgents/Core/Dist.lean) |  |

### Types of models, goals and people

Which special models do the axioms speak of, and what is recorded of people's goals?

* **Read first**: `Models/World` and `Models/Humans` (what is recorded of the world and of people), `Models/GoalSets` and `Models/GoalTypes` (goals), then `Models/Round` and the files in `Models/Domains/` (rounds of equal length, moves that take time, two plays side by side).
* Notes: [`model-design`](notes/model-design.md), [`goals`](notes/goals.md), [`semi-markov-domain`](notes/semi-markov-domain.md), [`tick-domain`](notes/tick-domain.md).

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (1) | [`Models/Basics`](SafeAgents/Models/Basics.lean) | Definitions that several topics share |
| R (1) | [`Models/Discount`](SafeAgents/Models/Discount.lean) | The metric's weights: laws of waiting times and their discount |
| R (3) | [`Models/Domains/Basic`](SafeAgents/Models/Domains/Basic.lean) | Domains as classes of models |
| R (3) | [`Models/Domains/Operations`](SafeAgents/Models/Domains/Operations.lean) | The operations on models that the axioms speak about |
| R (24) | [`Models/Domains/Parallel/Product`](SafeAgents/Models/Domains/Parallel/Product.lean) | The independent parallel evolution: the race product |
| R (5) | [`Models/Domains/Parallel/TickProduct`](SafeAgents/Models/Domains/Parallel/TickProduct.lean) | The parallel products on the Tick domain |
| R (2) | [`Models/Domains/SemiMarkov`](SafeAgents/Models/Domains/SemiMarkov.lean) | The SemiMarkov domain as a predicate |
| R (6) | [`Models/Domains/SemiMarkovModel`](SafeAgents/Models/Domains/SemiMarkovModel.lean) | The SemiMarkov domain as a type, and the operations that change states |
| R (1) | [`Models/Domains/Tick`](SafeAgents/Models/Domains/Tick.lean) | The Tick domain as a predicate |
| R (5) | [`Models/GoalSets`](SafeAgents/Models/GoalSets.lean) | Goal families and goal sets with volume |
| R (1) | [`Models/Goals`](SafeAgents/Models/Goals.lean) | Goal labels, meaning maps and the humans' policy models |
| R (8) | [`Models/Humans`](SafeAgents/Models/Humans.lean) | The modeller's record of the other players |
| R (33) | [`Models/Round`](SafeAgents/Models/Round.lean) | The Round domain |
| R (1) | [`Models/World`](SafeAgents/Models/World.lean) | The world model |
| P | [`Models/Domains/Parallel/ProductProof`](SafeAgents/Models/Domains/Parallel/ProductProof.lean) | The laws of the race product: proofs |
| P | [`Models/Domains/SemiMarkovModelImage`](SafeAgents/Models/Domains/SemiMarkovModelImage.lean) | The image of a model of the SemiMarkov domain lies in the SemiMarkov domain, and is timed |
| P | [`Models/RoundImage`](SafeAgents/Models/RoundImage.lean) | The image of a model of the Round domain: its laws and its waypoint chain |
|  | [`Models/Domains/OperationsProd`](SafeAgents/Models/Domains/OperationsProd.lean) | Independence of the synchronous product at the level of the waypoint chain |
|  | [`Models/Domains/Parallel/Clocks`](SafeAgents/Models/Domains/Parallel/Clocks.lean) | The parallel product of forms whose waits are clocks or instants |
|  | [`Models/Domains/Parallel/ClocksProof`](SafeAgents/Models/Domains/Parallel/ClocksProof.lean) | The laws of the clock product: proofs |
|  | [`Models/Domains/Parallel/Relations`](SafeAgents/Models/Domains/Parallel/Relations.lean) | The parallel product: the Round domain and sampling |
|  | [`Models/Domains/Parallel/SemiMarkovProductProof`](SafeAgents/Models/Domains/Parallel/SemiMarkovProductProof.lean) | The parallel products on the SemiMarkov domain: proofs |
|  | [`Models/Domains/Parallel/SyncProductProof`](SafeAgents/Models/Domains/Parallel/SyncProductProof.lean) | The synchronous product on the SemiMarkov and Tick domains: proofs |
|  | [`Models/Domains/Parallel/TickProductProof`](SafeAgents/Models/Domains/Parallel/TickProductProof.lean) | The parallel products on the Tick domain: proofs |
|  | [`Models/Domains/RoundCopy`](SafeAgents/Models/Domains/RoundCopy.lean) | The copying by round count |
|  | [`Models/Domains/TickModel`](SafeAgents/Models/Domains/TickModel.lean) | The Tick domain as a type, and the operations that change states |
|  | [`Models/Domains/TickModelImage`](SafeAgents/Models/Domains/TickModelImage.lean) | The image of a model of the Tick domain lies in the Tick domain |
|  | [`Models/GoalTypes`](SafeAgents/Models/GoalTypes.lean) | Special goal types, and the landing bound |
|  | [`Models/Waypoints`](SafeAgents/Models/Waypoints.lean) | The kernel of the waypoint chain |

| | in the trial, `Trial/` | what it holds |
|---|---|---|
| example | [`Models/Discount`](Trial/Models/Discount.lean) | Examples for the weight that a metric gives to a waiting time (the definitions are in `SafeAgents/Models/Discount.lean`) |
| example | [`Models/GoalExamples`](Trial/Models/GoalExamples.lean) | A goal about goals, and the special goal types |

### Classical theorems and bridges to Mathlib

Which known theorems on functional equations do the proofs use, and how do our finite laws relate to Mathlib's?

* **Read first**: `Axiomatics/Classical` states the theorems with their sources; the files `Axiomatics/ClassicalProofs…` prove them.

| | in the library, `SafeAgents/` | what it holds |
|---|---|---|
| R (5) | [`Axiomatics/Classical`](SafeAgents/Axiomatics/Classical.lean) | Established theorems as named hypotheses |
| R (2) | [`Bridges/Mathlib`](SafeAgents/Bridges/Mathlib.lean) | Bridges to Mathlib's `StdSimplex` and `PMF` (C13), above the core |
| P | [`Axiomatics/ClassicalProofs`](SafeAgents/Axiomatics/ClassicalProofs.lean) | Proofs of named hypotheses: Q3 (`AdditiveOuter`) |
| P | [`Axiomatics/ClassicalProofsLottery`](SafeAgents/Axiomatics/ClassicalProofsLottery.lean) | Q1 for lotteries is a theorem (`quasiArithRepLottery_holds`) |
| P | [`Axiomatics/ClassicalProofsOuter`](SafeAgents/Axiomatics/ClassicalProofsOuter.lean) | The outer function of a representation (tools for the proofs of Q1) |
| P | [`Axiomatics/ClassicalProofsScale`](SafeAgents/Axiomatics/ClassicalProofsScale.lean) | The scaling form of Q2 on `(0, 1]` (`InvariantGeneratorScale`), with its proof |
| P | [`Axiomatics/ClassicalProofsSeq`](SafeAgents/Axiomatics/ClassicalProofsSeq.lean) | Q1 for sequences is a theorem (`quasiArithRepSeq_holds`) |
| P | [`Axiomatics/ClassicalProofsSeqCount`](SafeAgents/Axiomatics/ClassicalProofsSeqCount.lean) | Counting steps on a line (first tool of the proof of Q1 for sequences) |
| P | [`Axiomatics/ClassicalProofsSeqLimit`](SafeAgents/Axiomatics/ClassicalProofsSeqLimit.lean) | The measure of an interval in each coordinate (third tool of the proof of Q1 for sequences) |
| P | [`Axiomatics/ClassicalProofsSeqStep`](SafeAgents/Axiomatics/ClassicalProofsSeqStep.lean) | Steps in different coordinates (second tool of the proof of Q1 for sequences) |
| P | [`Axiomatics/ClassicalProofsShift`](SafeAgents/Axiomatics/ClassicalProofsShift.lean) | Proofs of named hypotheses: Q2 (`InvariantGeneratorShift`) |
| P | [`Axiomatics/Lotteries`](SafeAgents/Axiomatics/Lotteries.lean) | Lotteries: the extension over a gap (F5) and the replacement of a common part (F6) |
| P | [`Axiomatics/Steps`](SafeAgents/Axiomatics/Steps.lean) | Functional-equation steps on values: F1, F2, F3, F4, F7, U4, U5 and X1 |
| P | [`Axiomatics/Translation`](SafeAgents/Axiomatics/Translation.lean) | The translation step on a half-line: X2 |

## The metric of the published note

### Concrete numbers marked by hand in the paper

Do the rounded numbers and example values marked by hand in the paper agree with the theorems?

* **Read first**: `ByHandChecksAnalytic` (logarithm and exponential certificates), `ByHandChecksDiscrepancies` (the 0.76 round-off for X109 and the X121 number), `ByHandChecksNumeric` (root-mean-square and soft-rule numbers), `ByHandChecksVolume` (the door volume count, the exponential bound and a base-two logarithm bound).
* Notes: [`weighted-metric`](notes/weighted-metric.md).

| | in the trial, `Trial/` | what it holds |
|---|---|---|
|  | [`Power/ByHandChecksAnalytic`](Trial/Power/ByHandChecksAnalytic.lean) |  |
|  | [`Power/ByHandChecksAudit`](Trial/Power/ByHandChecksAudit.lean) | Definitional-fidelity checks for the remaining by-hand claims |
|  | [`Power/ByHandChecksBridges`](Trial/Power/ByHandChecksBridges.lean) |  |
|  | [`Power/ByHandChecksDiscrepancies`](Trial/Power/ByHandChecksDiscrepancies.lean) |  |
|  | [`Power/ByHandChecksDoors`](Trial/Power/ByHandChecksDoors.lean) |  |
|  | [`Power/ByHandChecksNumeric`](Trial/Power/ByHandChecksNumeric.lean) |  |
|  | [`Power/ByHandChecksStock`](Trial/Power/ByHandChecksStock.lean) | Continuous-stock closed forms in the paper's original rates |
|  | [`Power/ByHandChecksVolume`](Trial/Power/ByHandChecksVolume.lean) |  |

## Same definition, two names

245 groups of definitions have the same body, up to the names of variables. Where no reason is given they are to become one definition.

| definition | the same as | why there are two |
|---|---|---|
| `AllAtOnce.action` (`Trial/Rules/FleetWhole`) | `MadeUp.prices` (`Trial/Rules/FleetWorlds`) | the same words for different types |
| `AxiomL4S` (`SafeAgents/Power/Axioms/L`) | `AxiomP5S` (`SafeAgents/Power/Axioms/P`) | the same words for different types |
| `AxiomL4SC` (`SafeAgents/Power/Axioms/L`) | `AxiomP5SC` (`SafeAgents/Power/Axioms/P`) | the same words for different types |
| `AxiomL5S` (`SafeAgents/Power/Axioms/L`) | `AxiomP8S` (`SafeAgents/Power/Axioms/P`) | the same words for different types |
| `AxiomL5a` (`SafeAgents/Power/Axioms/L`) | `AxiomP8o` (`SafeAgents/Power/Axioms/P`) | the same words for different types |
| `AxiomM2Weak` (`Trial/Power/CertEquivLimits`) | `WholeLow.AxiomEndsNeverWorse` (`Trial/Power/VersionsWeakMono`) |  |
| `Births.canon` (`Trial/Power/BirthsMeansForm`) | `Lives.merged` (`Trial/Power/WeightedLives`) | the same words for different types |
| `Births.copies` (`Trial/Power/BirthsLevelForm`) | `Births.scaled` (`Trial/Power/BirthsMeansScale`), `Pool.scale` (`Trial/AxiomPool/AcrossHumans`) |  |
| `BldgExample.always` (`SafeAgents/Levels/Hierarchy`) | `MisspecExample.aim` (`SafeAgents/Analyst/MisspecEx`), `AdversaryEx.sure` (`Trial/Power/AdversaryPlayers`), `HiddenInfo.pureInfo` (`Trial/Levels/BracketInfo`), `SeveralEx.person` (`Trial/Analyst/SeveralEx`), `CIRL.Talked.always` (`Trial/CIRL/VersionsWishes`), `OpenOthers.Bound.same` (`Trial/Levels/VersionsLeast`), `Mind.CostTime.PutOff.rule` (`Trial/Mind/VersionsCostTimeEx`) | data of examples |
| `BldgExample.chi` (`SafeAgents/Levels/Hierarchy`) | `RevisionExample.chi` (`SafeAgents/Levels/Revision`) | data of examples |
| `Boxes.harm` (`Trial/Rules/FleetKnowledge`) | `MadeUp.harm` (`Trial/Rules/FleetWorlds`) | the same words for different types |
| `CandidatePolicyHomotopy.strengthGraph` (`Trial/Power/OwnReference/CandidatePolicyHomotopy`) | `StockChain.OwnFixedPoint.M4Closure.graphOn` (`Trial/Power/OwnReference/StockOwnCompletedClosure`) | the same words for different types |
| `ChoiceSeeksErrors.avg` (`Trial/Rules/ChoiceSeeksErrors`) | `FleetOversight.expectation` (`Trial/Steer/FleetOversight`), `Constrained.Rating.meanBy` (`Trial/Rules/AppraisalLaws`), `Ledger.TwoPersonOffers.avg` (`Trial/Rules/LedgerTwoPersonOffers`) |  |
| `CompactSelection.PicksLeastHarm` (`Trial/Rules/EndlessHarmCompact`) | `LeastValueSelection.PicksLeastFit` (`Trial/Rules/EndlessHarmLeastValue`), `OpenHier.FittingSelection.PicksLeastFitting` (`Trial/Rules/EndlessHarmSelection`), `OpenHier.SelectionSymmetry.PicksLeast` (`Trial/Rules/EndlessHarmSymmetry`), `OpenHier.EndlessHarm.SelectionBoundary.PicksLeastValueAmong` (`Trial/Rules/EndlessHarmBoundary`) | in rounds and on hierarchies |
| `Constrained.ParGeneralOwnHomotopy.parScale` (`Trial/Power/OwnReference/ParGeneralOwnHomotopy`) | `TwoRates.RoundSoftStrengthHomotopy.roundSoftScalePar` (`Trial/Power/OwnReference/RoundSoftStrengthHomotopy`) |  |
| `Constrained.SwitchOwn.stopFixedUnit` (`Trial/Power/OwnReference/SwitchGeneralStop`) | `SwitchOwnTopological.ComparativeStatics.fixedUnit` (`Trial/Power/OwnReference/AggregationComparativeStatics`) |  |
| `Constrained.discCount` (`Trial/Rules/Promise`) | `TwoRates.geomTail` (`Trial/Power/Axioms/TwoRates`) |  |
| `Constrained.joint` (`Trial/Rules/TeamRule`) | `Others.apart` (`Trial/AxiomPool/OthersAtOnce`), `OpenHier.WeightedCyclicAdjointDuality.directedCycleProduct` (`Trial/Rules/EndlessWeightedCyclicAdjointDuality`), `Others.DummySides.profileLot` (`Trial/AxiomPool/OthersDummySides`), `Others.Majority.profileLot` (`Trial/AxiomPool/OthersMajority`), `Others.ManyContest.piLot` (`Trial/AxiomPool/OthersManyPlay`), `Others.Parity.profileLot` (`Trial/AxiomPool/OthersParityTables`) | in rounds and on hierarchies |
| `Constrained.shortfall` (`SafeAgents/Rules/ConstrainedFamily`) | `SwitchOwnTopological.charge` (`Trial/Power/OwnReference/SwitchOwnTopological`) |  |
| `CountObject.onSemiMarkov` (`SafeAgents/Power/CountSM`) | `IPObject.onRound` (`SafeAgents/Power/Axioms/OnRound`) | the same words for different types |
| `CountedAggTime.lowAt` (`Trial/Power/BirthsCountedAggTime`) | `CountedTime.lowAt` (`Trial/Power/BirthsCountedTime`) | the same words for different types |
| `CountedExtension.extendAliveWith` (`Trial/Power/BirthsCountedExtension`) | `CountedLife.extendPower` (`Trial/Power/BirthsCountedLifeVerdicts`) | the same words for different types |
| `CrowdOne.NoWorse` (`Trial/Rules/CrowdOne`) | `OpenHier.InversePositivity.M9.VectorLE` (`Trial/Rules/EndlessWeightedCyclicInversePositivity`) | in rounds and on hierarchies |
| `EventGameForm.Succ` (`SafeAgents/Core/Fin`) | `SMInstT.Link` (`SafeAgents/Power/Axioms/SMInstTLinked`) | the same words for different types |
| `EventGameForm.Timed` (`SafeAgents/Models/Domains/SemiMarkov`) | `KernelForm.Timed` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.capCount` (`SafeAgents/Analyst/Interp`) | `EventGameForm.capCountR` (`Trial/Analyst/RealExp`) | whole and real exponents |
| `EventGameForm.closeWith` (`SafeAgents/Core/Fin`) | `KernelForm.closeWith` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.gac` (`SafeAgents/Power/Metrics`) | `KernelForm.gac` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.gacBelow` (`SafeAgents/Power/Metrics`) | `KernelForm.gacBelow` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.hit` (`SafeAgents/Power/Metrics`) | `KernelForm.hit` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.hitTime` (`SafeAgents/Power/Axioms/TickReadings`) | `EventGameForm.hitTimeIn` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | the same words for different types |
| `EventGameForm.infoTuple` (`SafeAgents/Core/Fin`) | `KernelForm.infoTuple` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.label` (`SafeAgents/Core/Fin`) | `KernelForm.label` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.lift` (`SafeAgents/Core/Fin`) | `KernelForm.lift` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.liftInfo` (`SafeAgents/Core/Fin`) | `KernelForm.liftInfo` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.menuAt` (`SafeAgents/Core/Fin`) | `KernelForm.menuAt` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.pathLawFrom` (`SafeAgents/Core/Fin`) | `KernelForm.pathLawFrom` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `EventGameForm.weight` (`SafeAgents/Core/Fin`) | `KernelForm.weight` (`SafeAgents/Measurable/Form`) | the finite and the measurable layer have a game form each |
| `Events.BlockCombinatorics.blockParts` (`Trial/Rules/RoughBlockCombinatorics`) | `Events.FleetMany.groupFiber` (`Trial/Rules/FleetMany`) | the same words for different types |
| `Events.BlockCombinatorics.inducedDraw` (`Trial/Rules/RoughBlockCombinatorics`) | `Events.BlockCorrelation.induced` (`Trial/Rules/RoughBoundedDifferences`), `Events.RandomBlocks.inducedErrors` (`Trial/Rules/RoughRandomBlocks`), `Ledger.ManyPersonComparison.liftState` (`Trial/Rules/LedgerManyPersonComparison`) |  |
| `FleetDomination.mixedValue` (`Trial/Rules/FleetDomination`) | `OpenHier.SelfReferentialMoveLaws.mixedDiscount` (`Trial/Rules/EndlessSelfReferentialMoveLaws`) | in rounds and on hierarchies |
| `FleetDominationOneHierarchy.doorState` (`Trial/Rules/FleetDomination`) | `FleetOff.doorState` (`Trial/Rules/FleetOff`) | the same words for different types |
| `FleetOff.Forgetting.forgottenLevel` (`Trial/Rules/FleetOff`) | `TwoRates.Section9VaryingAccount.geometricIncrement` (`Trial/Power/Axioms/TwoRatesVaryingAccount`) |  |
| `FunctionalRules.logistic` (`Trial/Power/OwnReference/FunctionalRules`) | `StockChain.OwnFixedPoint.NoDiscount.stockLogistic` (`Trial/Power/OwnReference/StockOwnNoDiscount`) |  |
| `GoalFree.AxiomsShared` (`SafeAgents/GoalFree/Situations`) | `GoalFree.ProspectShared` (`SafeAgents/GoalFree/Prospects`) | one list for two classes of situations |
| `GoalFree.chainNext` (`Trial/GoalFree/RevealChain`) | `Steerability.weightOneTwo` (`Trial/Steer/StrategicFleetIndep`) | the same words for different types |
| `GoalFree.echo` (`Trial/GoalFree/VersionsEndStateExamples`) | `Others.pennies` (`Trial/AxiomPool/OthersAtOnce`), `CIRL.TwoButtons.left` (`Trial/CIRL/VersionsBeliefTwo`), `Constrained.Course.mine` (`Trial/Rules/LedgerAheadLimits`), `Entity.Team.fixed` (`Trial/Levels/EntityTeamEx`), `EntryCount.Halves.rows` (`Trial/Levels/FamilyCount`), `Mind.Urn.bet` (`Trial/Mind/VersionsLawSet`) | data of examples |
| `GoalSet.par` (`SafeAgents/Models/Domains/Parallel/Product`) | `GoalSet.prod` (`SafeAgents/Models/Domains/Operations`) | the same words for different types |
| `HierExample.matchStart` (`Trial/Rules/HierOverseerConvexity`) | `OverseerConvexObstruction.MatchData.matchStart` (`Trial/Rules/HierOverseerLotteryObstruction`) |  |
| `HierMetric.Same` (`SafeAgents/Power/WholeMetricNumbers`) | `HierMetricTop.Same` (`Trial/Power/WholeMetricTop`) | without and with the value `∞` |
| `HierProposal.Unseen` (`Trial/Rules/OverseerPlans`) | `OpenHier.Hides` (`Trial/Rules/VersionsHiddenHier`), `Constrained.Proposal.Unseen` (`Trial/Rules/VersionsHidden`) | in rounds and on hierarchies |
| `HierProposal.deficitFor` (`Trial/Rules/HierGroups`) | `Constrained.Proposal.deficitFor` (`Trial/Rules/OverseersGroup`) | in rounds and on hierarchies |
| `HierProposal.meanAct` (`SafeAgents/Rules/HierProposal`) | `Events.Bernstein.axisMean` (`Trial/Rules/RoughBernstein`) | in rounds and on hierarchies |
| `HierProposal.ordersAt` (`SafeAgents/Rules/HierProposal`) | `HierOverseer.ordersAt` (`Trial/Rules/HierGroups`) | in rounds and on hierarchies |
| `HierProposal.otherCost` (`Trial/Rules/HierPromise`) | `HierProposal.price` (`Trial/Rules/HierPrincipals`) | in rounds and on hierarchies |
| `HierProposal.unprevented` (`SafeAgents/Rules/HierProposal`) | `Constrained.Proposal.unprevented` (`SafeAgents/Rules/Proposal`) | in rounds and on hierarchies |
| `HierProposal.worth` (`Trial/Rules/HierPrincipals`) | `Constrained.Proposal.worth` (`Trial/Rules/PrincipalsRule`) | in rounds and on hierarchies |
| `Hierarchy.mapDur` (`SafeAgents/Power/RandMetricSure`) | `Hierarchy.relabel` (`Trial/Rules/RoughRelabel`), `Hierarchy.relabelActions` (`Trial/Rules/RoughMatchedMenus`) |  |
| `Hierarchy.nextData` (`SafeAgents/Power/WholeLowHier`) | `Hierarchy.nextDataTop` (`Trial/Power/WholeMetricTop`) | without and with the value `∞` |
| `I6aMono.tgs` (`SafeAgents/Power/Axioms/I6aMonoGadget`) | `TickPowMono.tg` (`SafeAgents/Power/Axioms/TickPowMono`) | the same words for different types |
| `IsLaw` (`SafeAgents/Models/Basics`) | `FleetOversight.IsLaw` (`Trial/Steer/FleetOversight`) | the same words for different types |
| `KernelForm.OnMenu` (`SafeAgents/Measurable/Form`) | `StatePolicy.OnMenu` (`SafeAgents/Core/Fin`) | the finite and the measurable layer have a game form each |
| `KindCountObject.pure` (`SafeAgents/Power/CountKind`) | `KindTimeCountObject.pure` (`Trial/Power/VersionsKindTime`) | the same words for different types |
| `LeastValueSelection.PicksLeastOn` (`Trial/Rules/EndlessHarmLeastValue`) | `SelectionRule.IsHarmLeast` (`Trial/Rules/EndlessHarmChoice`), `OpenHier.FittingSelection.PicksLeastValueOn` (`Trial/Rules/EndlessHarmSelection`) | in rounds and on hierarchies |
| `LeastValueSelection.PicksLeastValue` (`Trial/Rules/EndlessHarmLeastValue`) | `OpenHier.FittingSelection.PicksLeastValue` (`Trial/Rules/EndlessHarmSelection`) | in rounds and on hierarchies |
| `Ledger.TwoPersonCenteredThreeBranch.negY0` (`Trial/Rules/LedgerTwoPersonCenteredThreeBranch`) | `Ledger.TwoPersonCenteredThreeExact.y0` (`Trial/Rules/LedgerTwoPersonCenteredThreeExact`) |  |
| `Ledger.TwoPersonCenteredThreeBranch.quadValue` (`Trial/Rules/LedgerTwoPersonCenteredThreeBranch`) | `Ledger.TwoPersonCenteredThreeExact.rq` (`Trial/Rules/LedgerTwoPersonCenteredThreeExact`) |  |
| `Ledger.TwoPersonMetric.radialValue` (`Trial/Rules/LedgerTwoPersonMetric`) | `Ledger.TwoPersonStructure.centerValue` (`Trial/Rules/LedgerTwoPersonStructure`) |  |
| `Ledger.TwoPersonMetric.scaleOffer` (`Trial/Rules/LedgerTwoPersonMetric`) | `Ledger.TwoPersonStructure.scaleOffer` (`Trial/Rules/LedgerTwoPersonStructure`) |  |
| `Ledger.TwoPersonMetric.scaleState` (`Trial/Rules/LedgerTwoPersonMetric`) | `Ledger.TwoPersonStructure.scaleState` (`Trial/Rules/LedgerTwoPersonStructure`) |  |
| `Ledger.TwoPersonNormalForm.ShiftVector.validVectors` (`Trial/Rules/LedgerTwoPersonNormalForm`) | `Ledger.TwoPersonReducedNormalForm.ReducedVector.validVectors` (`Trial/Rules/LedgerTwoPersonReducedNormalForm`) | the same words for different types |
| `Ledger.TwoPersonNormalForm.ShiftVector.vectorBox` (`Trial/Rules/LedgerTwoPersonNormalForm`) | `Ledger.TwoPersonReducedNormalForm.ReducedVector.vectorBox` (`Trial/Rules/LedgerTwoPersonReducedNormalForm`) | the same words for different types |
| `Ledger.TwoPersonShiftFamilyLower.familyOffer` (`Trial/Rules/LedgerTwoPersonShiftFamilyLower`) | `Ledger.ExactFour.RadialM10.radialOffer` (`Trial/Rules/LedgerTwoPersonHorizonFourRadial`) |  |
| `Ledger.byBit` (`Trial/Rules/LedgerMany`) | `Ledger.ManyPersonComparison.pullbackOffer` (`Trial/Rules/LedgerManyPersonComparison`) | the same words for different types |
| `LevelCEndPow.randSpec` (`SafeAgents/Power/Axioms/LevelCEndPow`) | `selCVRand` (`Trial/Power/LevelCSelection`) | data of examples |
| `Lives.humans` (`Trial/Power/WeightedLives`) | `RandomCountBridge.pairsLaw` (`Trial/Power/UncertainRandomCountBridge`) | the same words for different types |
| `Mind.forgetReading` (`Trial/Mind/VersionsSensor`) | `SeveralEx.dropA` (`Trial/Analyst/SeveralEx`) | the same words for different types |
| `Mind.iidChance` (`SafeAgents/Mind/Code`) | `NoisySensor.act` (`SafeAgents/Analyst/BeliefImage`), `SMGadget.pol` (`SafeAgents/Power/Axioms/SMGadgets`), `SMMulti.pol` (`SafeAgents/Power/Axioms/SMMultiGadget`), `TickGadget.pol` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`), `TickMulti.pol` (`SafeAgents/Power/Axioms/P5aExpTickGadget`), `TickWaitGadget.pol` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`), `Mind.Coin.chance` (`SafeAgents/Mind/Belief`), `WeightSharpness.policy` (`Trial/Analyst/VersionsWeightSharpness`) | data of examples |
| `Move.forget` (`SafeAgents/Aspiration/Rule`) | `Move.fst` (`SafeAgents/Models/Domains/RoundCopy`), `Mind.Move.forgetInfo` (`SafeAgents/Mind/Belief`) | the same words for different types |
| `Museum.at'` (`Trial/Power/RefineTimeExample`) | `Pile.sit` (`Trial/Rules/RoughTables`), `Rough.sit` (`Trial/Rules/RoughGrowsWorld`), `Rough.spot` (`Trial/Rules/RoughTrees`), `RoughMenu.sit` (`Trial/Rules/RoughMenuMismatch`), `OpenHier.BranchingLevelReadingKernel.branchSit` (`Trial/Rules/EndlessBranchingLevelReadingKernel`), `OpenHier.BranchingOptionCoupling.sit` (`Trial/Rules/EndlessBranchingOptionCoupling`), `OpenHier.CyclicLevelReadingKernel.cyclicSit` (`Trial/Rules/EndlessCyclicLevelReadingKernel`), `OpenHier.GeneralChainLevelReadingKernel.sit` (`Trial/Rules/EndlessChainLevelReadingKernelN`), `Rough.MenuLeastPaceM1.spot` (`Trial/Rules/RoughMenuLeastPace`) | in rounds and on hierarchies |
| `OpenHier.BranchingInfiniteForest.constantDiscounts` (`Trial/Rules/EndlessBranchingInfiniteForest`) | `OpenHier.WeightedDeterministicBridge.constRoomDiscounts` (`Trial/Rules/EndlessWeightedDeterministicBridge`) | in rounds and on hierarchies |
| `OpenHier.BranchingLevelReadingKernel.branchRoomMap` (`Trial/Rules/EndlessBranchingLevelReadingKernel`) | `OpenHier.GeneralChainRecursion.roomMap` (`Trial/Rules/EndlessChainGeneralRecursion`) | in rounds and on hierarchies |
| `OpenHier.BranchingLevelReadingKernel.branchVals` (`Trial/Rules/EndlessBranchingLevelReadingKernel`) | `OpenHier.GeneralChainLevelReadingKernel.chainValsN` (`Trial/Rules/EndlessChainLevelReadingKernelN`) | in rounds and on hierarchies |
| `OpenHier.BranchingLevelReadingKernel.uniformPolicyBranch` (`Trial/Rules/EndlessBranchingLevelReadingKernel`) | `OpenHier.BranchingOptionCoupling.uniformPolicy` (`Trial/Rules/EndlessBranchingOptionCoupling`), `OpenHier.CyclicLevelReadingKernel.cyclicUniformPolicy` (`Trial/Rules/EndlessCyclicLevelReadingKernel`), `OpenHier.GeneralChainLevelReadingKernel.uniformPolicyN` (`Trial/Rules/EndlessChainLevelReadingKernelN`), `Others.CorrelatedMany.fairLaws` (`Trial/AxiomPool/OthersCorrelatedMany`), `Others.Majority.uniformLaw` (`Trial/AxiomPool/OthersMajority`) | in rounds and on hierarchies |
| `OpenHier.BranchingOptionCoupling.outside` (`Trial/Rules/EndlessBranchingOptionCoupling`) | `OpenHier.BranchingRankedRooms.outside` (`Trial/Rules/EndlessBranchingRankedRooms`), `OpenHier.BranchingDynamics.BranchRoomGraph.outside` (`Trial/Rules/EndlessBranchingDynamics`) | in rounds and on hierarchies |
| `OpenHier.ChainLevelReadingKernel.canonicalChainLevel` (`Trial/Rules/EndlessChainLevelReadingKernel`) | `OpenHier.ChainNonunique.chainCanonicalLevel` (`Trial/Rules/EndlessChainNonunique`) | in rounds and on hierarchies |
| `OpenHier.ChainLevelReadingKernel.chainLevelData` (`Trial/Rules/EndlessChainLevelReadingKernel`) | `OpenHier.TargetReadingChain.targetLevelData` (`Trial/Rules/EndlessTargetReadingChain`) | in rounds and on hierarchies |
| `OpenHier.CyclicLevelReadingKernel.cyclicDomain` (`Trial/Rules/EndlessCyclicLevelReadingKernel`) | `OpenHier.WeightedBranchingKernel.branchBox` (`Trial/Rules/EndlessWeightedBranching`) | in rounds and on hierarchies |
| `OpenHier.CyclicLevelReadingKernel.cyclicRoomMap` (`Trial/Rules/EndlessCyclicLevelReadingKernel`) | `OpenHier.WeightedCyclicKernel.weightedCyclicRoomMap` (`Trial/Rules/EndlessWeightedCyclicKernel`), `OpenHier.WeightedCyclicTheory.weightedCyclicRoomMap` (`Trial/Rules/EndlessWeightedCyclicTheory`) | in rounds and on hierarchies |
| `OpenHier.CyclicScalarFixedPoints.cyclicDomain` (`Trial/Rules/EndlessCyclicScalarFixedPoints`) | `OpenHier.GeneralChainProductContraction.generalChainDomain` (`Trial/Rules/EndlessChainGeneralProductContraction`) | in rounds and on hierarchies |
| `OpenHier.EndlessChain.chainData` (`Trial/Rules/EndlessChain`) | `OpenHier.EndlessTripleChain.tripleData` (`Trial/Rules/EndlessTripleChain`) | in rounds and on hierarchies |
| `OpenHier.EndlessChain.chainModel` (`Trial/Rules/EndlessChain`) | `OpenHier.EndlessTripleChain.tripleModel` (`Trial/Rules/EndlessTripleChain`), `OpenHier.FeedbackCycle.cycleModel` (`Trial/Rules/EndlessConstantBaseline`) | in rounds and on hierarchies |
| `OpenHier.EndlessHarm.PicksLeastValue` (`Trial/Rules/EndlessHarm`) | `OpenHier.EndlessHarm.ArbitraryFamily.PicksLeastHome` (`Trial/Rules/EndlessHarmFamily`) | in rounds and on hierarchies |
| `OpenHier.EndlessMultiRoom.vals` (`Trial/Rules/EndlessMultiRoom`) | `OpenHier.EndlessRoom.vals` (`Trial/Rules/EndlessRoom`), `OpenHier.EndlessRoomDifferent.vals` (`Trial/Rules/EndlessRoomDifferent`) | in rounds and on hierarchies |
| `OpenHier.EndlessRoom.goalsAdd` (`Trial/Rules/EndlessRoom`) | `OpenHier.EndlessRoomDifferent.goalsAdd` (`Trial/Rules/EndlessRoomDifferent`) | in rounds and on hierarchies |
| `OpenHier.EndlessRoom.oneModel` (`Trial/Rules/EndlessRoom`) | `OpenHier.EndlessRoomDifferent.oneModel` (`Trial/Rules/EndlessRoomDifferent`) | in rounds and on hierarchies |
| `OpenHier.EndlessRoom.roomData` (`Trial/Rules/EndlessRoom`) | `OpenHier.EndlessRoomDifferent.roomData` (`Trial/Rules/EndlessRoomDifferent`) | in rounds and on hierarchies |
| `OpenHier.PoweredChain.lowerPower` (`Trial/Rules/EndlessPoweredChain`) | `OpenHier.VaryingPowerCommon.upperPower` (`Trial/Rules/EndlessVaryingPowerCommon`) | in rounds and on hierarchies |
| `OpenHier.SelfReferentialMoveLaws.selfRoomMap` (`Trial/Rules/EndlessSelfReferentialMoveLaws`) | `OpenHier.TargetReadingChain.targetRoomMap` (`Trial/Rules/EndlessTargetReadingChain`) | in rounds and on hierarchies |
| `OpenHier.StrictDiscountGeneral.RoomCase.generalLanding` (`Trial/Rules/EndlessRuleGeneralObstruction`) | `OpenHier.TimeRunsObstruction.RoomCase.landing` (`Trial/Rules/EndlessRuleObstruction`) | in rounds and on hierarchies |
| `OpenHier.StrictDiscountGeneral.mean` (`Trial/Rules/EndlessRuleGeneralObstruction`) | `OpenHier.StrictDiscountObstruction.discountMean` (`Trial/Rules/EndlessRuleStrictObstruction`) | in rounds and on hierarchies |
| `OpenHier.StrictDiscountObstruction.RoomCase.halfMoveStep` (`Trial/Rules/EndlessRuleStrictObstruction`) | `OpenHier.TimeRunsObstruction.RoomCase.moveStep` (`Trial/Rules/EndlessRuleObstruction`) | in rounds and on hierarchies |
| `OpenHier.WeightedCyclicKernel.WeightedCyclicFixedPoints` (`Trial/Rules/EndlessWeightedCyclicKernel`) | `OpenHier.WeightedCyclicTheory.WeightedCyclicFixedPoints` (`Trial/Rules/EndlessWeightedCyclicTheory`) | in rounds and on hierarchies |
| `OpenHier.WeightedCyclicKernel.weightedCyclicProductMap` (`Trial/Rules/EndlessWeightedCyclicKernel`) | `OpenHier.WeightedCyclicTheory.weightedCyclicProductMap` (`Trial/Rules/EndlessWeightedCyclicTheory`) | in rounds and on hierarchies |
| `OpenHier.WeightedCyclicOrder.WeightedCyclicFixed` (`Trial/Rules/EndlessWeightedCyclicOrder`) | `OpenHier.WeightedCyclicSharpness.WeightedCyclicFixed` (`Trial/Rules/EndlessWeightedCyclicSharpness`) | in rounds and on hierarchies |
| `OpenHier.WeightedCyclicOrder.weightedCyclicBranchMap` (`Trial/Rules/EndlessWeightedCyclicOrder`) | `OpenHier.WeightedCyclicSharpness.weightedCyclicMap` (`Trial/Rules/EndlessWeightedCyclicSharpness`) | in rounds and on hierarchies |
| `OpenHier.WeightedCyclicRotation.uniformSuccessorWeights` (`Trial/Rules/EndlessWeightedCyclicRotation`) | `OpenHier.TropicalConvergence.M8.uniformWeights` (`Trial/Rules/EndlessWeightedCyclicTropicalConvergenceExample`) | in rounds and on hierarchies |
| `OpenHier.atHarm` (`SafeAgents/Rules/HierRounds`) | `Constrained.inSet` (`Trial/Rules/DamageSeveral`) | in rounds and on hierarchies |
| `OpenHier.follow` (`SafeAgents/Rules/HierWorst`) | `Constrained.Proposal.answerBy` (`SafeAgents/Rules/ProposalKnown`) | in rounds and on hierarchies |
| `OpenHier.predicted` (`SafeAgents/Rules/HierDegree`) | `OpenHier.asModel` (`Trial/Rules/HierAppraisal`) | in rounds and on hierarchies |
| `OpenHier.relabelActionsPolicy` (`Trial/Rules/RoughMatchedMenus`) | `OpenHier.relabelPolicy` (`Trial/Rules/RoughRelabel`) | in rounds and on hierarchies |
| `OpenOthers.Bound.gain` (`Trial/Levels/VersionsLeast`) | `Others.Blind.matchingTable` (`Trial/AxiomPool/OthersRobotBlind`), `Others.DummySides.xorTable` (`Trial/AxiomPool/OthersDummySides`), `Others.FiniteMatrixObstruction.matchingPayoff` (`Trial/AxiomPool/OthersFiniteMatrixObstruction`) |  |
| `Others.CesaroDual.negPlay` (`Trial/AxiomPool/OthersCesaroDual`) | `Others.MeanPayoffHistoryOptimality.playNegSwap` (`Trial/AxiomPool/OthersMeanPayoffHistoryOptimality`) | the same words for different types |
| `Others.CorrelatedMany.hiddenTable` (`Trial/AxiomPool/OthersCorrelatedMany`) | `Others.ManySides.agreeTable` (`Trial/AxiomPool/OthersManySides`) | the same words for different types |
| `Others.DiscountedSaddle.greedyMaxAction` (`Trial/AxiomPool/OthersDiscountedSaddle`) | `Others.VanishingDiscount.greedyMaxAction` (`Trial/AxiomPool/OthersVanishingDiscount`) |  |
| `Others.DiscountedSaddle.greedyMinAction` (`Trial/AxiomPool/OthersDiscountedSaddle`) | `Others.VanishingDiscount.greedyMinAction` (`Trial/AxiomPool/OthersVanishingDiscount`) |  |
| `Others.DiscountedSaddle.profileDiscounted` (`Trial/AxiomPool/OthersDiscountedSaddle`) | `Others.VanishingDiscount.profileDiscounted` (`Trial/AxiomPool/OthersVanishingDiscount`) |  |
| `Others.DummySides.IsIndependentValue` (`Trial/AxiomPool/OthersDummySides`) | `Others.Parity.IsIndependentValue` (`Trial/AxiomPool/OthersParityTables`) |  |
| `Others.EnergyHistoryDeterminacy.ValidWalk` (`Trial/AxiomPool/OthersEnergyHistoryDeterminacy`) | `Others.EnergyHistoryMax.ValidHistory` (`Trial/AxiomPool/OthersEnergyHistoryMax`), `Others.HistoryStrategySemantics.ValidHistory` (`Trial/AxiomPool/OthersHistoryStrategySemantics`) |  |
| `Others.EnergyHistoryMax.FollowsMaxHistory` (`Trial/AxiomPool/OthersEnergyHistoryMax`) | `Others.HistoryStrategySemantics.FollowsStartHistoryMax` (`Trial/AxiomPool/OthersHistoryStrategySemantics`) |  |
| `Others.EnergyHistoryMax.FollowsMinHistory` (`Trial/AxiomPool/OthersEnergyHistoryMax`) | `Others.HistoryStrategySemantics.FollowsStartHistoryMin` (`Trial/AxiomPool/OthersHistoryStrategySemantics`) |  |
| `Others.EnergyHistoryMax.MaxHistoryValid` (`Trial/AxiomPool/OthersEnergyHistoryMax`) | `Others.HistoryStrategySemantics.StartHistoryMaxValid` (`Trial/AxiomPool/OthersHistoryStrategySemantics`) |  |
| `Others.EnergyHistoryMax.MinHistoryValid` (`Trial/AxiomPool/OthersEnergyHistoryMax`) | `Others.HistoryStrategySemantics.StartHistoryMinValid` (`Trial/AxiomPool/OthersHistoryStrategySemantics`) |  |
| `Others.EnergyPotential.ValidStrategy` (`Trial/AxiomPool/OthersEnergyPotential`) | `Others.OnePlayerEnergy.ValidStrategy` (`Trial/AxiomPool/OthersOnePlayerEnergy`), `Others.OnePlayerMeanPayoff.IsPolicy` (`Trial/AxiomPool/OthersOnePlayerMeanPayoff`) |  |
| `Others.EnergyPotential.profile` (`Trial/AxiomPool/OthersEnergyPotential`) | `Others.MemorylessProfileEnergy.action` (`Trial/AxiomPool/OthersProfileEnergy`) |  |
| `Others.EnergyPotentialHistory.FollowsMemorylessMin` (`Trial/AxiomPool/OthersEnergyPotentialHistory`) | `Others.JointProfile.FollowsFixedMin` (`Trial/AxiomPool/OthersJointProfile`) |  |
| `Others.FourSides.table4` (`Trial/AxiomPool/OthersFourSides`) | `Others.TernarySides.ternDiag4` (`Trial/AxiomPool/OthersTernarySides`) | the same words for different types |
| `Others.HistoryEnergy.playPrefix` (`Trial/AxiomPool/OthersHistoryEnergy`) | `Others.UniformCycleMean.prefixEdges` (`Trial/AxiomPool/OthersUniformCycleMean`) | the same words for different types |
| `Others.HistoryOptimality.shiftArena` (`Trial/AxiomPool/OthersHistoryOptimality`) | `Others.OnePlayerEnergy.shiftReward` (`Trial/AxiomPool/OthersOnePlayerEnergy`), `Others.PathPotential.shiftArena` (`Trial/AxiomPool/OthersPathPotential`) |  |
| `Others.InfiniteReach.Arena.Good` (`Trial/AxiomPool/OthersInfiniteReach`) | `Others.ManyInfiniteReach.ManyArena.Good` (`Trial/AxiomPool/OthersManyInfiniteReach`) | the same words for different types |
| `Others.InfiniteReach.Arena.rank` (`Trial/AxiomPool/OthersInfiniteReach`) | `Others.ManyInfiniteReach.ManyArena.rank` (`Trial/AxiomPool/OthersManyInfiniteReach`) | the same words for different types |
| `Others.InfiniteReach.Arena.strategy` (`Trial/AxiomPool/OthersInfiniteReach`) | `Others.ManyInfiniteReach.ManyArena.strategy` (`Trial/AxiomPool/OthersManyInfiniteReach`) | the same words for different types |
| `Others.LocalReachablePotential.negSwapStrategy` (`Trial/AxiomPool/OthersLocalReachablePotentials`) | `Others.ValueTightGlobal.negSwapStrategy` (`Trial/AxiomPool/OthersValueTightGlobal`) |  |
| `Others.OnePlayerEnergy.cesaro` (`Trial/AxiomPool/OthersOnePlayerEnergy`) | `Others.OnePlayerMeanPayoff.cesaro` (`Trial/AxiomPool/OthersOnePlayerMeanPayoff`) |  |
| `Others.OnePlayerMeanPayoff.cumulative` (`Trial/AxiomPool/OthersOnePlayerMeanPayoff`) | `Others.TwoStateMeanPayoff.rewardSum` (`Trial/AxiomPool/OthersTwoStateMeanPayoff`) | the same words for different types |
| `Others.PotentialMeanPayoff.strategyOf` (`Trial/AxiomPool/OthersPotentialMeanPayoff`) | `Others.ValueTightSemantics.obstructionStrategy` (`Trial/AxiomPool/OthersValueTightSemantics`) | the same words for different types |
| `Others.TernarySides.ternDiag3` (`Trial/AxiomPool/OthersTernarySides`) | `Others.ThreeSides.diagTable` (`Trial/AxiomPool/OthersThreeSides`) | the same words for different types |
| `OwnGridCounter.Sharp.mesh` (`Trial/Rules/WideOwnGridSharp`) | `WideOpen.MoveTopology.seqWeight` (`Trial/Power/WideMoveTopology`), `OpenHier.EndlessHarm.SelectionBoundary.natReciprocalHarm` (`Trial/Rules/EndlessHarmBoundary`) | in rounds and on hierarchies |
| `Pool.AxiomDeathLeast` (`SafeAgents/AxiomPool/OthersGoals`) | `Pool.AxiomChoiceHelps` (`Trial/AxiomPool/Options`) | one demand under two headings of the catalogue |
| `Pool.AxiomDeathLeastAny` (`SafeAgents/AxiomPool/OthersGoals`) | `Pool.AxiomLeastPower` (`Trial/AxiomPool/OptionsChance`) | one demand under two headings of the catalogue |
| `Pool.Menu.Ok` (`SafeAgents/AxiomPool/Menus`) | `Entity.Team.Ok` (`Trial/Levels/EntityTeam`) | the same words for different types |
| `Pool.mixLaw` (`Trial/AxiomPool/ChanceLemmas`) | `SharpStability.mix` (`Trial/Rules/RoughSharpJensenMixtureStability`) |  |
| `Pool.soft` (`Trial/AxiomPool/RoundsBehaviour`) | `Constrained.Course.soft` (`Trial/Rules/PrincipalsPlay`) | the same words for different types |
| `Pool.sureOf` (`Trial/AxiomPool/OptionsLemmas`) | `VoteManyPlay.payoffK` (`Trial/AxiomPool/OthersManyVotePlay`), `VoteWholePlay.payoff` (`Trial/AxiomPool/OthersVoteWholePlay`), `WideOpen.MoveTopology.pointProb` (`Trial/Power/WideMoveTopology`) |  |
| `Pool.through` (`SafeAgents/AxiomPool/Volumes`) | `FleetSharing.weightedMean` (`Trial/Rules/FleetSharing`), `Others.ownMix` (`Trial/AxiomPool/OthersValue`), `Uncertain.seenChance` (`Trial/Power/UncertainLearning`) | the same sum for the volumes behind a channel, for a lot of a person, and for a belief |
| `PowerPolicy.cap` (`Trial/Examples/PowerPolicy`) | `PowerRound.cap` (`Trial/Examples/PowerRound`) | data of examples |
| `PowerPolicy.capTab` (`Trial/Examples/PowerPolicy`) | `PowerRound.capTab` (`Trial/Examples/PowerRound`) | data of examples |
| `Rough.GenericCapTransfer.CapAt` (`Trial/Rules/RoughGenericCapTransfer`) | `Rough.GenericCollapse.ScalarCap` (`Trial/Rules/RoughGenericCollapse`) |  |
| `Rough.GenericCapTransfer.capFactor` (`Trial/Rules/RoughGenericCapTransfer`) | `Rough.GenericCollapse.capFactor` (`Trial/Rules/RoughGenericCollapse`) |  |
| `Rough.GenericCapTransfer.capPace` (`Trial/Rules/RoughGenericCapTransfer`) | `Rough.GenericCollapse.capPace` (`Trial/Rules/RoughGenericCollapse`) |  |
| `Rough.MenuMismatch` (`Trial/Rules/RoughMenuMismatch`) | `Rough.MenuReachable.MenuMismatch` (`Trial/Rules/RoughMenuReachable`) |  |
| `Rough.PowerBounds` (`Trial/Rules/RoughPowerLeast`) | `Rough.NearPowerSharpness.NearPowerBounds` (`Trial/Rules/RoughNearPowerSharpness`) |  |
| `Rough.doorFactor` (`Trial/Rules/RoughMissingLeast`) | `Rough.pathFactor` (`Trial/Rules/RoughGrowsRule`) |  |
| `Rough.pairMean` (`Trial/Rules/RoughPairTilted`) | `Rough.pairTilted` (`Trial/Rules/RoughTwoActionTilted`) |  |
| `RoughMenuComputed.pick` (`Trial/Rules/RoughFiniteMenu`) | `OpenHier.PoweredChain.deterministic` (`Trial/Rules/EndlessPoweredSeparation`), `OpenHier.VaryingPowerCriterion.boolPolicy` (`Trial/Rules/EndlessVaryingPowerCriterion`) | in rounds and on hierarchies |
| `RoundModel.IsChild` (`SafeAgents/Power/Axioms/CountTree`) | `RoundForm.Next` (`Trial/Power/Embedding`) | the same words for different types |
| `SMGadget.record` (`SafeAgents/Power/Axioms/SMGadgets`) | `TickGadget.record` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`), `TickWaitGadget.record` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`) | data of examples |
| `SMGadget.target` (`SafeAgents/Power/Axioms/SMGadgets`) | `TickGadget.target` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`) | data of examples |
| `SMIPC01.coins` (`SafeAgents/Power/Axioms/SMIPC01Gadget`) | `SMMulti.coins` (`SafeAgents/Power/Axioms/SMMultiGadget`) | the same words for different types |
| `SMIPC01.record` (`SafeAgents/Power/Axioms/SMIPC01Gadget`) | `TickScaled.record` (`SafeAgents/Power/Axioms/TickScaledReal`) | the same words for different types |
| `SMLGadget.tgt` (`SafeAgents/Power/Axioms/SMFirstLGadget`) | `TickPowMono.tE` (`SafeAgents/Power/Axioms/TickPowMono`) | the same words for different types |
| `SMLeak.goals` (`SafeAgents/Power/Axioms/SMFirstIP`) | `IPZGadget.goals` (`Trial/Power/Axioms/FirstIPVerdictZProof`) | data of examples |
| `SMMulti.Tm` (`SafeAgents/Power/Axioms/SMMultiGadget`) | `TickMulti.Tm` (`SafeAgents/Power/Axioms/P5aExpTickGadget`) | the same words for different types |
| `SMMulti.record` (`SafeAgents/Power/Axioms/SMMultiGadget`) | `TickMulti.record` (`SafeAgents/Power/Axioms/P5aExpTickGadget`) | the same words for different types |
| `SMMulti.spec` (`SafeAgents/Power/Axioms/SMMultiGadget`) | `TickMulti.spec` (`SafeAgents/Power/Axioms/P5aExpTickReal`) | the same words for different types |
| `SMWLat.PosW` (`SafeAgents/Power/Axioms/SMFirstPWScale`) | `Births.AllPos` (`Trial/Power/BirthsMeans`), `Lives.PosNumbers` (`Trial/Power/WeightedLives`) | the library has it for pairs of numbers; to be joined when the trial definition moves to the library |
| `SMWLat.wsit` (`SafeAgents/Power/Axioms/SMFirstPWScale`) | `SemiMarkovSit.withWeight` (`SafeAgents/Power/Axioms/SMSuffP`) | the same words for different types |
| `SemiMarkovExample.SplitRound.expNegP` (`Trial/Power/SemiMarkovExamples`) | `TickExample.Levels.expNegP` (`Trial/Power/TickExamples`) | data of examples |
| `SemiMarkovModel.toWorld` (`SafeAgents/Models/Domains/SemiMarkovModel`) | `TickModel.toWorld` (`SafeAgents/Models/Domains/TickModel`) | the same words for different types |
| `SemiMarkovSit.IsGoal` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.IsGoal` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SemiMarkovSit.IsPlay` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.IsPlay` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SemiMarkovSit.capv` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.capv` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SemiMarkovSit.law` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.law` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SemiMarkovSit.lpv` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.lpv` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SemiMarkovSit.playStarts` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.playStarts` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SemiMarkovSit.target` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.target` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SemiMarkovSit.tpv` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | `TickSit.tpv` (`SafeAgents/Power/Axioms/TickReadings`) | the same words for different types |
| `SharpEquality.weightOfMean` (`Trial/Rules/RoughSharpJensenEquality`) | `SharpFixedMean.endpointWeight` (`Trial/Rules/RoughSharpJensenFixedMean`) |  |
| `SharpMeasure.diracMixture` (`Trial/Rules/RoughSharpJensenArbitraryMeasure`) | `SharpMeasureBridge.endpointDiracMeasure` (`Trial/Rules/RoughSharpJensenMeasure`) |  |
| `SharpRatio.ratioGapParameter` (`Trial/Rules/RoughSharpJensenRatio`) | `SharpUniversal.ratioGapParameter` (`Trial/Rules/RoughSharpJensenUniversal`) |  |
| `Steerability.kindShift` (`SafeAgents/Steer/StrategicKinds`) | `WholeAgg.raise` (`SafeAgents/Power/WholeAggRule`) | for lists with kinds and for multisets |
| `StockChain.OwnFixedPoint.FoldCharacterisation.stockOwnMiddleFixedPoint` (`Trial/Power/OwnReference/StockOwnFoldCharacterisation`) | `StockChain.OwnFixedPoint.GeneralMultiplicity.stockGeneralMiddleFixedPoint` (`Trial/Power/OwnReference/StockOwnGeneralMultiplicity`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives.eighteenthGapNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioEighteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioNineteenthDerivatives.nineteenthGapEighteenthNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioNineteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives.eighteenthGapNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioEighteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioNineteenthDerivatives.nineteenthGapEighteenthNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioNineteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives.eighteenthGapSeventeenthNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioEighteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives.seventeenthGapNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioSeventeenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioEighteenthDerivatives.eighteenthGapSeventeenthNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioEighteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives.seventeenthGapNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioSeventeenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives.fifteenthGapFourteenthNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioFifteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives.fourteenthGapNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioFourteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives.fifteenthGapFourteenthNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioFifteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives.fourteenthGapNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioFourteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives.fifteenthGapNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioFifteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives.sixteenthGapFifteenthNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioSixteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioFifteenthDerivatives.fifteenthGapNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioFifteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives.sixteenthGapFifteenthNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioSixteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives.fourteenthGapThirteenthNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioFourteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioThirteenthDerivatives.thirteenthNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioThirteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioFourteenthDerivatives.fourteenthGapThirteenthNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioFourteenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioThirteenthDerivatives.thirteenthNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioThirteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives.seventeenthGapSixteenthNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioSeventeenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives.sixteenthGapNumPoly` (`Trial/Power/OwnReference/MiddleCubicGapRatioSixteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.MiddleCubicGapRatioSeventeenthDerivatives.seventeenthGapSixteenthNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioSeventeenthDerivatives`) | `StockChain.OwnFixedPoint.MiddleCubicGapRatioSixteenthDerivatives.sixteenthGapNumPolyDeriv` (`Trial/Power/OwnReference/MiddleCubicGapRatioSixteenthDerivatives`) |  |
| `StockChain.OwnFixedPoint.SmallBeta.stockOwnGap` (`Trial/Power/OwnReference/StockOwnSmallBeta`) | `StockChain.OwnFixedPoint.SoftComparison.stockRefGap` (`Trial/Power/OwnReference/StockOwnSoftComparison`) |  |
| `TickGadget.chain` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`) | `TickWaitGadget.chain` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`) | the same words for different types |
| `TickGadget.mDead` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`) | `TickWaitGadget.mDead` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`) | the same words for different types |
| `TickGadget.mGoal` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`) | `TickWaitGadget.mGoal` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`) | the same words for different types |
| `TickGadget.mRoot` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`) | `TickWaitGadget.mRoot` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`) | the same words for different types |
| `TickGadget.mStep` (`SafeAgents/Power/Axioms/TickFirstGACGadgets`) | `TickWaitGadget.mStep` (`SafeAgents/Power/Axioms/LevelCVerdictGadget`) | the same words for different types |
| `TickSit.AttainedNow` (`SafeAgents/Power/Axioms/TickReadings`) | `TimedSit.AttainedNow` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | the same words for different types |
| `TickSit.EventDuration` (`SafeAgents/Power/Axioms/TickReadings`) | `TimedSit.EventDuration` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | the same words for different types |
| `TickSit.ParAdm` (`SafeAgents/Power/Axioms/TickReadings`) | `TimedSit.ParAdm` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | the same words for different types |
| `TickSit.nextLaw` (`SafeAgents/Power/Axioms/TickReadings`) | `TimedSit.nextLaw` (`SafeAgents/Power/Axioms/SemiMarkovReadings`) | the same words for different types |
| `TimeDatum.joint` (`SafeAgents/Power/RandCount`) | `WayDatum.joint` (`SafeAgents/Power/WholeCountData`) | the same words for different types |
| `TwoRates.ContinuousOptimality.planValue` (`Trial/Power/Axioms/TwoRatesContinuousOptimality`) | `TwoRates.ContinuousOptimality.value` (`Trial/Power/Axioms/TwoRatesContinuousOptimalityAnalytic`) |  |
| `TwoRates.CycleAccount.Reachable` (`Trial/Power/Axioms/TwoRatesCycleAccount`) | `TwoRates.CycleAccountBellman.Reachable` (`Trial/Power/Axioms/TwoRatesCycleAccountBellman`), `TwoRates.CycleAccountUnbounded.Reachable` (`Trial/Power/Axioms/TwoRatesCycleAccountUnbounded`) |  |
| `TwoRates.CycleAccount.playTransfer` (`Trial/Power/Axioms/TwoRatesCycleAccount`) | `TwoRates.CycleAccountUnbounded.transfer` (`Trial/Power/Axioms/TwoRatesCycleAccountUnbounded`) |  |
| `TwoRates.CycleAccountBellman.prod` (`Trial/Power/Axioms/TwoRatesCycleAccountBellman`) | `TwoRates.CycleAccountUnbounded.prod` (`Trial/Power/Axioms/TwoRatesCycleAccountUnbounded`) |  |
| `TwoRates.IndependentBitsOneDate.secondCount` (`Trial/Power/Axioms/IndependentBitsOneDate`) | `TwoRates.RoughSoftWaitStationary.scalarVr` (`Trial/Power/Axioms/RoughSoftWaitStationary`) |  |
| `TwoRates.RoughSoftWaitObstruction.natParams` (`Trial/Power/Axioms/RoughSoftWaitObstruction`) | `TwoRates.RoughSoftWaitRecurrence.bitParams` (`Trial/Power/Axioms/RoughSoftWaitRecurrence`) | the same words for different types |
| `TwoRates.accountAlong` (`Trial/Power/Axioms/TwoRatesGeneralAccount`) | `TwoRates.playAccount` (`Trial/Power/Axioms/TwoRatesPlayAccount`) |  |
| `TwoRates.accountWeight` (`Trial/Power/Axioms/TwoRatesGeneralAccount`) | `TwoRates.Section9VaryingAccount.suffixProd` (`Trial/Power/Axioms/TwoRatesVaryingAccount`), `TwoRates.SectionNineChoice.discProd` (`Trial/Power/Axioms/TwoRatesStoppingChoice`) |  |
| `TwoRates.geomSum` (`Trial/Power/Axioms/TwoRates`) | `OpenHier.DiscountAsymptotics.M9.neumannPartial` (`Trial/Rules/EndlessWeightedCyclicDiscountAsymptotics`) | in rounds and on hierarchies |
| `TwoRates.twoRoundMinimizer` (`Trial/Power/Axioms/TwoRoundMinimizerStatics`) | `TwoRates.StockStatics.twoRoundMinimizer` (`Trial/Power/Axioms/TwoRoundMinimizerStockStatics`) |  |
| `TwoRates.usedBits` (`Trial/Power/Axioms/IndependentBitsWait`) | `Others.DiscountedLimit.totalReward` (`Trial/AxiomPool/OthersDiscountedLimit`), `Others.HistoryMeanPayoff.rewardSum` (`Trial/AxiomPool/OthersHistoryMeanPayoff`) |  |
| `TwoSt` (`Trial/Levels/FamilyExamples`) | `SharpTwoPoint.count` (`Trial/Rules/RoughPersonLevelSharp`) | the same words for different types |
| `Uncertain.Countable.IsLawTsum` (`Trial/Power/UncertainCountable`) | `Uncertain.CountableGeometricExample.CountableLaw` (`Trial/Power/UncertainCountableExample`) | the same words for different types |
| `Uncertain.Countable.beliefAfterTsum` (`Trial/Power/UncertainCountable`) | `Uncertain.CountableGeometricExample.beliefAfterTsum` (`Trial/Power/UncertainCountableExample`) | the same words for different types |
| `Uncertain.Countable.seenChanceTsum` (`Trial/Power/UncertainCountable`) | `Uncertain.CountableGeometricExample.seenChanceTsum` (`Trial/Power/UncertainCountableExample`), `Uncertain.CountableObstruction.seenChanceTSum` (`Trial/Power/UncertainCountableObstruction`) |  |
| `Uncertain.CountableGeometricExample.prior` (`Trial/Power/UncertainCountableExample`) | `Uncertain.CountableSummabilityCounterexample.prior` (`Trial/Power/UncertainCountableSummability`), `Uncertain.Countable.SummabilityCounterexample.prior` (`Trial/Power/UncertainCountableTimeCounterexample`) |  |
| `Uncertain.DegenerateWaitTimeRule.observedJoint` (`Trial/Power/UncertainDegenerateWait`) | `Uncertain.DegenerateWaitTimeRule.valueData` (`Trial/Power/UncertainDegenerateWait`), `Uncertain.RandomWaitObserved.observedNext` (`Trial/Power/UncertainRandomWaitObserved`) | the same words for different types |
| `Uncertain.MeasureBridge.levelPMeasure` (`Trial/Power/UncertainAtomicMeasure`) | `Uncertain.MeasureMetric.levelPMeasure` (`Trial/Power/UncertainMeasureMetric`) | the same words for different types |
| `Uncertain.seqLikelihood` (`Trial/Power/UncertainSequentialLooks`) | `Uncertain.General.seqLikelihoodIntegral` (`Trial/Power/UncertainMeasure`) | the same words for different types |
| `VoteManyPlay.CoalitionOk` (`Trial/AxiomPool/OthersManyVotePlay`) | `VoteWholePlay.OwnOk` (`Trial/AxiomPool/OthersVoteWholePlay`) | the same words for different types |
| `VoteManyPlay.JointOkK` (`Trial/AxiomPool/OthersFourVoteAtOnce`) | `VoteWholePlay.JointOk` (`Trial/AxiomPool/OthersVoteWholePlay`) | the same words for different types |
| `VoteManyPlay.purePlan` (`Trial/AxiomPool/OthersManyVotePlay`) | `VoteWholePlay.ownAlways` (`Trial/AxiomPool/OthersVoteWholePlay`) | the same words for different types |
| `WayModel.relabel` (`Trial/Rules/RoughRelabel`) | `WayModel.relabelActions` (`Trial/Rules/RoughMatchedMenus`) |  |
| `WeightsOK` (`SafeAgents/Power/Axioms/Weighted`) | `OpenHier.BranchingLevelReadingKernel.BranchPositive` (`Trial/Rules/EndlessBranchingLevelReadingKernel`), `OpenHier.CyclicLevelReadingKernel.CyclicPositiveValues` (`Trial/Rules/EndlessCyclicLevelReadingKernel`), `OpenHier.GeneralChainRecursion.PositiveValues` (`Trial/Rules/EndlessChainGeneralRecursion`), `OpenHier.WeightedCyclicKernel.WeightedCyclicPositive` (`Trial/Rules/EndlessWeightedCyclicKernel`) | in rounds and on hierarchies |
| `WholeAgg.AggHierAxioms` (`SafeAgents/Power/WholeAggHier`) | `Counted.Axioms` (`Trial/Power/BirthsCountedAgg`) | the same words for different types |
| `WholeCount.famCount` (`SafeAgents/Power/WholeCountFamily`) | `WholeCount.timeFam` (`Trial/Power/RandNeededCountFam`) | for sure and for random times |
| `WholeCount.termSum` (`SafeAgents/Power/WholeCountCore`) | `Births.kindSum` (`Trial/Power/BirthsViewLists`) | the same words for different types |
| `WholeLow.IsMoveLaw` (`SafeAgents/Power/WholeLowRule`) | `WholeLow.IsEndLaw` (`Trial/Power/VersionsEndWeight`), `WholeLow.IsTopLaw` (`Trial/Power/WholeLowTop`), `Uncertain.DegenerateWaitTimeRule.IsJointLaw` (`Trial/Power/UncertainDegenerateWait`) | without and with the value `∞` |
| `WholeLow.lowOf` (`SafeAgents/Power/WholeLowRule`) | `CrowdOne.expPotential` (`Trial/Rules/CrowdOne`) |  |
| `WholeLow.twoMoves` (`SafeAgents/Power/WholeLowRule`) | `WholeLow.twoMovesTop` (`Trial/Power/WholeLowTop`) | without and with the value `∞` |
| `WideModel.Keeps` (`Trial/Power/WideGrid`) | `WideOpen.Keeps` (`Trial/Power/WideLoop`) | the same words for different types |
| `WideModel.Near` (`Trial/Power/WideError`) | `WideOpen.Near` (`Trial/Power/WideOwnError`) | the same words for different types |
| `WideOpen.DirectChoice.uniformLaw` (`Trial/Power/WideMoveDirectChoice`) | `WideOpen.ErrorSources.zeroSoftRule` (`Trial/Power/WideGridErrorSources`), `WideOpen.ZeroBetaGrid.uniformLaw` (`Trial/Power/WideGridZeroBeta`) |  |
| `WideOpen.EmptyMove.bot` (`Trial/Power/WideMoveEmpty`) | `WideOpen.LawInvariantMove.invReference` (`Trial/Power/WideMoveLawInvariant`) |  |
| `WideProposal.CountableRisk.fixedHarmAfter` (`Trial/Rules/WideOwnCountableRisk`) | `WideProposal.OwnPathReadings.responseAfter` (`Trial/Rules/WideOwnPathReadings`) |  |
| `coinLaw` (`SafeAgents/Power/DecisionVerdictsLaw`) | `Constrained.evenCoin` (`Trial/Rules/VersionsBestChanceExample`) | the same words for different types |
| `cutErase` (`SafeAgents/Power/EndlessCut`) | `withoutPlans` (`Trial/Rules/VersionsPlansBook`), `Hierarchy.forget` (`Trial/Power/RefineRandom`) | the same words for different types |
| `goalContribution` (`SafeAgents/Power/IPPointwiseGen`) | `goalContributionReal` (`Trial/Power/TrajCountReal`) | whole and real exponents |
| `listPowSum` (`SafeAgents/Power/IPPointwise`) | `Steerability.attCount` (`SafeAgents/Steer/Strategic`), `Steerability.fleetCount` (`SafeAgents/Steer/Strategic`) | the same sum for different quantities; whole exponents in the last one |
| `players` (`SafeAgents/Models/Basics`) | `CountedSeen.populationOf` (`Trial/Power/BirthsCountedSeenDeath`), `GoalFree.pairs` (`Trial/GoalFree/NoLotsTypes`), `Likeness.others` (`Trial/Power/VersionsLikenessPartly`) | the same words for different types |
