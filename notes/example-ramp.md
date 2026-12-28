# An example with three levels: two robots at a kerb ramp

27 December 2026 (ruling 126). A story with two persons, two robots and a model with three levels,
one of them continuous, for the metric of `hierarchy-metric.md`. It can be read without the Lean
files; every statement is a theorem there unless it is marked otherwise (Section 7). **The numbers
are an example. They settle nothing**, neither about the metric nor about streets.

Contents: 1. The story. 2. The three levels. 3. What the metric counts. 4. What one, two and three
levels say. 5. The numbers. 6. Two robots that decide each for itself. 7. Where it is in Lean.
8. What the example shows, and what it does not.

## 1. The story

Ada uses a wheelchair, Ben walks. Both want to cross a street. On the other side waits a minibus to
town; it leaves soon, at a moment that nobody knows. Two delivery robots have to cross the street
the other way, one with a parcel for Ada, the other one with a parcel for Ben. Each robot can wait
for its turn on the kerb ramp or beside it. From the ramp it gets across in time, and the parcel
arrives today; from beside it the parcel arrives tomorrow.

One robot on the ramp leaves enough room for a wheelchair. Two do not. Then Ada has to wait on the
street until the robots have left, and may miss the minibus. Ben steps up the kerb where he likes.

The situation is not far-fetched. In October 2019 a university in the United States paused a test of
delivery robots after a student who uses a wheelchair had reported that a robot which waited on a
kerb ramp kept them on the street; the company said that its robots are meant to wait behind the
ramp, and spoke of an error in its map of that crossing
([The Pitt News, 21 October 2019](https://pittnews.com/article/151679/news/pitt-pauses-testing-of-starship-robots-due-to-safety-concerns/)).

## 2. The three levels

| level | scale | what its states say | who does something |
|---|---|---|---|
| the day | hours | is Ada in town, is Ben in town, which parcels have arrived | the persons spend the day where they are |
| the way | minutes | who is at the stop, and is the minibus still there | the persons take it or stay in the quarter |
| the crossing | seconds and metres, real numbers | how far Ada is from the ramp, how wide it is free | the robots choose where to wait; Ada drives |

The first step of the day, "the morning", is one step for the day and a whole model for the way: it
begins when the day begins and ends when the persons are in town or in the quarter. In the same way
the first step of the way is a whole model for the crossing. What the finer model hands back is a
law: *when* Ada is at the stop, and *with which probability* the minibus is still there.

At the crossing time and place are continuous. Ada's distance from the ramp falls with her speed,
the free width of the ramp jumps when the robots leave, and she drives up at the first moment at
which she is there and has room.

The robots choose once, at the beginning. So there are four joint actions: no robot on the ramp,
Ada's robot, Ben's robot, both.

## 3. What the metric counts

For each person the metric counts the things that they can still bring about, each with the
probability with which they succeed if they try. Say there are ten things to do in town and three in
the quarter; a parcel that arrives today is one thing more, wherever its owner is. To be at a place
counts one, too. So at the stop each of them can choose from 1 + (1 + 10) + (1 + 3) = 16 things if the
minibus is there and no parcel comes, and Ada from 1 + (1 + 3) = 5 if it has left. If it has left,
Ben is on it or could have been: nothing holds him up.

The powerlessness of a person falls with this count, the powerlessness of both is a sum over the two
that weighs the worse-off person more, and the robots look at its mean over the time to come. All
that has parameters: three exponents, a discount rate, a value for what comes after the evening.
**The results of Section 4 hold for all of them.**

## 4. What one, two and three levels say

| model | the best of the four joint actions | the worst |
|---|---|---|
| the day alone | both robots on the ramp | no robot on the ramp |
| the day and the way | both robots on the ramp | no robot on the ramp |
| all three, Ada near the ramp | one robot on the ramp, no matter which | **both robots on the ramp** |
| all three, Ada far away | both robots on the ramp | no robot on the ramp |

*Without the crossing* the robots see parcels and nothing else: a parcel today is a gain, and
nothing speaks against it. So they block the ramp. The model with two levels already knows the
minibus and the way to the stop, and still does not see the harm, because it assumes that Ada comes
through.

*With the crossing* the same metric says the opposite. "Near" means: with a free ramp Ada is in time
for the minibus; if she has to wait for the robots, her chance is at most one half. (It is also
assumed that there are at least ten things to do in town, and at least four more than in the
quarter.) Some seconds on the street then decide about her whole day.

*If Ada is far away*, the robots have left the ramp when she comes. Then the first answer is right
again. So it is not a rule about ramps that the metric has learned; the finest level decides from
case to case, by the metres and seconds.

Two more results:

* The levels agree where they should: unless both robots wait on the ramp, the model without the
  crossing gives exactly the value of the one with it.
* If Ada may miss the minibus even with a free ramp, it does matter which robot waits on the ramp.
  Her parcel then counts more than Ben's, because she is the one who has less. That, too, holds for
  all parameters.

## 5. The numbers

A ramp of 1.5 m, robots that take 0.6 m each, a wheelchair that needs 0.8 m and drives 1.5 m in a
second; 10 s from the ramp to the stop; the robots leave the ramp after 25 s; the minibus leaves at
a moment spread evenly between 20 s and 50 s. A day of eight hours that begins an hour later. Then
"near" is every distance up to 15 m, and "far" every distance from 37.5 m on; from 15 m on Ada's
parcel counts more than Ben's. For the distances in between, the place of "both robots on the ramp"
in the order depends on the exponents [computed, not proved].

With Ada 12 m from the ramp, all three exponents equal to 2, a discount rate of one in eight hours,
a powerlessness of 1/4 for what comes after the evening, and the metric's soft rule with β = 20:

| | no robot on the ramp | one robot | both robots | both, seen without the crossing |
|---|---|---|---|---|
| Ada is at the stop after | 18 s | 18 s | 35 s | 18 s |
| chance to be in time | 1 | 1 | 1/2 | 1 |
| one can choose from | 17 and 17 things | 19 (parcel) and 17 | Ada 13, Ben 19 | 19 and 19 |
| mean powerlessness of both | 0.19727 | 0.19223 | 0.22622 | 0.18719 |
| the metric's level L, in bits | 1.17 | 1.19 | 1.07 | 1.21 |
| probability, with the crossing | 0.260 | 0.337 for each of the two | **0.066** | |
| probability, without it | 0.189 | 0.245 for each of the two | | **0.320** |

(The counts are those at the moment of the choice, one more than at the stop.) So the finest level
turns the most frequent choice into the rarest one. It becomes rarer still for a more decided rule:
less than 0.015 for β = 40.

## 6. Two robots that decide each for itself

So far the two robots chose together. The best is that exactly one of them waits on the ramp. If
each robot decides alone, it needs a forecast of the other one, just as it needs one of the humans:
with which probability will the other robot be on the ramp?

* There is a bound for that forecast, always smaller than one half; here it is 0.129. Below it the
  ramp is the better place, above it the worse one.
* **A robot that takes for granted that the other one keeps the ramp free waits on the ramp.** It is
  right that one robot alone does no harm. If both think so, both do the worst thing. With the soft
  rule and β = 20 each does it with the probability 0.564, both with 0.318, nearly as often as with
  no model of the crossing at all. A perfect model of the street does not help against a wrong model
  of the other robot.
* **For a robot that knows nothing about the other one** (one half) the place beside the ramp is the
  better one.
* **If both forecasts are right**, there is exactly one probability with which each robot waits on
  the ramp, here 0.38; so both are on it with more than 0.14, more than twice as often as robots
  that decide together. For more and more decided robots this probability does not go to 0; each
  robot's goes to the bound. So without a word to each other they will block the ramp now and then,
  however good their models and however decided they are. Robots that decide together stop doing it.

These robots only follow the metric. Several robots that also limit their contribution to harm are
in `notes/proposed-rule.md`, Section 9.7. There, too, a word beforehand helps: if they have arranged
who waits where, all their limits hold at once, whatever each of them expects of the other.

## 7. Where it is in Lean

Files `Trial/Power/RampModel.lean` (the story and the three models), `RampCount.lean` (counts and
values in closed form), `RampOrder.lean` (Section 4), `RampRobots.lean` (Section 6),
`RampNumbers.lean` (Section 5, and the numbers of Section 6); namespace `SafeAgents.Ramp`.

| statement | theorem |
|---|---|
| the three models form a sound hierarchy; its rank comes from three numbers of levels | `tree_sound`, `tree_numbers`, `Hierarchy.LevelNumbers.lawful` |
| when Ada is at the stop | `isLeast_passable`, `arrive_eq` |
| the day alone; the day and the way | `order_one`, `order_two` |
| all three levels: near, far, one robot against none, Ada's parcel against Ben's | `order_near`, `order_far`, `order_some`, `order_unsure` |
| where the levels agree | `value₃_eq_value₂` |
| the soft rule puts the actions into the same order | `softRule_lt` |
| the distances in metres | `corner_near`, `corner_far`, `corner_unsure` |
| the table of Section 5 | `twelve_corner`, `counts_corner`, `meanLow_corner`, `level_corner`, `together_corner`, `metricPi_corner` |
| the bound for the forecast | `aloneLow_lt_iff`, `trustBound_lt` |
| the forecast that is right | `exists_unique_forecast`, `forecast_mem`, `forecast_near` |
| a decided rule for robots that decide together | `tendsto_softRule_zero` |
| the numbers of Section 6 | `alone_corner` |

## 8. What the example shows, and what it does not

It shows that

* a coarse model can recommend exactly the worst action, with no error in what it does describe;
* the harm can sit in seconds and metres and still concern a whole day: the finest level reaches the
  coarsest one through the law that it hands back;
* harm can need two robots, so that neither of them does anything wrong when seen alone;
* a robot needs a model of the other robots, and good models do not replace an arrangement;
* the answer can be the same for all normative parameters, so that nobody has to settle them first.

It does not show that a robot with such a metric is safe, nor which parameters are right. The things
to do in town are ten because that makes the arithmetic short. A real robot has more actions than
two; for example it could leave the ramp when it sees Ada, which would make this example disappear.
