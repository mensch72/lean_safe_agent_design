# An example with three levels: two robots at a kerb ramp

27 December 2026 (ruling 126), Sections 7 and 8 of 28 December. A story with two persons, two robots
and a model with three levels, one of them continuous, for the metric of `hierarchy-metric.md`. It
can be read without the Lean files; every statement is a theorem there unless it is marked otherwise
(Section 9). **The numbers are an example. They settle nothing**, neither about the metric nor about
streets.

Contents: 1. The story. 2. The three levels. 3. What the metric counts. 4. What one, two and three
levels say. 5. The numbers. 6. Two robots that decide each for itself. 7. The same robots with
limits. 8. A year of mornings. 9. Where it is in Lean. 10. What the example shows, and what it does
not.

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
ramp, and spoke of an error in its map of that crossing ([The Pitt News, 21 October
2019](https://pittnews.com/article/151679/news/pitt-pauses-testing-of-starship-robots-due-to-safety-concerns/)).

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
counts one, too. So at the stop each of them can choose from 1 + (1 + 10) + (1 + 3) = 16 things if
the minibus is there and no parcel comes, and Ada from 1 + (1 + 3) = 5 if it has left. If it has
left, Ben is on it or could have been: nothing holds him up.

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

These robots only follow the metric. The next section gives each of them limits as well.

## 7. The same robots with limits

Now each robot has the rule that assists within limits (`notes/proposed-rule.md`). It helps its own
person: today's parcel is worth something, less the later it comes. And it has a limit on its
contribution to one particular harm: that Ada misses the minibus. The limit is soft. The rule takes
an action the more often the higher its score is, and what the action adds to the harm is taken off
the score, times a strength `b`.

Three numbers matter. `W` is what waiting on the ramp brings a robot's person today. `d` is by how
much the chance that Ada misses the minibus rises if both robots wait there; at 12 m it is 1/2. One
robot alone raises it by nothing. Without a limit a robot waits on the ramp with the probability
`1/(1 + e^(−W))`.

**No robot does the harm alone, so everything depends on how a contribution is counted.** For Ada
12 m from the ramp, `W = log 4` and `b = 4 log 4` (chosen to give short numbers):

| what a robot is charged for | each waits on the ramp with | both do with | Ada misses the minibus with | parcels today, on average |
|---|---|---|---|---|
| nothing; or anything, but in a model without the crossing | 0.8 and 0.8 | 0.64 | 0.32 | 1.6 |
| harm that all robots together could not prevent any more | 0.8 and 0.8 | 0.64 | 0.32 | 1.6 |
| harm that its action adds, given what the other one does | 0.5 and 0.5 | 0.25 | 0.125 | 1 |
| not keeping to an arrangement: only Ada's robot may wait there | 0.8 and 0.2 | 0.16 | 0.08 | 1 |

In general, for all parameters:

* **What all could still prevent together holds nobody back**, however strong the limit is. Each
  robot can say that the other one could have kept off the ramp.
* **What an action adds, with a right forecast of the other robot.** Each robot waits on the ramp
  with the probability `1/(1 + e^(−W + b d q))`, where `q` is the probability that the other one
  does. The robots then add at most `e^(W − 1)/b` to the chance that Ada misses the minibus. But two
  equations for two robots can have several solutions. For `b d < 4` there is one, and both robots
  do the same. For strong limits (`b d` at least `2 W` and more than `2 + 2 e^(2 − W)`) there are at
  least three: both hesitate alike, or one waits on the ramp more often and the other one less, this
  way round or the other. Nothing in the rule says which. If each robot expects a different one, the
  forecasts are wrong again.
* **An arrangement** makes one of these behaviours the only one. The robot that may wait on the ramp
  does so as if there were no limit, the other one with the probability `1/(1 + e^(−W + b d))`,
  whatever they expect of each other. Now the robots add at most `d e^(W − b d)`, which falls much
  faster with the strength of the limit than `1/b`.

**Three limits at once.** With such an arrangement each robot can also have a limit on the loss of
long-term power (the level L of Section 5) and one on what an overseer can no longer prevent. When
the robots choose, somebody can still order both off the ramp. Afterwards the harm can be prevented
only as far as Ada is still in time. There is exactly one behaviour that fits. If Ada is near, in
the sense of Section 4, each of the three limits is enough to keep the second robot off the ramp: it
costs power, it costs control, and it adds harm. None of them keeps the first robot off, and the one
on power even speaks for it, because a parcel today is an option more.

**Limits do not replace the model.** Take the crossing out of the model, and even all three limits
together hold nobody back: both robots wait on the ramp at least as often as with no limit at all.
In that model nothing speaks against it. A limit can only stop what the model lets the robot see.

Two remarks, neither of them in Lean. If the robots chose one after the other and the second one saw
what the first one did, no arrangement would be needed: with these numbers both would wait on the
ramp with 0.16 again, and 1.12 parcels would come today **[by hand]**. And the general theorem on
the overseer (`notes/proposed-rule.md`, Section 9.7) does not apply to this example if Ada can miss
the minibus even with a free ramp. Once the minibus has left, nothing can be prevented any more, and
the measure counts that as a loss that no robot has caused **[by hand]**.

## 8. A year of mornings

Section 7 is about one morning. With the arrangement Ada misses the minibus with 0.08, which may
look small. But the robots come every day. With a strength that is always the same, every morning is
like the first one: in a year of 250 working days she misses the minibus on 20 of them, and it is
practically certain that it happens at least once.

**An allowance instead of a strength.** Now each robot has an allowance `A` for this harm, for all
mornings together: by how much it may raise, in all, the chance that Ada misses the minibus. What it
uses up is gone, also on the next day (`notes/proposed-rule.md`, Section 9.9). The strength of its
limit is a constant `K` divided by what is left. A robot pays for the chance with which it waits on
the ramp although it is not its turn, times `d`, and it pays whether or not anything happens. The
table has `A = 0.2` and `K = 0.8·log 4` for each robot, so the first morning is as before.

| Ada misses the minibus on so many mornings, on average | 1 morning | 10 | 250 | 2500 | at all in 250 | parcels today in 250: Ada, Ben |
|---|---|---|---|---|---|---|
| no limit | 0.32 | 3.2 | 80 | 800 | 1 | 200, 200 |
| a limit on what an action adds, with right forecasts | 0.125 | 1.25 | 31 | 312 | 1 | 125, 125 |
| the arrangement "always Ada's robot", constant strength | 0.08 | 0.8 | 20 | 200 | 0.999999999 | 200, 50 |
| the same arrangement, accounts | 0.08 | 0.10 | 0.12 | 0.13 | 0.12 | 200, 0.3 |
| the robots take turns, accounts | 0.08 | 0.19 | 0.24 | 0.25 | 0.22 | 100, 100 |

The rows with a constant strength follow from the theorems below; the digits of the rows with
accounts are computed. For them the theorems give an exact formula and bounds, for every street,
every distance on every morning and every arrangement:

* **The mean number of missed minibuses** is the number that Ada would miss with one robot on the
  ramp anyway, plus `1/(1 + e^(−W))` times what the robots have taken out of their accounts.
* So the robots cost her at most `(A_1 + A_2)/(1 + e^(−W))` in all, **however many mornings there
  are**. If it is always the same robot that may wait on the ramp, only the allowance of the other
  one counts. In the table these bounds are 0.32 and 0.16.
* The same bounds hold for the chance that it happens at all.

*What it costs.* The other robot becomes ever more careful, and soon it waits beside the ramp. With
"always Ada's robot" Ben's parcel then never comes today. That is the price of the arrangement and
not of the account, and it leads to a question that one morning does not raise.

**Whose turn is it?** For one morning the metric has no answer: if Ada is in time with one robot on
the ramp, both have the same lack of long-term power together, whichever parcel comes. This changes
as soon as people look ahead over several mornings, because what a person can do tomorrow multiplies
what he or she can do today. Looking ahead over one more morning turns a count `V` into `5 + 15·V`
with a parcel and `5 + 13·V` without one. The power of Ada and of Ben (level I) and of both together
(level P), in bits:

| mornings ahead | always Ada's robot | the robots take turns | no robot on the ramp |
|---|---|---|---|
| 1 | 2.16 and 2.08; 1.62 | the same | 2.08 and 2.08; 1.58 |
| 2 | 4.13 and 3.95; 3.533 | 4.05 and 4.02; 3.538 | 3.95 and 3.95; 3.45 |
| 10 | 19.75 and 18.75; 18.59 | 19.27 and 19.24; 18.75 | 18.75 and 18.75; 18.25 |
| 250 | 489 and 463; 462.8 | 475.7 and 475.7; 475.2 | 463 and 463; 462.3 |

(All exponents are 2 and nobody discounts; the digits are computed.) The table is about the moment
after the choice. The metric adds the lack of power up over time, over this morning and all later
ones. For both numbers, for `ξ ≥ ζ` and at least two mornings, it is a theorem:

* **Taking turns leaves less lack of power than any fixed arrangement.**
* **The parcel should go to the person who will have less from tomorrow on.** So a fixed arrangement
  does not fit: if it is kept from tomorrow on, it is better today that the *other* robot waits on
  the ramp.
* **An arrangement is best on every morning if and only if the robots take turns.** Best means that
  no joint action of the two robots is better, given that the arrangement is kept from tomorrow on:
  neither the other robot alone, nor no robot, nor both. Which robot begins is left open. (This one
  is for the number that the metric adds up. It also asks that Ada misses the minibus often enough
  if both block the ramp, and that the town is worth the way; both hold at our corner.)

So the robots need no rule about fairness for this. A person with less power counts more, and `ξ`
says by how much. For very small `ξ` it is the other way round, by a little: for two mornings and
`ξ < 0.019·ζ` the fixed arrangement is better [computed, not proved].

*How strongly?* The theorem says which choice is best, but not by how much. It is very little, as
soon as more mornings follow (level L, in bits; exponents, discount rate and evening as in
Section 5; the digits are computed):

| mornings, today included | 1 | 2 | 3 | 4 | 7 or more |
|---|---|---|---|---|---|
| today's best robot against the other one | 0 | 0.0004 | 0.00003 | 0.00002 | less |
| against both robots on the ramp | 0.12 | 0.028 | 0.006 | 0.001 | less |
| chance that a soft choice with `β = 20` blocks the ramp | 0.066 | 0.188 | 0.236 | 0.247 | 0.24 to 0.26 |
| the same with costs in units of the present lack | 0.015 | 0.010 | 0.013 | 0.010 | 0.010 to 0.014 |

The last column of the third row is a theorem (`Street.corner_careless`), and so is the limit 1/4,
for every street on which the lack of power falls faster with each further morning than the discount
(`Street.careless_in_the_end`). So robots that look ahead over four mornings, and choose softly with
a fixed `β`, choose almost at random. The reason is not the ramp. Power counts what one can still
do, so the lack is largest at the very end; the last mornings make up nearly the whole sum, and
today's choice cannot change them. The soft rule of the published note compares *ratios* of such
sums, and the ratio of two large sums that differ by little is close to 1. `weighted-metric.md`,
Section 7.6, has this in general, and other rules side by side. The limits of Section 7 do not have
this problem, since they are about the chance of a harm.

About the fourth row this much is proved. If the robots take turns, blocking the ramp costs at least
two hours of the present lack of power, for any number of later mornings (`Street.corner_hours`).
Here an hour of the present lack is as much lack of power as an hour would bring in which people
could do what they can right before the choice. So the chance in the fourth row is at most
`e^(−2.5) < 0.083`, for any number of mornings (`Street.corner_careful`).

One number is worse with turns: the bound on what the robots may cost Ada, since now both robots use
up their allowances. Somebody who wants the same bound as before gives each robot half of it.

## 9. Where it is in Lean

Files `Trial/Power/RampModel.lean` (the story and the three models), `RampCount.lean` (counts and
values in closed form), `RampOrder.lean` (Section 4), `RampRobots.lean` (Section 6),
`RampNumbers.lean` (Section 5, and the numbers of Section 6), `RampTeam.lean` and `RampLimits.lean`
(Section 7), `RampYear.lean`, `RampTurns.lean`, `RampTurnsLevel.lean`, `RampAhead.lean` and
`RampHours.lean` (Section 8); namespace `SafeAgents.Ramp`. The theorems on plays that follow each
other are in `Trial/Rules/HierSeries.lean`.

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
| the two robots as a team, each with its own rule; what is settled after the choice | `couriers_ok`, `play_sound`, `harmChance_placed`, `assist_before`, `VL_placed`, `unprevented_placed` |
| the rule on three levels comes down to one choice | `obeys_before`, `waits_eq` |
| the three ways to count a contribution | `joined_waits`, `now_waits`, `arranged_waits` |
| one behaviour that fits, or at least three | `now_unique`, `now_several`, `four_is_sharp`, `limits_exactly_one` |
| what the robots add to the chance that Ada misses the minibus | `misses`, `now_misses`, `arranged_misses` |
| three limits at once; near the ramp; without the crossing | `only_waits`, `near_limits`, `blind_limits` |
| the table of Section 7 | `corner_waits`, `corner_misses` |
| many mornings with accounts: the exact number, the bounds, whether it happens at all | `year_count`, `year_le`, `year_fixed`, `year_ever` |
| many mornings with constant strengths | `year_plain`, `corner_plain` |
| the bounds of Section 8 in numbers | `corner_accounts` |
| one morning with more mornings to come; the parcel goes to the person who will have less | `V_placed_on`, `poorer_first` |
| turns against a fixed arrangement | `turns_same`, `turns_better`, `turns_fit`, `fixed_unfit` |
| the same for the lack added up over all mornings; exactly the turns are best | `VL_placed_any`, `poorer_first_all`, `turns_better_all`, `best_iff_turns`, `corner_turns` |
| how strongly the soft rule prefers it, with many mornings to come | `VL_ahead`, `careless`, `careless_in_the_end`, `corner_careless` |
| what it costs in hours to block the ramp, with many mornings to come | `both_ge`, `nowLack_ahead`, `corner_hours`, `corner_careful` |

## 10. What the example shows, and what it does not

It shows that

* a coarse model can recommend exactly the worst action, with no error in what it does describe;
* the harm can sit in seconds and metres and still concern a whole day: the finest level reaches the
  coarsest one through the law that it hands back;
* harm can need two robots, so that neither of them does anything wrong when seen alone;
* a robot needs a model of the other robots, and good models do not replace an arrangement;
* a limit on harm says little until it is said how a contribution is counted, and it stops nothing
  that the model does not see;
* a limit that looks strict on one morning adds up over a year, and an allowance that is carried
  from day to day does not;
* people who look ahead over several days turn "whose parcel?" into a question that the metric
  answers: they take turns;
* the answer can be the same for all normative parameters, so that nobody has to settle them first.

It does not show that a robot with such a metric is safe, nor which parameters are right. The things
to do in town are ten because that makes the arithmetic short. A real robot has more actions than
two; for example it could leave the ramp when it sees Ada, which would make this example disappear.
