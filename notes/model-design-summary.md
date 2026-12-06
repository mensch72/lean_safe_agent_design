# Models, goals, beliefs and metrics of human power: an introduction to the specification

## About this document

This document introduces a design specification to a reader who knows nothing of the project.
It explains what is being specified and why, builds the concepts up one at a time, and follows
one small example throughout. It contains no program code, and it can be read on its own. The
files named in Section 14 are for readers with access to the project's repository; nothing
here depends on them. Where this document simplifies the specification, it says so. Section 15
is a glossary.

**Who decides.** The project is led by one person, called *the user* below. The user's
decisions on the design are recorded as numbered *rulings*, each with the user's own words, in a
review note of the repository; the same note records the user's answers to four questions put
earlier. Section 13.1 states every ruling in one line, so that the marks below can be followed
without the note. Ruling 31 (b) once asked for a short summary of three to four pages; on
6 December 2026 the user superseded it as to length and audience, asking for an introduction
"for someone who has no idea what all this is about". This document is that introduction.

**Marks.** A statement that matters for the design carries a mark in square brackets, usually
one for a paragraph. The marks are:

- **[ruled n]**: the user decided it, in ruling n; **[answer n]**: in the answer to question n;
  **[accepted]**: the user accepted a proposal outside the numbered rulings, on the date given.
- **[plan]**: settled before the specification, in the project plan or in the library as it
  stands (both are explained in Section 1.1).
- **[reading]**: the specification's interpretation of a ruling, to be confirmed by the user.
- **[proposal]**: a choice of the specification that the user has not decided: a design choice,
  an axiom or a candidate metric.
- **[open]**: not yet worked out, or waiting for the user.
- **[proved]**: proved in Lean, in a scratch file outside the library; **[proved on paper]**: a
  proof is written out step by step in the specification; **[checked]**: verified by a second
  route, such as exact computation on many cases; **[one route]**: derived once by hand and not
  checked otherwise.

A *named property* is a property that is stated once, with a name, and assumed explicitly by
each statement that needs it, instead of being imposed on every model. The specification uses
named properties wherever two data might be related but need not be (Section 2, P7).

The specification treats *discrete* models, in which every random step has finitely many
outcomes. The project also foresees models with continuous state spaces; they are not treated
here.

## 1. What this is about

### 1.1 The problem

One proposal for making an AI system safe is that its decisions should preserve, and where
possible increase, the *power* of the people around it: their ability to achieve their goals,
whatever those goals are. The system is not told what people want; it tries to keep them able
to get what they might want. A paper on this proposal (Heitzig and Potham 2026, called *the
paper* below) defines *metrics of human power*: numbers, computed from a model of the world,
that measure how able humans are to attain a wide range of possible goals. An AI system is
called a *robot* here, whatever its body. The paper defines four quantities, each built on the
one before, and a rule of decision on top of them:

1. the *capability* of a human for a goal: the probability that the human reaches the goal by
   pursuing it, in the paper counted less the later it is reached (a candidate metric may or
   may not discount in this way);
2. the *individual power* of a human: the capabilities for all the human's possible goals,
   combined into one number;
3. the *aggregate power*: the individual powers of all humans, combined so that the least
   powerful weigh most;
4. the *long-term power*, written $L$: aggregate power added up along the possible futures;
5. the robot's *policy*: a rule by which the robot chooses its actions so as to keep long-term
   power high.

Section 9 gives the formulas. This project states such metrics in Lean 4, a proof assistant: a
programming language in which definitions and proofs are checked by the computer. The project's
Lean code is called *the library*. Its part on power metrics is the subject here; other parts
treat related topics (assistance games, steerability, later responsibility) and share some of
its types. The aim is not to fix one formula. It is to state *axioms*, properties that a
reasonable metric of power should have, and to prove which formulas satisfy which axioms. The
paper's formulas are one *candidate* among possible others. The same approach applies to the
robot's rule of decision, to properties of models and to rules for updating them (Section 2,
P1).

Before any of this can be written down, one must settle how the things that a metric talks
about are represented: a model of the world; the goals that people may have; beliefs about how
people and other machines behave; several models of the same world at different levels of
detail; and what exactly a metric takes as input. That is the subject of the specification. It
is a design for the user to review. Nothing in it has been applied yet: it will be applied to
the library and to the *project plan*, the repository's document that lays out the work, in
one later pass, called *the batch*, once the basis is right [ruled 14].

### 1.2 The overall picture

- **Reality and modellers.** There is the world, and there are *modellers*: agents that hold
  models of it. A modeller is either *the analyst*, whoever studies the system and proves
  theorems about it, or a robot. Each modeller holds its own models; no model is common to
  several agents. The analyst's most detailed model is taken as reality, and a robot's models
  are part of that robot's state within it [ruled 9, 25].
- **A model is a summary of a part of reality.** Two independent things describe a model: the
  part of reality that it covers (the situations from which it starts, and those at which its
  description stops, called its *exits*), and how coarsely it describes that part (which real
  situations it lumps together, which agents it lumps into groups or leaves to chance, which
  small events it skips) [ruled 13].
- **Hierarchies.** A robot typically holds an almost global but coarse model, and beside it
  narrower models that are ever finer and are updated often. Two models may overlap in part,
  and neither need contain the other [ruled 11, 13].
- **Metrics and decisions.** A metric is computed from one modeller's models; it may read a
  whole hierarchy of them, and the specification writes out the case of a metric that reads
  one model. Each robot decides by its own *decision procedure*, which may combine several
  metrics [ruled 10].

## 2. Principles of the project

The user asked for a few principles to guide the work. Four of the ten below were named by the
user and are ruled (P1, P2, P3, P8); the other six are proposed, each drawn from earlier
rulings, and wait for the user's confirmation [ruled 32]. Later sections refer back to them.

- **P1. Axioms before candidates** (ruled). Desired properties are stated as axioms, and
  candidates are tested against them. The aim is theorems: which candidate satisfies which
  axiom, which axioms together force a particular form, and which cannot hold together. The
  user: "the axiomatic approach applies not only to responsibility, steerability, and power
  metrics, but also to world model properties, model updating rules, decision rules (also for
  CIRL), and so on". So axioms constrain metrics of every kind; properties of world models and
  of families of models; rules by which a modeller updates its models; and decision rules,
  those of assistance games included (CIRL is the library's part on them). A related library
  on responsibility follows the same approach.
- **P2. No commitment to a specific metric unless necessary** (ruled; also ruling 30). Where the
  framework must say how a metric behaves, that is a candidate or an axiom, and is marked so. A
  candidate is adopted only when axioms force it or a use cannot proceed without it, and the
  reason is recorded.
- **P3. Flexible for later extensions** (ruled). Types are as general as the theory needs.
  Special settings, such as the paper's, are named special cases or assumptions, not the
  definition. A choice that a later extension would have to undo is avoided; where a choice is
  made, the point at which an extension would enter is named.
- **P4. Generality stops at vacuity** (proposed; from rulings 29 to 31). A freedom that would
  make every axiom trivially true is restricted, and the restriction is recorded. Section 10.3
  gives the main case.
- **P5. What belongs where** (proposed; from rulings 1, 2, 23, 24, 27). The world model says
  what can happen; the modeller's beliefs say how the others behave; the metric says what is
  valued (goals and how they are combined, discounting, who counts); the decision procedure says
  how to act (when the present is uncertain, under ambiguity, with several metrics). Choices of
  value are explicit parameters or arguments, never hidden in a model.
- **P6. Every model is someone's** (proposed; from rulings 9, 17, 25). The analyst and each
  robot hold their own models; the analyst's finest model is taken as reality.
- **P7. No hidden laws** (proposed; from rulings 15, 19, 25, 26). Relations between data are
  named properties, assumed by the statements that need them. Simplifying assumptions are
  named, together with their limits.
- **P8. Carefully, the basis first** (ruled; also ruling 14). The specification comes before
  the code, and is checked independently, by a second route, before it is relied on. Nothing
  enters the code that does not compile. The work goes in small steps, each recorded.
- **P9. Honest status** (proposed). Every statement is labelled as ruled, a reading, a
  proposal, open, proved or checked, and a reading is never presented as a ruling.
- **P10. Faithful to the sources, explicit about departures** (proposed; from ruling 22). Where
  the framework departs from the paper, it says where and why.

The project plan has design principles of its own, of a more technical kind. Of four of them a
part is overtaken by rulings and will be revised in the batch; the rest of each stands
[recorded with ruling 32]:

- *One mover per move* stands, and so does writing simultaneous choices as hidden information
  (Section 3.5). Overtaken is the default that a correlated choice is made by a chance move that
  draws a recommendation for each player: the belief is a joint law of the believed players,
  read from their information states (ruling 12; Section 5.3).
- *Discounting lives inside the capabilities* stands, in the sense the user gave: a candidate
  capability metric may or may not use some form of discounting. Discounting is part of a
  candidate, never of a model (P2). Overtaken is only how it was to be done, through discount
  weights stored with the model (rulings 1 and 27; Section 7.5).
- *What the believed players know acts inside their capabilities, and the modeller's own uncertainty
  about the present is aggregated outside* (Section 7.3) stands. Overtaken are only the words "AI
  player" and "non-AI player": the line runs between the modeller's own movers and all other players
  (ruling 17; Section 5.1).
- *Every model terminates* stands. Overtaken is that the numbers a metric needs where a model
  stops are annotations of the model: they are held beside the metric (ruling 16; Section 6.3).

## 3. One world model, piece by piece

This section builds one *world model*: the description of how the world can evolve, without
anyone's goals, beliefs about behaviour or values. It builds only on the picture of Section 1.2.

**The running example.** A small house has three rooms: a kitchen, a hall and a garden. Kitchen
and hall are always connected. Between hall and garden there is a door, which is either open or
shut; nobody gets through a shut door. A human, Ann, moves about the house. A robot can open the
door or shut it. The wind may slam the door shut. The robot's coarse model of the whole house,
called $M_0$, looks at the house minute by minute for the next two minutes. A fine model of the
hall alone, $M_1$, comes in Section 6.

### 3.1 States

A *state* is a complete description of a situation at the level of detail of the model. The
states form a set $X$. It need not be finite, but from each state only finitely many things can
happen next [plan].

*Example.* At the start of each minute, a state of $M_0$ says where Ann is, whether the door is
open, and how many minutes are left: (hall, open, 2) means Ann in the hall, the door open, two
minutes left. There are $3 \cdot 2 \cdot 3 = 18$ such states; they are called *round states*
(Section 3.5), which also adds a few states inside a minute.

### 3.2 Movers

What makes the world change is the action of *movers*. There are three kinds [plan, with the
ambiguity agent's moves ruled 18]:

- *Players* choose actions. They are the humans and the robots.
- *Chance* stands for randomness: what it does follows probabilities that are part of the
  model.
- *The ambiguity agent* stands for what the model leaves open and for which the modeller holds
  no probabilities. Its possible moves form a set and carry no probabilities.

The world model says which movers are players, but not which players are humans. That belongs
to the modeller's beliefs (Section 5): a robot may be unsure who is human, and who counts as
human may depend on the state [ruled 12, 17; that it is read from the state is a reading].

*Example.* In $M_0$ the players are Ann and the robot. The wind is chance: in every minute in
which the door is open, it slams the door shut with probability $1/10$ before anyone gets
through. If the modeller held no probability for the wind at all, the wind would be a move of
the ambiguity agent instead.

### 3.3 What each mover can observe

A mover often does not see everything. Each mover therefore has, at each state, an *information
state*: what it can observe there. A mover cannot tell apart two states at which its
information state is the same, so whatever it does may depend only on its information state.
This describes hidden information, and, as Section 3.5 shows, choices made at the same time
[plan].

*Example.* Ann observes the room, the clock, and the door as it is at the start of the minute,
but not what the robot does to the door in the same minute. The robot observes the room, the
door and the clock.

### 3.4 How things happen, step by step

At a state that is not final, three things happen in turn [plan]. (A *law* is a probability
distribution.)

1. The model's *law of the next draw* picks what happens next: the *event type*, which says
   what kind of move comes next and names the one mover who acts, and the state in which that
   mover acts, called the *pre-event state*. The pair is a *draw*.
2. The mover chooses an *action* from its *menu*, the list of actions available to it, which
   depends on the event type and on the mover's information state. Chance has one action only;
   its randomness lies in the next item.
3. The model's *landing law* gives the probabilities of the next state, depending on the draw
   and the action.

All of this, from a state through a draw and an action to the next state, is a *move*. A move
is written $m = (x; e, y, a, x')$: the start state $x$, the event type $e$, the pre-event state
$y$, the action $a$ and the landing state $x'$. A model built in this way is an *event game
form*; it is the core of the library. How the players choose is not part of it (Section 5).

Two features of the draw need a word. They come from *event-driven time*: the model does not
tick at fixed intervals but jumps from one event to the next, where an event is a moment at
which something discrete happens.

- *Why the next mover is drawn at random.* In real time several things may be about to happen,
  say Ann reaching the door and a gust of wind, and which of them comes first is itself a matter
  of chance. The law of the next draw says how likely each is to come first.
- *Why the pre-event state may differ from the present state.* Between two events the world may
  change without anyone choosing: a clock runs on, a ball rolls, a person walks on as planned.
  The pre-event state is the state as it has become when the next event happens.

In simple models neither feature is used: the order of the movers is fixed, and the pre-event
state is the present state. So it is in $M_0$.

### 3.5 Choices made at the same time, events and waypoints

Each move has one mover. When several agents choose at the same time, their choice is written
as a run of *sub-moves*, one for each agent, in which no one sees what the others have chosen;
the last move of the run settles where the run lands. The states in between are bookkeeping and
not situations of the world [plan].

This creates a need. A goal such as "be in the garden" should count as reached only in a real
situation, not in a bookkeeping state, and time should pass once for the run, not once for
each sub-move. So each draw carries a flag that says whether its move *ends an event*. An
*event* is such a run of moves: zero or more sub-moves, then the move with the flag. The state
in which an event ends is a *waypoint* [plan]. Note the two words: an *event type* is the kind
of one move (Section 3.4), while an *event* is a run of moves.

When every event has the same shape (the players choose, one sub-move each, without seeing each
other's choices; then chance moves and ends the event), an event is called a *round*, and the
states at which rounds start and end are the *round states*.

*Example.* A minute of $M_0$ is one round of three moves. First the robot chooses to open the
door, shut it or leave it as it is. Then Ann chooses to stay or to walk into a neighbouring room,
without seeing the robot's choice. Then chance decides about the wind, and ends the minute. The
landing law of the chance move: if Ann walks towards the garden and the door is open after the
robot's choice, Ann arrives with probability $9/10$, and with probability $1/10$ the wind slams
the door first, so that Ann is still in the hall and the door is shut. If the door is shut after
the robot's choice, Ann tries but does not get through. The way back from the garden works
alike.

### 3.6 Time

A model must say how long things take, because a metric may count a goal reached later as worth
less. A candidate metric may or may not discount in this way; the paper's does (Section 7.5).

- **Durations belong to whole moves.** For every move there is a law of how long it takes,
  which may depend on the start state, the event type, the action and where the move ends. The
  reason: in a coarse model an action stands for a whole course of action that runs for a
  while, so its duration may depend on what is done and where it ends. In the finest model an
  action is an instant choice and takes no time itself, so a duration there depends on the
  state and the event type only [ruled 20].
- **One duration for each event.** The move that ends an event carries the duration of the
  whole event; the sub-moves before it take no time [proposal]. This is stated as a named
  property.
- **The kinds of law.** A duration is a fixed whole number of time units; or an exponential
  waiting time (a clock that rings at a constant rate); or such a waiting time conditioned to
  ring before a fixed time; or a finite mixture or sum of these. This is enough to write a race
  of independent clocks, the usual way of modelling events that compete in time [accepted,
  4 December 2026, as the general family; how a law is encoded in pieces is a proposal].
- **Real time and the time unit.** Real time is common to all models. Each model states the
  length $u$ of its time unit in real time [ruled 20].

*Example.* In $M_0$ the chance move that ends a minute takes one time unit, and the unit $u_0$ is
one minute; the robot's and Ann's sub-moves take no time. In the fine model $M_1$ of Section 6
the unit is ten seconds.

### 3.7 How play ends

Every play of a model ends after finitely many moves. To guarantee this, each state has a
*rank*, a natural number, and every move lowers it [plan]. Definitions by working backwards
from the end are then well founded. A state from which nothing can happen is *terminal*. A
terminal state is either a true end of the world or an *exit*: a place where the description
stops although reality goes on. What happens beyond an exit is a *blind spot* of the model
(Section 6.3).

*Example.* In $M_0$ the rank counts the moves still possible: three for each minute left, less
those already made in the current minute. The round states with no minute left are terminal.
They are exits, since the house does not end there.

### 3.8 The weight on states

Each model carries a weight on its states, the *importance measure* $\Psi$: a finite measure
that says how much each region of states matters. It need not sum to one; the counting measure,
the weight 1 on every state, is an example. Every model of every modeller has its own weight,
and nothing requires the weights of two models to agree [ruled 12, 25]. The weight is used for
one purpose: to measure the size of goals that are sequences of regions (Section 4.3).

*Example.* On $M_0$ let $\Psi$ give the weight 1 to each of the 18 round states and 0 to the
states inside a minute. The six round states with Ann in the garden then have the weight
$\Psi(\mathrm{garden}) = 6$, and so have the hall and the kitchen.

### 3.9 The world model in one list, and what it leaves out

A world model consists of: the movers and their kinds; the states; the event types, menus and
information states; the law of the next draw; the landing law; the flags that mark the ends of
events; the rank; the law of the duration of every move; the time unit in real time; and the
weight $\Psi$ [plan, with the time data ruled 20 and the weight ruled 25].

As important is what a world model leaves out: discount weights, the behaviour of the players
at the model's own decision points, goals, the present state, the numbers a metric needs where
the model is silent, the law by which a finer model is entered, and the unit of size of goals.
Each of these belongs to a modeller's beliefs or to a metric. Section 8 says why, once these
have been introduced.

### 3.10 The first domain

The paper's equations are stated for a simple class of models, called the *first domain*
[ruled 12, 28]. A model of the first domain runs in rounds in which the robot and the humans
choose at the same time, and then chance moves; every round takes one time unit. Its goals are
sets of round states, each of size 1 (sizes of goals come in Section 4). The same humans count
at every state. Play simply ends at the terminal states: the model has no exits. Section 9.1
returns to it.

## 4. Goals

This section builds on the world model of Section 3. It says what a goal of a human is and how
large a goal is. Who believes what about the humans' goals is the subject of Section 5.

### 4.1 What a goal is

Power is the ability to reach many possible goals. A metric therefore needs, for each human, a
*goal set*: a collection of possible goals, together with what each goal means in the model.
Four kinds of goal are foreseen, under one common type shared by several parts of the library
[ruled 8, 21]:

- a *state-set goal*: reach some state of a given set, the *target*;
- a *sequence goal*: pass through given regions of states at successive waypoints;
- a *prevention goal*: keep something from happening; it is used by the part of the library on
  steerability and is not designed yet;
- a *utility goal*, given by a utility function, a numerical score of outcomes. It is used in
  *assistance games*, models in which a robot helps a human whose utility function the robot
  does not know, and not by the power metrics. Its prior probability belongs to that part of the
  library, and a human's own discounting is part of the utility goal itself.

A goal has a *label*, a name, which does not depend on the states of a model; each model gives
the label its meaning. So one label can be a goal in several models of one modeller [plan].

A state-set goal counts as reached at the first waypoint in its target, or at once if the
present state lies in it. Arriving in the target by a sub-move, in the middle of an event, does
not count (Section 3.5). This is the plan's convention; by ruling 30 it is a choice of each
candidate metric, not a law of the framework [plan; ruled 30].

*Example.* Ann's state-set goals in $M_0$ are "be in the kitchen", "be in the hall" and "be in
the garden"; their targets are the round states with Ann in that room.

### 4.2 The size of a goal

A metric that aggregates over goals must say how much each goal counts. Goals of the state-set
and sequence kinds therefore carry a *volume*, a positive number. A volume is not a
probability: the metric integrates over goals with their volumes, it does not average over a
distribution of goals. A large volume does not mean that the goal is likely; it means
that the goal stands for much. Volumes add up when goals are merged: the goal "be in the kitchen
or the hall" stands for as much as the two goals together [ruled 3, 21; answer 2].

The volume of a state-set goal is given with the goal set, as part of it [answer 1]. In the
first domain every goal has the volume 1 [ruled 12]. Sequence goals get their volumes from the
weight $\Psi$, as follows.

### 4.3 Sequence goals and the yardstick

A sequence goal is a list of *cells*, regions of states, $(c_1, \dots, c_n)$. It is reached if
the next $n$ waypoints lie in $c_1, \dots, c_n$ in this order [plan]. If a waypoint falls
outside the next cell, the goal is lost.

The *trajectory goal set* of a model contains every finite list of cells that have positive
weight. The volume of a list is computed from the weight $\Psi$ of Section 3.8:

$$
\mu(c_1, \dots, c_n) = \prod_{i=1}^{n} \frac{\Psi(c_i)}{p_0} ,
$$

where $p_0 > 0$ is the *yardstick*: a cell of weight $p_0$ counts as one unit. The empty list has
the volume 1 [answer 2]. One way to see the product: if $\Psi$ counts the fine situations that a
cell lumps together, a list of cells stands for all the fine courses of events through those cells,
and a cell of twice the weight doubles their number at its step. Only the ratio $\Psi/p_0$ matters,
so multiplying $\Psi$ and $p_0$ by the same positive number changes nothing [proved].

The cells and $p_0$ belong to the goal set, which is part of the modeller's beliefs, while
$\Psi$ belongs to the world model [answer 2]. That the cells form a partition, so that every
state lies in exactly one cell, is not required; a statement that needs it says so [proposal].
The choice of the cells matters: with coarser cells, the aggregate over goals of Section 9.3
comes out differently [checked]. So the division into cells is part of the goal set.

The trajectory goal set has infinitely many goals, so a metric that adds up over them faces an
infinite sum. With finitely many cells it has only finitely many terms that are not zero, if
the numbers supplied at the model's exits (Section 6.3) are 0: play ends after finitely many
moves, so a longer list than the events left cannot be completed, and a goal with capability 0
contributes nothing in the paper's candidate (Section 9.3, with its exponent $\zeta > 0$).

*Example.* Take the rooms as cells and $p_0 = 6$. With the weight of Section 3.8 every room has
$\Psi = 6$, so every cell counts as one unit and every list of rooms has the volume 1. The goal
(hall, garden) means: after the next minute Ann is in the hall, after the one after it in the
garden. The goal (kitchen, garden) cannot be reached, since kitchen and garden are not adjacent.

### 4.4 Capability at most volume

For a goal of volume 1 a capability, being a discounted probability, is at most 1. The
counterpart for goals of any volume is *Assumption A*, a named property: no goal is reached
with a capability above its volume [answer 2]. For a state-set goal it is asked at the states
outside the target, since inside the target the capability is 1 by definition.

For sequence goals it follows from a condition on the finest model, the *landing bound*: from
every waypoint, whatever the players do, the probability $q(x' \mid x)$ that the next waypoint
is the single state $x'$ is at most $\Psi(\lbrace x' \rbrace)/p_0$. In words: no single next
situation is more certain than its weight, counted in yardsticks. Under this bound, with the
numbers at the exits set to 0, discount weights at most 1 and Assumption T of Section 5.2,
every sequence has a capability of at most its volume [checked].

### 4.5 Aims

To say what someone does while pursuing a sequence goal, one needs to know which cell is the
current target. The cells of a sequence goal are therefore its *aims*, in order; a state-set
goal has one aim, its target [proposal, after ruling 19]. Section 5 attaches beliefs about
behaviour to aims, not to whole goals.

## 5. The modeller's beliefs about behaviour

This section builds on Sections 3 and 4. A world model says what each player *can* do. A metric
of power also needs to know what the players *will* do: whether Ann can reach the garden
depends on what Ann does, and on what everybody else does meanwhile. This section says which
behaviour is open and which is believed, and how the beliefs are stored.

### 5.1 Open and believed behaviour

The user ruled that "a robot models other robots the same ways it models humans" [ruled 17].
The specification reads this as drawing the line between the modeller's own movers and
everybody else [reading of ruling 17]:

- The behaviour of the modeller's **own movers** is open. It is written $\pi_r$ (r for robot):
  a *policy*, that is a rule giving, for each information state, a law of the action. It is
  called the *open policy*, and it is an argument of every metric, because the point of a
  metric is to compare the robot's possible policies. For the analyst, the own movers are those
  whose policies the analyst varies; in the first domain, the one robot [plan].
- The behaviour of all other players, humans and other robots alike, is **believed**. These
  players are the *believed players*. Chance and the ambiguity agent are not players and are
  not believed: chance is in the world model, and how ambiguity is resolved is a rule of each
  metric (Section 7.4).

### 5.2 The record

Beside each world model, the modeller holds a *record* of its beliefs about the other players
[ruled 9, 12, 17, 22, 25]:

1. which movers are its own;
2. the *relevant humans*, those whose power counts, as a function of the state: who is a
   human, and who is present, may change;
3. for each human, a goal set (Section 4);
4. for each human $h$ and each aim $a$ of each goal of $h$, a believed behaviour
   $\pi_H(a)$ of all believed players together while $h$ aims at $a$;
5. one believed behaviour $\pi^0_H$ of all believed players that is not conditioned on any
   goal.

The letter $H$, for humans, follows the paper, although the believed players may include other
robots. That there is one record for each model of a modeller is a reading of rulings 9 and 25.

**Behaviour given an aim.** $\pi_H(a)$ covers the behaviour of $h$ itself and of all other
believed players. They may react to what $h$ aims at, as in the analysis of adversarial
situations [ruled 4]. For an aim that $h$ does not in fact have, $\pi_H(a)$ is a belief about
what would happen if $h$ had it. For a sequence goal the believed behaviour is given aim by aim:
while the next target of $h$ is $c_1$, the behaviour does not depend on the targets after
$c_1$. This is *Assumption T*, "one target at a time". The user calls it "a very convenient but
not perfectly realistic assumption", "justified by the extreme simplification it allows"
[ruled 19]; every statement that rests on it names it.

**Behaviour without a goal.** $\pi^0_H$ is what the modeller expects the believed players to do
when it does not ask what any one human wants. It generates the courses of events along which
power is added up over time (Section 9.5) [ruled 22].

**No required relation between the two.** The record asks no relation between the behaviours
$\pi_H(a)$ and $\pi^0_H$ [ruled 26]. For example, $\pi^0_H$ need not be an average of the
$\pi_H(a)$ over goals: averaging is one way of obtaining them, not part of any definition. A
relation that a statement needs is a named property (Section 5.4).

*Example.* In the robot's model $M_0$ the own mover is the robot, and Ann is the one believed
player and the one relevant human, at every state. Ann's goals are those of Section 4. Say the
robot believes:

- $\pi_H(\mathrm{garden})$, Ann aiming at the garden: Ann walks towards the garden every minute,
  from the kitchen into the hall and from the hall through the door (through a shut door Ann
  tries but does not get through);
- $\pi_H(\mathrm{kitchen})$ and $\pi_H(\mathrm{hall})$ likewise, towards the kitchen and the hall;
- $\pi^0_H$, Ann without a goal in view: each minute Ann stays with probability $1/2$, and
  otherwise walks towards one of the neighbouring rooms, each equally likely; the garden counts
  as neighbouring the hall even when the door is shut, and then Ann does not get through.

These numbers are beliefs of the robot, not facts about Ann, and another modeller may hold
others.

### 5.3 Choices made together

When several believed players choose in the same event, the belief is one law of their *joint*
action, given the tuple of their information states, and it may be correlated [ruled 12,
answer 3; that it reads only the believed players' information states is a reading]. The
reason: a coarse model may not resolve how the agents coordinate (a glance, a word), and then
their choices are correlated in the model. Only in the analyst's finest model, which is taken
as reality, must choices be uncorrelated.

*Example.* A guest, Ben, joins Ann in the hall. Each chooses to stay in the hall or to go to the
kitchen. The robot believes that they move together: both go or both stay, each with
probability $1/2$. Each of them goes half of the time, but the joint law is not the product of
the two halves, which would give each of the four combinations the probability $1/4$.

**How hidden sub-moves carry a correlated law.** Section 3.5 writes a simultaneous choice as
sub-moves one after another, say first Ann's, then Ben's, neither seeing the other's choice. A
correlated law then needs the law of Ben's sub-move to depend on Ann's. The specification
proposes that each player's information state records the player's own sub-move in the current
event, and nobody else's. The believed law of Ben's sub-move reads the tuple of information
states, so it can be the *conditional* law given Ann's information state, which now records
Ann's sub-move: if Ann went, Ben goes; if Ann stayed, Ben stays. Ben sees nothing of Ann's
choice; only the belief reads the record. Ann chose before Ann's own sub-move was recorded, so
no player learns anything that it could use [proposal; question 3 of Section 13.4].

The alternative is one joint draw for the whole round by a single mover that stands for Ann and
Ben together. It needs no record, but it makes the pair one player, and a player that stands
for several people is a blind spot for the power of each of them (Section 6.3).

### 5.4 Named assumptions, and the paper's setting

Since nothing relates the believed behaviours, statements that need a relation name it
[ruled 26; the properties are proposals]. In these properties, *the others* of a human $h$ are
all movers except $h$: the other humans and robots, the modeller's own movers, chance and the
ambiguity agent.

- *The others ignore the aim*: the law of what the others do in an event, taken by itself (the
  marginal law of their part), is the same under every aim of $h$.
- *The others act as without a goal*: that law is the one under $\pi^0_H$; this implies the
  first property.
- *Uncorrelated*: at each draw, a player's choice depends only on its own information state.

The paper's formula for the capability of a goal of $h$ combines a policy of $h$ for that goal
with one policy of the others that does not depend on it. In the framework, the paper's setting
is the special case in which the believed behaviour is uncorrelated and the others ignore the
aim, for the goals of every human who is relevant somewhere [ruled 22; "uncorrelated" and the
exact form are the specification's]. Ignoring the aim alone is not enough [one route]:

*Example.* Let Ann's goal be "Ann and Ben both in the kitchen", with Ann and Ben in the hall.
Under this aim the robot believes, as in Section 5.3, that both go or both stay, each with
probability $1/2$. Under another aim of Ann it believes the opposite: one goes and one stays,
each way with probability $1/2$. Ben goes to the kitchen half of the time under both aims, so
the others ignore the aim. Yet the goal is reached in the coming minute with probability $1/2$
under the joint law, and with probability $1/4$ under the product of the two marginal laws,
which is what the paper's formula would compute.

### 5.5 Using a model with beliefs

A believed behaviour must be *legal*: it puts probability only on actions in the menu, and adds
up to one wherever the model asks the players to choose. A model is then *closed*, made into a
random process, by letting the own movers follow $\pi_r$ and the believed players follow
$\pi_H(a)$ or $\pi^0_H$, as the metric requires [proposal].

## 6. Several models of one modeller

This section builds on Sections 3 to 5, which concern one model with its record. A modeller
usually holds several [ruled 10, 11].

### 6.1 Coarse and fine, wide and narrow

A robot cannot afford one detailed model of everything. It holds an almost global but coarse
model, and beside it narrower models that are ever finer and are updated often [ruled 11]. No
model is assumed to cover everything, and two models may overlap in part without either
containing the other [ruled 13; that no model covers everything is a reading of ruling 11].

*Example.* Beside $M_0$, the robot holds $M_1$, "the hall, ten seconds at a time". In $M_1$
the hall has three positions, $h_1$ at the kitchen end, $h_2$ in the middle and $h_3$ at the
garden door; the time unit $u_1$ is ten seconds, and a step takes one or two units. $M_1$
describes in detail one round of $M_0$: a minute in which Ann starts in the hall and walks
towards the garden. It ends when Ann leaves the hall, into the garden or the kitchen, or when
the minute is over. These are its exits.

### 6.2 Links

How two models fit together is described by a *link* between them. Links are designed at a
later stage of the plan [open]; the specification only shows that one shape covers all the
cases met so far [proposal]. A link says:

- which states of the two models can describe the same situation (the *correspondence*);
- at which exits of one model the other takes over, and where: for an exit that belongs to one
  state of the other model, the *exit map* $\varphi$;
- where the finer model starts when the coarser one reaches a state, or chooses an action, that
  the finer one describes: the *entry law*. It belongs to the link, not to either model
  [ruled 24].

The entry law may depend only on what the coarse model records: its state and, where the fine
model describes an action, that action. Putting the finer model in the place of the coarse step
it describes, so that one model results, is called *splicing* it in.

*Example.* The exit map of $M_1$ sends "Ann passes the garden door" to the round state of $M_0$ with
Ann in the garden, the door as it is then, and one minute fewer left; "Ann enters the kitchen" and
"the minute is over" go to the corresponding round states with Ann in the kitchen or the hall. The
entry law says where in the hall Ann is when the minute starts. A round state of $M_0$ does not
record where Ann came from, so the entry law cannot use it; say it puts Ann at $h_1$, $h_2$ and
$h_3$ with the probabilities $1/4$, $1/2$ and $1/4$.

### 6.3 Blind spots

Every model is silent somewhere. Its *blind spots* are [ruled 16, 18]:

- what happens beyond its exits;
- what happens inside the steps that it skips;
- what happens inside a player that stands for several people;
- the power of people whom the model leaves to chance.

A metric needs numbers there, for example the capability of a goal from an exit onwards, or the
power of each member of a group. These numbers come from a finer model of the same modeller
where it has one, and otherwise from the modeller's own estimate, possibly only a lower and an
upper value. They are held next to the metric, not in any model [ruled 16]. Which numbers a
metric needs there, and how it uses them, is part of each candidate metric (Section 10.6)
[ruled 30].

*Example.* The exits of $M_0$, the round states with no minute left, are blind spots: what Ann
can still reach after the two minutes is not in $M_0$. So is the inside of each minute, which
$M_1$ describes for one case. If the house had a crowd of visitors modelled as one player, the
power of each visitor would be a blind spot too.

### 6.4 When two models disagree

Two models of one modeller that describe a common part of reality are separate beliefs. Nothing
requires them to agree, and a metric that reads both says which one it uses where [ruled 15].
To compare them, one needs the *summary* of the fine model: what it says in the coarse model's
terms, for example the probabilities with which, started where the entry law says, it ends in
each coarse state. Two named special cases may be required later [ruled 15]:

- *consistent*: the coarse description of the common part is exactly the summary of the fine
  one;
- *contained*: the coarse description is a set of possibilities, the moves of the ambiguity
  agent, and the summary of the fine one is one of them.

Neither is fixed design: like other properties of models and families of models, they are
candidates for axioms, to be required where theorems show that they are needed (P1).

The user ruled this for the descriptions of the world and for the weights on the states
[ruled 15, 25]. That the same holds of everything else that two models both have (durations,
goal sets, relevant humans, believed behaviour, beliefs about the present) is a reading, and so
is this form of consistency for goal sets: the volumes of the fine goals that merge into one
coarse goal add up to its volume.

*Example.* In $M_0$ Ann, heading through the open door, reaches the garden with probability
$9/10$ and stays in the hall with $1/10$. Suppose that $M_1$, with the same beliefs about Ann
and the same choice of the robot, gives $0.88$ for the garden, $0.10$ for the hall and $0.02$
for the kitchen (Ann turns back for something forgotten). The two models are then not
consistent, and both are allowed. They would be contained if $M_0$ held a set of possible
landing laws that includes the one from $M_1$.

Section 11 reports what has been worked out about computing with several models at once; it
needs the method of Section 10.

## 7. Metrics in general

This section builds on Sections 3 to 6. It says what a metric is and what it needs, before
Section 9 gives the particular metrics of the paper.

### 7.1 What a metric is

A *metric* assigns numbers to the states of a model: for example, how able a human is, at a
given state, to reach a given goal, or how much power all humans have together from that state
on. It takes a number of arguments, listed in Section 7.2; once they are given, a metric is a
function of the state [ruled 23]. A metric is defined for one modeller's models and may read
several of them; the specification writes out the case of one model [ruled 10].

### 7.2 What an evaluation takes

To evaluate a metric at a state of one model one needs [proposal, following rulings 12, 16, 20,
27 and 30]:

1. the model: the world model and the modeller's record;
2. the open policy $\pi_r$ of the modeller's own movers;
3. the metric's parameters, among them its rule for discounting, if it discounts (Section 7.5);
4. the numbers at the blind spots of the model, in the form that the metric fixes
   (Section 10.6);
5. for metrics that add up over humans, whose power counts, as a function of the state; by
   default the record's relevant humans.

Two things are deliberately not arguments common to all metrics: the belief about the present
state (Section 7.3) and the treatment of ambiguity (Section 7.4).

### 7.3 Not knowing the present state

A robot often does not know exactly which state is the present one. Its *belief* about the
present state is a law on the states of one of its models, one belief for each model. It is a
separate item of the robot's state, beside its models; a metric stays a function of the state,
and what to do when the state is not known is a rule of the robot's decision procedure
[ruled 23]. Such rules, like metrics, are candidates to be constrained by axioms (P1).

For some quantities the value at a belief $b$ is forced, namely for those that are linear in
the law of the start state. For a capability it is the mean over $b$. For the paper's long-term
power $L$ (Section 9.5), which is $-\log_2$ of a mean, it is

$$
L(b) = -\log_2 \sum_{s} b(s) 2^{-L(s)} ,
$$

which is not the mean of $L$ [reading of ruling 23; a consequence for the paper's candidate].
For individual and aggregate power, which are not linear in this way, no value at a belief
follows; what is done is the decision procedure's rule, and what such a rule needs is not
designed [open].

Two named properties may be required [reading of ruling 23]: the belief lies within one
information state of the robot, so that the model does not let the robot see more than it knows
now; and the beliefs of one robot in two of its models are consistent, the coarse one being the
image of the fine one.

*Example.* The robot has just been switched on and does not know whether Ann is in the kitchen
or the hall; its belief gives each probability $1/2$. Ann's capability at this belief is the
mean of the two capabilities. In $M_0$ the robot sees Ann's room at every state, so this belief
does not lie within one information state: averaging over it treats the robot as knowing the
room already at its first choice. That is an approximation, and named as one.

### 7.4 Ambiguity

Where a model holds only a set of possibilities, the moves of the ambiguity agent, a metric
needs a rule: the worst case, the best case, both as a bracket, a given resolution, or another.
No rule is fixed, and which rule each power metric uses stays open by decision [ruled 24]. The
user: "some metrics/policies do it differently than others". That no rule is common to all
metrics, each metric and each policy stating its own, is a reading.

*Example.* If the robot held no probability for the wind, the slam would be a move of the
ambiguity agent. Under the worst case the door always slams and Ann never gets through it;
under the best case it never does; a bracket keeps both values.

### 7.5 Discounting

A candidate metric may or may not discount, that is count a value reached later as worth less.
The paper's candidate does, with a factor $\gamma_h$ in the capability and a factor $\gamma_r$
in long-term power (Section 9). Where a metric discounts, the discounting lives in the metric
only, never in a model [ruled 1, 2, 7, 27]. A discounting metric has a *discount rate* $\omega$
per unit of real time, and the weight that it gives to a move is computed from the move's law of
duration $D$. The standard weight is

$$
\mathbb{E} \left[ e^{-\omega D} \right] ,
$$

the expected factor by which a value one move ahead counts less [proposal; a candidate's
choice]. In a model with the time unit $u$, a move of one unit has the factor
$\gamma = e^{-\omega u}$.

- **The same rule in all models of a modeller.** The rate is per unit of real time, so it serves
  all models of the modeller; the factor of a model is derived from it and is not a separate
  choice. As ruling 20 puts it, "a metric is not free to discount differently in different
  models of one robot" [ruled 20].
- **Rates may depend on the human and the state.** The paper's candidate has two rates, one for
  the robot and one for all humans alike; other candidates may give each human its own rate, or
  a rate that depends on the state. The user: "this should stay flexible" [ruled 27]. How a rate
  that depends on the state, read at a coarse state, relates to the rates at the finer states
  that it summarises is a consistency requirement to be stated later [reading].
- **Without exponentials.** The library computes exactly, over a general ordered field of numbers
  such as the rational numbers, which has no exponential function. There the factors are supplied
  with the metric and tied: if $a$ units of one model last as long as $b$ units of another, then
  $\gamma_1^a = \gamma_2^b$ [proposal].

*Example.* Let Ann's rate be such that $\gamma_0 = 0.9$ per minute in $M_0$. In $M_1$, with
ten-second units, the factor is $\gamma_1 = 0.9^{1/6} \approx 0.983$, so that
$\gamma_1^6 = \gamma_0$.

## 8. What a world model does not contain, and why

Section 3.9 listed what a world model leaves out. With the concepts of Sections 4 to 7 in
place, here is why. The items share one idea, principle P5: a world model says what can happen,
and holds nothing that belongs to a way of valuing outcomes, to a belief about how the players
choose, or to the moment at which a metric is evaluated. The same world model can then serve
many metrics and many beliefs.

- **No discounting.** Whether a goal reached later counts less, and by how much, is the
  metric's business; a candidate may also not discount at all. Discount weights, factors and
  rates are not data of a world model [ruled 1, 2, 7, 27]. The world model holds durations, from
  which a discounting metric computes its own weights (Section 7.5). The library as it stands
  stores a weight for each discount rate in the model, because it has no exponential function
  to compute one from a duration; that is to be undone in the batch.
- **No behaviour at the model's own decision points.** How the players choose is the modeller's
  belief or the open policy (Section 5), not part of the world [ruled 4, 7]. A coarse model
  cannot avoid some assumed behaviour, however [ruled 18]:
  - whatever agents do inside the steps that the model skips, and whatever agents do that the
    model leaves to chance, is folded into its chance laws and its durations, or, where no
    probabilities are believed, into the ambiguity agent's set of possibilities;
  - an action of a coarse model stands for a course of action on a finer level, a rule for the
    stretch of time that the coarse step covers, which may use what is learnt during the step;
  - if what a human does inside a skipped stretch depends on the human's goal, that dependence
    must appear as a choice of a coarse action. Otherwise the world model would differ from goal
    to goal.
- **No goals and no beliefs about who is human.** These are the modeller's beliefs, held beside
  the world model (Sections 4 and 5).
- **No present state.** A world model says how the world can evolve from any state, not which
  state is the present one. The modeller's belief about the present state is a separate item of
  its state (Section 7.3) [ruled 23].
- **No numbers for blind spots.** They depend on the metric's parameters, so they are inputs of
  an evaluation, held beside the metric (Sections 6.3 and 10.6) [ruled 16].
- **No entry law.** The law of where a finer model is entered belongs to the link between the
  two models (Section 6.2) [ruled 24].
- **No yardstick for goals.** The constant $p_0$ belongs to the goal set (Section 4.3)
  [answer 2].

*Example.* In $M_0$ the probability $9/10$ that Ann gets through the open door summarises how
Ann walks to the door and how fast the wind is: behaviour and physics inside the minute that
$M_0$ skips. That is allowed by ruling 18. What $M_0$ may not contain is a probability for
Ann's choice at the start of the minute: whether Ann heads for the garden is the modeller's
belief (Section 5), and the robot's choice is open.

## 9. The power metrics of the paper

This section builds on Section 7. It gives the candidate metrics that the user wants examined
first: equations (1) to (5) of the paper, with the paper's behaviour of the humans replaced by
the believed behaviours of Section 5 [ruled 22]. They are stated for the first domain.

### 9.1 The first domain, again

The first domain was defined in Section 3.10. The paper's own setting is a part of it: in addition
the believed behaviour is uncorrelated and the others ignore the aim (Section 5.4) [ruled 22;
"uncorrelated" added by the specification].

*Example.* $M_0$, with real time measured in minutes and with the state-set goals of
Section 4.1, is a model of the first domain once its round states with no minute left are read
as the end of play. Nothing is counted beyond them: continuation values there are 0, so a
capability is 1 at such a state if it lies in the target and 0 otherwise. Section 10 returns to
what is lost by this. With the sequence goals of Section 4.3, $M_0$ lies outside the first
domain, whose goals are sets of round states.

### 9.2 Equation (1): the capability of a goal

*In words.* The capability $C_h^{g}(s)$ of the human $h$ for the goal $g$ at the state $s$ is
the discounted probability that $g$ is reached, if $h$ pursues $g$ and everybody behaves as
believed: it is 1 if $s$ lies in $g$, 0 at a terminal state outside $g$, and otherwise the
factor $\gamma_h$ times its expected value one round later:

$$
C_h^{g}(s) = \mathbf{1}(s \in g)
  + \mathbf{1}(s \notin g \cup S^{\top}) \gamma_h \mathbb{E} \left[ C_h^{g}(s') \right] .
$$

Here $\mathbf{1}$ is 1 if the condition holds and 0 otherwise, $S^{\top}$ is the set of terminal
states, and $s'$ is the round state after the next round, drawn with the robot following
$\pi_r$, the believed players following $\pi_H(g)$, and chance.

The value 1 in the target says that the goal counts as reached at the first round state in it,
including the present state. In the first domain every round ends at a waypoint, so this agrees
with the rule of Section 4.1 that goals count only at waypoints; Section 9.8 says what changes
when a target can be entered in the middle of an event. Both are conventions of the candidate,
not of the framework [ruled 30].

*Example.* Take $\gamma_h = 0.9$ and Ann in the hall with the door open and two minutes left,
pursuing the garden. Compare three policies of the robot.

- It leaves the door as it is. Ann gets through with probability $9/10$; otherwise the door is
  shut and stays shut: $C = 0.9 \cdot (0.9 \cdot 1 + 0.1 \cdot 0) = 0.81$.
- It opens the door whenever it is shut. After a slam Ann has a second chance, with the value
  $0.9 \cdot 0.9 = 0.81$ one minute later: $C = 0.9 \cdot (0.9 + 0.1 \cdot 0.81) = 0.8829$.
- It shuts the door: $C = 0$.

### 9.3 Equation (2): individual power

*In words.* The individual power $I_h(s)$ of $h$ adds up the capabilities of all goals of $h$,
each raised to the power $\zeta$, and takes the logarithm to base 2. With $\zeta > 1$ a goal
reached reliably counts for more than several goals reached with small probability:

$$
I_h(s) = \log_2 \sum_{g} C_h^{g}(s)^{\zeta} .
$$

For goals with volumes $\mu(g)$ the sum becomes an integral over the goal set with the volumes,
in which a goal contributes $\mu(g)^{1-\zeta} C_h^{g}(s)^{\zeta}$, that is $\mu(g)$ times
$(C_h^{g}(s)/\mu(g))^{\zeta}$ [answer 2; the paper's candidate's form]. The motive: if a goal
of volume $\mu$ is merged from parts whose capabilities are in proportion to their volumes,
the merged goal contributes exactly what the parts contribute together, so the result does not
depend on how finely such goals are divided [checked]. With volume 1 for every goal this is the
sum above.

*Example.* With $\zeta = 2$ and Ann's three goals "kitchen", "hall" and "garden": Ann is in the
hall, so $C = 1$ for the hall; the kitchen is reached in the first minute, $C = 0.9$. If the
robot reopens the door, $I = \log_2 (1 + 0.81 + 0.8829^2) \approx 1.373$; if it leaves the door,
$I \approx 1.302$; if it shuts it, $I = \log_2 1.81 \approx 0.856$.

### 9.4 Equation (3): aggregate power at one state

*In words.* The aggregate power $P(s)$ combines the individual powers of the humans whose power
counts, so that the least powerful weigh most; the parameter $\xi > 0$ sets how strongly:

$$
P(s) = -\log_2 \sum_{h} 2^{-\xi I_h(s)} .
$$

With one human, $P = \xi I$.

### 9.5 Equation (4): long-term power

*In words.* Along a course of future states $s_t, s_{t+1}, \dots$, each state contributes
$2^{-\eta P}$, a measure of powerlessness, discounted by the robot's factor $\gamma_r$ per
round. The sum is raised to the power $\rho$, averaged over the possible courses, and turned
back by $-\log_2$:

$$
L(s_t) = -\log_2 \mathbb{E} \left[
  \left( \sum_{u \ge t} \gamma_r^{u-t} 2^{-\eta P(s_u)} \right)^{\rho} \right] .
$$

The courses of states are drawn with the robot following $\pi_r$, the believed players
following $\pi^0_H$, the behaviour without a goal, and chance. The parameter $\eta$ expresses
aversion to inequality of power over time, and $\rho$ aversion to uncertainty. The paper calls
$-\log_2$ of the sum along one course the *trajectory-specific power*.

### 9.6 Equation (5): the robot's policy

*In words.* The robot chooses each action $a$ with a probability that grows with the long-term
power to be expected after it, measured by $Q_r(s, a) = -\log_2 \mathbb{E} [ 2^{-L(s')} ]$; the
larger $\beta_r$, the more sharply. Equivalently $\pi_r(s)(a) \propto 2^{\beta_r Q_r(s, a)}$:

$$
\pi_r(s)(a) \propto \left( \mathbb{E} \left[ 2^{-L(s')} \right] \right)^{-\beta_r} ,
$$

where $s'$ is the state after the round in which the robot takes $a$, with the believed players
following $\pi^0_H$. This is a rule of decision, not a metric, and like the metrics it is one
candidate, to be constrained by axioms (P1).

**The circle that is not one.** A metric takes $\pi_r$ as an argument (Section 7.2), and
equation (4) uses it; yet (5) defines $\pi_r$ from $L$. There is no circle: (5) gives $\pi_r$ at
a state $s$ from $L$ at the states that follow $s$, and those values depend on $\pi_r$ only at
later states, of lower rank. So both are computed backwards along the rank. At a terminal state
$L$ is known. At any other state, once $L$ is known at every state that can follow, (5) gives
$\pi_r$ there, and (4) then gives $L$ there.

### 9.7 The parameters

The metrics have the parameters $\gamma_h$ and $\gamma_r$ (in general two discount rates),
$\zeta$, $\xi$, $\eta$ and $\rho$; the decision rule has $\beta_r$. None of them is a datum of a
model. The paper takes $\gamma_h$ and $\gamma_r$ strictly between 0 and 1, $\zeta > 1$ (and
argues for $\zeta = 2$), and $\xi, \eta, \rho, \beta_r > 0$. The paper also uses the limit of an
infinite $\beta_r$, in which the robot takes an action of the largest $Q_r$; only there can
several actions tie, and the decision rule then needs a *tie rule*, by default the uniform law
on the best actions [ruled 2, 27 for the rates; the rest as in the plan].

### 9.8 Beyond the first domain

For general models the specification writes only (1) and (2) [proposal]. The capability takes
the following form. Let $w(m)$ be the discount weight of the move $m = (x; e, y, a, x')$
(Section 7.5), and let $\mathrm{hit}(m) = 1$ if $m$ ends an event and lands in the target, and 0
otherwise. Write $B(x)$ for the *value below the target*: the value of the goal at $x$ if
arriving at $x$ itself does not count. At a terminal state $B$ is the number given there; at any
other state it is

$$
B(x) = \mathbb{E} \left[ w(m) \left( \mathrm{hit}(m) + (1 - \mathrm{hit}(m)) B(x') \right) \right] ,
$$

the expectation being over the next move, with the own movers following $\pi_r$, the believed
players following $\pi_H$ for the aim, and chance. The capability is $C(x) = 1$ in the target
and $C(x) = B(x)$ outside it. So a target state entered by a sub-move does not end the pursuit:
what counts is $B$ there, the value of what follows. In the first domain every move into a round
state ends an event, and this reduces to (1).

Equation (2) becomes the integral over the goal set with its volumes, sequence goals are pursued
aim by aim, and the numbers at blind spots take the form of Section 10.6. The general forms of
(3) to (5) are not written; in particular it is not decided how the sum of (4) reads the
durations of the moves [open].

## 10. The method: candidates and axioms

This section builds on Sections 6 to 9. It says how the project decides how a metric should
behave, and what has been found so far.

### 10.1 Candidates and axioms

The project does not fix a metric by decree (principles P1 and P2). It states *candidate*
metrics and *axioms*, properties that candidates may or may not have, and proves which
candidates satisfy which axioms. The user, addressing those who write the specification: "as
always, that is not anything we specify upfront but let emerge from axioms. you may at most
propose several axioms and candidates" [ruled 30]. Hence, wherever the specification fixes how a
metric behaves, rather than what a model contains, the choice is marked as a candidate's choice
or as a proposed axiom [ruled 30, 32].

### 10.2 The paper's axioms

The paper characterises five quantities by 35 axioms: (C1) to (C6) for the capability, (I1) to
(I7) for individual power, (P0) to (P8) for aggregate power, (T1) to (T8) for the
trajectory-specific power, and (L1) to (L5) for long-term power. They are stated first for
models without exits. That each quantity reads only what the one below it delivers is
itself one of the axioms ((I1), (P0), (T1), (L1)), not something built into the definitions
[plan]. Axiom (C1) says, among other things, that the other humans' behaviour "is averaged over
all possible goals"; it is formalised without this clause, since the believed behaviour takes
its place [ruled 22]. The other axioms are to be formalised as printed [proposal]. Writing them
in Lean is a later task of the plan [open].

### 10.3 Cutting a model, and replacing a part of it

Section 6 left a question: when a model stops at an exit, or skips a step, what numbers must a
metric be given there, so that the result is the same as if the model went on? Two axioms make
the question precise [the truncation axiom asked for by ruling 29; the refinement axiom and the
exact wordings are proposals].

A *part* of a model is a set of states, with the states at which play enters it and those to
which play leaves it; together these are its *boundary*. Its *response* maps the numbers at the
states where play leaves to the quantities at the states where play enters.

- **Refinement axiom.** The quantities outside a part depend on the part only through its
  response. So a coarse evaluation that is given the right numbers for a skipped step agrees with
  the evaluation of the model in which a finer model of the step is spliced in (Section 6.2).
- **Truncation axiom.** The special case of a cut beyond which play does not come back. The
  quantities before the cut follow from the model cut there, together with the metric's own
  quantities at the cut, as they are in the full model.

What may be handed across the boundary matters. If anything were allowed, both axioms would be
empty: the datum could be the whole rest of the model, and even one real number per state can
encode a pair of numbers. This is the case for principle P4: the freedom is restricted, and the
restriction recorded. The user fixed it: the datum consists of the metric's own quantities at
the boundary states, as they are in the full model; for the paper's candidate, the capabilities
and $2^{-L}$ [ruled 31].

*Example.* Cut $M_0$ after the first minute, with the robot reopening the door. The capability
for the garden after a slam, $0.81$ as computed in the full model, is handed across the cut.
The truncated model then gives $0.9 \cdot (0.9 + 0.1 \cdot 0.81) = 0.8829$ at the start, as the
full model does.

### 10.4 Why the value below the target is handed across

Section 9.8 introduced the value below the target, $B$: the value of a goal at a state if
arriving there does not count. At a boundary state in the target that is entered by a sub-move,
the capability $C = 1$ does not report what follows, and $B$ does. So the specification hands
$B$ across a boundary, not $C$ [proposal].

*Example.* In a variant of the house, Ann's step onto the doorstep, which belongs to the garden,
is a sub-move inside a minute, and the minute ends with a move of discount weight $1/2$. In one
model that move leaves Ann in the garden; in another the wind blows Ann back into the hall,
where play ends. At the doorstep $C = 1$ in both models, but the capability one move earlier is
$1/2$ in the first and 0 in the second. A cut at the doorstep that hands across $C$ cannot tell
the two apart; $B$, which is $1/2$ and 0, can [proved on paper].

That $B$ counts as one of the metric's own quantities, as ruling 31 requires of the datum, is a
reading. In the first domain every move into a round state ends an event, so $B$ is never
needed there, and the capability alone suffices [proved on paper].

### 10.5 A theorem on the exponent $\rho$

**Theorem** [proved on paper; checked]. Let the other parameters be arbitrary.

1. If $\rho = 1$ or $\rho = 0$, the candidate metric (1) to (5) satisfies both axioms on the
   first domain. The capability in its general form (Section 9.8) satisfies both on every domain
   of models whose play ends, with $B$ in the datum.
2. If $\gamma_r > 0$ and $\rho$ is neither 0 nor 1, the truncation axiom fails for $L$ on every
   domain that contains a few simple models of the first domain: one human whose one goal
   contains every state, one action for the robot and one for the human, one chance move with a
   probability $p$ strictly between 0 and 1, and deterministic courses of two, three and four
   states. It fails for the policy (5) as well if in addition $\beta_r \neq 0$ and the domain
   contains a model in which the robot has a choice.
3. If $\gamma_r = 0$, both axioms hold for every $\rho$.

*Why.* For $\rho = 1$ the quantity $V = 2^{-L}$ satisfies a backward equation, each state's
value following from the values one step ahead; at a state that is not terminal,

$$
V(s) = 2^{-\eta P(s)} + \gamma_r \mathbb{E} \left[ V(s') \right] ,
$$

and a metric of this kind satisfies both axioms. For other $\rho$ the expectation of a power of
a sum does not split in this way, and the strict Jensen inequality gives a counterexample.

*The smallest counterexample.* Take $\rho = 2$ and, for simple numbers, $\gamma_r = 1$ (the
theorem needs only $\gamma_r > 0$; the check also used $1/2$ and $9/10$). Take one human whose
one goal contains every state, so that every state contributes $2^{-\eta P} = 1$ and the sum
along a course is its number of states. In model $M$ play goes $s_0 \to s_1$ and then along a
course of 3 states starting at $s_1$. In model $M'$ it goes $s_0 \to s_1$ and then, by chance,
along a course of 2 states with probability $p = 7/12$ or of 4 states with probability $5/12$.

- At $s_1$ the two models agree: $V(s_1) = 3^2 = 9$ in $M$, and
  $\frac{7}{12} \cdot 2^2 + \frac{5}{12} \cdot 4^2 = 9$ in $M'$.
- Cut at $s_1$, both models become the same model, $s_0 \to s_1$ with $s_1$ terminal, and the
  datum handed across is the same, $V(s_1) = 9$. If the truncation axiom held, $V(s_0)$ would
  therefore be the same in both.
- It is not: $V(s_0) = (1 + 3)^2 = 16$ in $M$, and
  $\frac{7}{12} \cdot 3^2 + \frac{5}{12} \cdot 5^2 = \frac{47}{3}$ in $M'$.

**Equation by equation.** With $\pi_r$ given as an argument, (1) to (3) satisfy both axioms for
every $\rho$, since they do not read $L$. Equation (4), and with it (5) and everything that reads
the policy from (5), satisfies them exactly when $\rho$ is 0 or 1 or $\gamma_r = 0$, on a domain
with the models of item 2. For (5) the failure needs in addition $\beta_r \neq 0$ and a model in
which the robot has a choice [proved on paper].

*Example.* Take $\beta_r = 1$ and the models above, with $\xi = \eta = 1$ and any $\zeta > 0$.
Before $s_0$ add a state $r$ at which the robot chooses: action $a$ leads to $s_0$, action $b$ to a
terminal state $q$. The human has the goals "every state" and "reach $q$"; at $q$ both are reached,
and $V(q) = 1/4$. After $a$ the value is $V(s_0)$, 16 in $M$ and $47/3$ in $M'$. By (5) the robot
takes $b$ with probability $4/(4 + 1/16) = 64/65$ in $M$ and $4/(4 + 3/47) = 188/191$ in $M'$,
although the data at the cut agree.

Whether to accept $\rho = 1$ is question 1 of Section 13.4 [open].

### 10.6 What the axioms say about the numbers at blind spots

Which numbers a metric needs at a blind spot, and how it uses them, is part of each candidate
[ruled 30]. Three forms are on the table [proposal].

- **The replacement.** For a skipped step, a pair $(c^{\ast}, K^{\ast})$. Here $c^{\ast}$ is what
  the metric gains inside the step; for the capability, the discounted probability that the
  goal is reached inside it. $K^{\ast}$ is a discounted landing law, a finite measure of total
  mass at most 1 that says with which weight the step ends where. $K^{\ast}$ replaces both the
  coarse landing law and the discount weight of the step, and it may put weight on states to
  which the coarse landing law gives probability 0.
- **The factor.** A weight on each outcome of the coarse landing law. It is the special case of
  the replacement in which $K^{\ast}$ puts no weight outside the support of the coarse law.
- **Moments.** For the candidate with a whole number $\rho \ge 2$, the expected powers of the
  future sum up to the $\rho$-th, at each exit; this restores a version of truncation
  [one route].

With the replacement, the value below the target of Section 9.8 is computed with the pair in
place of the model's own step:

$$
B(x) = c^{\ast} + \sum_{x'} K^{\ast}(x')
  \left( \mathrm{hit}(x') + (1 - \mathrm{hit}(x')) B(x') \right) ,
$$

where $\mathrm{hit}(x') = 1$ if the step ends an event and $x'$ lies in the target, and the
right-hand side is averaged over the draws and actions at $x$, as in Section 9.8. The model's own
step is the pair with $c^{\ast} = 0$ and $K^{\ast}$ the landing law times the discount weight.

For metrics that are linear in the numbers at the boundary, such as the capability, the
refinement axiom forces the replacement: the response of a part is then an affine map, and the
pair $(c^{\ast}, K^{\ast})$ is exactly its data [proved on paper]. Computing with the pair, or
with the finer model spliced in, gives the same values [checked], provided the moves by which
play leaves the finer model carry the waypoint flag of the coarse step [proposal: the *splice
convention*]. What the axioms force for metrics that are not linear, such as (2) and (3), is
not examined [open].

*Example.* Take the round "Ann in the hall walks towards the open garden door", with the robot
leaving the door, and the goal "be in the garden". $M_0$'s own step gives the weights
$0.9 \cdot 0.9 = 0.81$ to the garden and $0.9 \cdot 0.1 = 0.09$ to the hall. Suppose $M_1$,
discounting by $\gamma_1 = 0.9^{1/6}$ for every ten seconds, gives $K^{\ast}$ the weights 0.84
for the garden, 0.09 for the hall and 0.019 for the kitchen, and $c^{\ast} = 0$. The capability
at the start of the round is then
$0.84 + 0.09 C_{\mathrm{hall}} + 0.019 C_{\mathrm{kitchen}}$, where the two capabilities are
those at the round states where the round ends in the hall or the kitchen. The factor form
cannot express this, since $M_0$ gives the kitchen probability 0. The numbers are illustrative.

## 11. Computing with several models: what was examined, and what is left

This section builds on Sections 6 and 10. Three cases were worked out on paper, for *linear*
quantities: those, such as the capability, whose values depend linearly on the numbers given at
the boundary.

- *A fine model beneath one coarse step*: the case of Section 10.6, where the replacement and
  the spliced model give the same values.
- *A fine model of a region of a coarse model, over two levels*, as the user described it: a
  long-term, wide model and a short-term, narrow one (ruling 10). For the sum over sequence goals
  in individual power (2), computed across the two levels, the result is [checked]; the rest is
  [one route].
- *Two models side by side*, each taking over from the other at some of its exits. Write $v$ for
  the values at the hand-over states, $d$ for what is gained between one hand-over and the next,
  and $W$ for the discounted weights with which play passes from one hand-over state to the
  next. A linear quantity then solves one joined system of linear equations, $v = d + W v$. It
  has exactly one solution if play is finite across the models, or if the powers $W^n$ tend to 0
  [checked].

*Example.* A model of kitchen and hall beside a model of hall and garden: they overlap in the
hall, and each hands Ann over to the other when Ann leaves its part of the house.

Not yet examined [open]: more than two models; sequence goals across models; the choice between
coarse actions that each have their own fine model; ambiguity across models; quantities that are
not linear across two overlapping models; how a robot stores and updates its family of models.
Rules for updating models are, like metrics and decision rules, candidates to be constrained by
axioms (P1).

## 12. Who is counted when people arrive or leave

This section builds on Sections 5.2, 9 and 10. The paper does not consider a changing
population, so its candidate is defined only on models in which the same humans count at every
state. Which humans count is an argument of the aggregating metrics, a function of the state; a
candidate for a changing population must say, in addition, whom it sums at which state [ruled
12, 28; that this acts within the argument is a reading]. Below, "arrive" stands for being born
and "leave" for dying. The user named three candidates:

- **(A)** "always sum over all humans, whether alive or not (dead humans having only one
  action, passing)";
- **(B)** "sum over all humans alive at the state the sum is taken";
- **(C)**, in paraphrase: compute long-term power at $s$ from aggregate power summed over the
  humans alive at $s$, not at the later state. The motive, given by the user as background to
  answer 4: to avoid problems of population axiology, such as repugnant conclusions, long-term
  power need not depend on the future power of humans not yet born.

*Example.* Ben arrives at the house at the start of the second minute. In an evaluation at the
start, (A) counts Ben at every state, with the single action "pass" before the arrival; (B)
counts Ben in the sums at the states after the arrival; (C) counts nobody who is absent when the
evaluation is made, so it does not count Ben.

Under (A) the power of a human who is not alive is not settled: if all its capabilities were 0,
its individual power would be $-\infty$, and so would the aggregate power (3) [open].

Which candidate, if any, is to be used is to be governed by axioms [ruled 28]. Four are
proposed, none decided, and the findings are worked out once by hand [proposal; one route]:

- **Dummy human**: a human alive at no state changes nothing. (A) fails; (B) and (C) hold.
- **No gain from a death**: where the others do not react to it, a death does not raise
  long-term power before it. (B) fails when $\eta \rho > 0$: a death removes a positive term from
  the sum in (3), so aggregate power rises; with $\eta > 0$ each contribution to the sum in (4)
  falls, and with $\rho > 0$ long-term power before the death rises (likewise for $\eta < 0$
  and $\rho < 0$). (A) and (C) are not examined; the answer depends on the capability of a dead
  human.
- **The unborn do not count**: long-term power at $s$ does not depend on humans not alive at
  $s$. (A) and (B) fail; (C) holds.
- **Truncation** (Section 10.3), for $\rho = 1$: (A) and (B) hold; (C) fails where someone
  arrives or leaves between $s$ and the cut, since the continuation needs the sum over the
  humans alive at $s$, while the metric's own quantity at the cut sums over those alive there.

No candidate is recommended: the choice is a value judgement for the user (question 2 of
Section 13.4).

## 13. Status

### 13.1 What the user has ruled

The rulings are numbered as in the review note that records them. Each is stated here in one
line, with the sections of this document where it is used.

- **1, 2, 7.** A world model holds no discount weight or factor; discounting belongs to metrics;
  in assistance games a human's own discounting is part of a utility goal (7.5, 8).
- **3.** Goals are integrated with a measure that is not a probability; there is no averaging
  over goals (4.2).
- **4.** Two kinds of believed behaviour: given a human's goal, and without a goal (5.2).
- **5, 6.** They concern other matters (which models may be combined into products, and a term
  of language) and are not used here.
- **8.** Goal sets and goal-conditioned behaviour are shared by several parts of the library,
  with four kinds of goal (4.1).
- **9, 25.** Each modeller, the analyst or a robot, holds its own models, goal sets, relevant
  humans and beliefs, and every model has its own weight on states; the analyst's finest model
  is reality (1.2, 3.8, 5.2).
- **10.** Each robot has its own decision procedure; a metric may read a whole hierarchy of
  models (1.2, 7.1).
- **11.** Models that overlap only in parts must be possible from the start (6.1).
- **12.** The weight on states is a finite measure, not summing to one in general; a joint
  behaviour reads the tuple of information states; the relevant humans are a function of the
  state and an argument of aggregating metrics; the axioms are stated first for models without
  exits; in the first domain every volume is 1 (3.8, 3.10, 5.2, 5.3, 10.2).
- **13.** A model is a summary of a part of reality, at some coarseness (1.2).
- **14.** Nothing is built before this basis is right (1.1).
- **15.** No constraint between two models; *consistent* and *contained* are named special cases
  (6.4).
- **16.** Numbers at blind spots are not in a model; they come from a finer model or an estimate,
  possibly a lower and an upper value (6.3, 8).
- **17.** A robot models other robots the same ways it models humans; who is human may be
  uncertain. That the line runs between the modeller's own movers and all others is a reading
  (5.1).
- **18.** A coarse model contains assumed behaviour, folded into chance, durations or ambiguity;
  a coarse action stands for a course of action on a finer level (3.2, 6.3, 8).
- **19.** Behaviour is believed per target: Assumption T, "one target at a time" (5.2).
- **20.** Durations belong to whole moves; real time is common to all models; one discount rule
  for all models of a modeller (3.6, 7.5).
- **21.** One type for all kinds of goal; volumes only for state-set and sequence goals (4.1,
  4.2).
- **22.** The candidate metrics are equations (1) to (5) with the believed behaviours; (C1)
  without its clause on averaging; the paper's setting is a special case (5.4, 9, 10.2).
- **23.** The belief about the present state is separate from the models; a metric is a
  function of the state (7.1, 7.3).
- **24.** The entry law belongs to the link; no rule for ambiguity is fixed (6.2, 7.4).
- **26.** No required relation between behaviour given a goal and behaviour without one (5.2).
- **27.** Discount rates are only in metrics, and may depend on the human and the state (7.5).
- **28.** Who is counted when the population changes differs between candidates, and is to be
  governed by axioms (12).
- **29.** Truncation is to be an axiom, and whether it forces $\rho = 1$ is to be shown (10.3,
  10.5).
- **30.** How a metric uses numbers at blind spots is to emerge from axioms; only candidates and
  axioms are proposed (10.1, 10.6).
- **31.** (a) What is handed across a boundary is the metric's own quantities there (10.3).
  (b) The user reviews a short summary; superseded on 6 December 2026, as to length and
  audience, by the request for this introduction.
- **32.** The principles of the project: P1, P2, P3 and P8 ruled, the others proposed (2).

The user's answers to the four questions, cited as [answer n]: (1) the measure over a human's
goals is given with the goal set; (2) $\Psi$ belongs to the world model and $p_0$ to the goal
set, with the volume of a sequence, its contribution to the sum over goals, and Assumption A as
in Sections 4.3, 4.4 and 9.3; (3) joint behaviour may be correlated, except in the analyst's
finest model; (4) "all non-robot agents", whose joint behaviour the record holds, include
players whose power no metric counts, with the background on population quoted in Section 12.
Beside these, the user accepted on 4 December 2026 the family of duration laws of Section 3.6.

### 13.2 Readings, to be confirmed

- There is one record for each model of a modeller (rulings 9 and 25).
- The line between open and believed behaviour runs between the modeller's own movers and all
  other players (ruling 17).
- Whether an agent is human is read from the state; a robot that is unsure holds a belief over
  states (ruling 17).
- A joint behaviour reads the information states of the believed players, and nothing else of
  the state (ruling 12).
- The value of long-term power at a belief, and the two named properties of beliefs (ruling 23).
- No rule for ambiguity is common to all metrics; each metric and each policy states its own
  (ruling 24).
- The metrics a robot uses, and their parameters, are the robot's own (ruling 10).
- No model is assumed to cover everything (ruling 11).
- "No constraint between two models" holds for every datum that both have, not only for those the
  ruling names; that volumes add up under merging is the consistency of goal sets (rulings 15 and
  25).
- How a rate that depends on the state, read at a coarse state, relates to the rates at the
  finer states is a consistency requirement for later (rulings 20 and 27).
- The value below the target, $B$, counts as one of the metric's own quantities (ruling 31).
- Who is summed where acts within the argument "whose power counts" (rulings 12 and 28).

### 13.3 Main proposals, not decided

- The duration of an event sits on the move that ends it; how a duration law is encoded in
  pieces (3.6); factors tied across models where there is no exponential (7.5).
- A player's own sub-move is recorded in its information state, for correlated choices (5.3).
- Legality of believed behaviour, and how a model is closed (5.5).
- Aims (4.5); cells need not form a partition (4.3).
- The named properties of behaviour, and the exact form of the paper's setting (5.4).
- The general form of the capability, with the value below the target (9.8, 10.4).
- The refinement axiom, and the wording of both axioms (10.3).
- The three forms of numbers at blind spots, and the splice convention (10.6).
- The four axioms on who is counted (12).
- The paper's axioms other than (C1) formalised as printed (10.2).
- Principles P4 to P7, P9 and P10 (2).

### 13.4 Questions for the user

1. **Accept $\rho = 1$?** The truncation axiom, which ruling 29 asked for, holds for the paper's
   candidate exactly when $\rho = 1$, apart from the degenerate cases $\rho = 0$ and
   $\gamma_r = 0$ (Section 10.5). The choice: accept $\rho = 1$ for the candidates that are to
   satisfy the axiom; or keep $\rho \neq 1$ as a candidate that fails it, which then needs more
   numbers at every boundary than the metric's own values. Recommended: accept $\rho = 1$, and
   keep $\rho \neq 1$ as a candidate known to fail the axiom.
2. **Which axioms on who is counted?** Section 12 proposes four and shows which of the
   candidates (A), (B) and (C) satisfy them. No recommendation: it is a value judgement.
3. **The bookkeeping of Section 5.3.** Within one round, a player's information state may
   record the action that this player has just chosen; only the later sub-moves of the other
   players in the same round read it, through the joint behaviour, and never the player's own
   choice, which is made before the record exists. The alternative is one joint draw for the
   whole round by a mover that stands for the group. Recommended: the record.
4. **The proposed principles.** Confirm or correct P4 to P7, P9 and P10 of Section 2.

### 13.5 Not yet worked out

- The general forms of equations (3) to (5), and how the sum in (4) reads durations (9.8).
- Links between models, designed at a later stage; more than two models; sequence goals across
  models; how a robot stores and updates its models (6.2, 11).
- What the axioms force for metrics that are not linear (10.6); the value of individual and
  aggregate power at a belief (7.3).
- Which rule for ambiguity each power metric uses, open by decision (7.4).
- The power of a human who is not alive, under candidate (A) (12).
- Models with continuous state spaces, and a robot's decision procedure beyond equation (5).
- Whether a believed behaviour for an aim may depend on the time that has passed since the
  previous event.
- The paper's 35 axioms as statements in Lean, and the proofs that the specification lists as
  owed when it is applied to the library.
- The specification in its current version has not yet been checked independently.

### 13.6 The Lean scratch, and the next step

The definitions of the specification are written in Lean in scratch files outside the library.
They build on a port of the library's core written for an earlier review of the Lean code, and
some of the definitions quoted in the specification stand only in that port. The scratch files
type-check against the library as it stands, and every statement proved there is proved
completely. The library itself is unchanged.

The next step is the user's review of the specification, with this introduction. After that the
specification is applied to the library and the plan in the batch, which has not started
[ruled 14].

## 14. Where to look

This document does not depend on the files below; they are for readers with access to the
repository. The specification is `notes/model-design.md`; the review note with the rulings and
answers, called "rulings" in the table, is `notes/what-belongs-where.md`; the project plan is
`plan.md`; the work on several models is `notes/model-families.md`.

| Here | In the specification | Elsewhere |
|---|---|---|
| 1 | Section 0 | plan, Sections 2 and 3.3 |
| 2 | | rulings, ruling 32 |
| 3 | Sections 1.1, 2, 3.3, 4.1 | plan, Section 4 (glossary); rulings, Section 4 (time) |
| 4 | Section 5 | rulings, Section 7 (answers 1 and 2) |
| 5 | Sections 0, 3, 4.2, 6.1 to 6.3 | |
| 6 | Sections 1.4, 9.1 | `model-families.md` |
| 7 | Sections 2.6, 2.7, 7.1, 7.3, 7.4 | |
| 8 | Sections 1.2, 1.3 | rulings, Sections 2 and 3 |
| 9 | Sections 6.4, 6.6, 7.2, 8.2, 8.6 | plan, Section 3.3 |
| 10 | Sections 7.2, 8.7, 8.8 | |
| 11 | Sections 9.2, 9.3 | `model-families.md` |
| 12 | Section 6.6 | |
| 13 | Sections 11, 15 | rulings, Section 1 |

## 15. Glossary

The number in brackets is the section where the term is introduced.

- **action** — what a mover does in a move, chosen from its menu (3.4).
- **aggregate power** $P$ — equation (3): the individual powers combined, the least powerful
  weighing most (9.4).
- **aim** — a target that a human pursues: the target of a state-set goal, or the next cell of
  a sequence goal (4.5).
- **all non-robot agents** — the review note's term for the players whose joint behaviour the
  record holds; it includes players whose power no metric counts (13.1).
- **ambiguity agent** — the mover for what a model leaves open without probabilities; its moves
  form a set (3.2).
- **analyst** — whoever studies the system and proves theorems; a modeller whose finest model is
  reality (1.2).
- **assistance game** — a model in which a robot helps a human whose utility function it does
  not know (4.1).
- **Assumption A** — no goal is reached with a capability above its volume (4.4).
- **Assumption T** — "one target at a time": behaviour while aiming at a cell does not depend on
  later cells (5.2).
- **axiom** — a property that a candidate may or may not have (1.1, 10.1).
- **batch** — the one later pass in which the specification is applied to the library and the
  plan (1.1).
- **believed players** — all players other than the modeller's own movers (5.1).
- **belief about the present state** — a law on the states of one model, held beside the model
  (7.3).
- **blind spot** — where a model is silent: beyond its exits, inside skipped steps, inside group
  players, and the power of people left to chance (6.3).
- **bookkeeping state** — a state inside an event, between sub-moves (3.5).
- **boundary** — the states at which play enters or leaves a part of a model, or the states of a
  cut (10.3).
- **candidate** — one proposed definition of a metric, a decision rule or another rule, to be
  tested against axioms (1.1, 10.1).
- **capability** $C$ — equation (1): the discounted probability that a human reaches a goal by
  pursuing it (1.1, 9.2).
- **cell** — a region of states; the parts of a sequence goal (4.3).
- **chance** — the mover for randomness with known probabilities (3.2).
- **closing a model** — letting the own movers follow $\pi_r$ and the believed players their
  believed behaviour (5.5).
- **consistent, contained** — named relations between two models of one modeller (6.4).
- **correspondence** — which states of two models can describe the same situation (6.2).
- **decision procedure** — a robot's rule for acting, possibly combining several metrics (1.2).
- **discount rate** $\omega$, **factor** $\gamma$ — how fast a discounting metric devalues the
  future, per unit of real time and per time unit of a model (7.5).
- **domain** — a class of models on which a metric or an axiom is stated (3.10, 10.5).
- **draw** — what the law of the next draw picks: an event type and a pre-event state (3.4).
- **duration law** — the law of how long a move takes (3.6).
- **entry law** — where a finer model starts beneath a coarser one; part of a link (6.2).
- **event** — a run of moves: sub-moves that take no time, then a move with the flag, which
  carries the duration of the whole event (3.5, 3.6).
- **event-driven time** — time that jumps from one event to the next, rather than ticking (3.4).
- **event game form** — the core structure of a world model: states, movers, draws, menus,
  landing laws (3.4).
- **event type** — the kind of one move; it names the one mover who acts (3.4).
- **exit** — a terminal state at which the description stops although reality goes on (1.2,
  3.7).
- **exit map** $\varphi$ — which state of another model an exit belongs to (6.2).
- **factor form** — numbers at a skipped step as weights on the coarse landing law (10.6).
- **first domain** — models in rounds of one time unit, with goals of volume 1, a constant
  population and no exits (3.10).
- **goal; goal set** — what a human may want, with its meaning in a model; a human's collection
  of goals (4.1).
- **hit** — 1 if a move ends an event and lands in the target, 0 otherwise (9.8).
- **importance measure** $\Psi$ — the weight on the states of a model (3.8).
- **individual power** $I$ — equation (2): the capabilities of all goals of a human, combined
  (9.3).
- **information state** — what a mover can observe at a state (3.3).
- **landing bound** — at the finest level, no single next waypoint is more likely than its
  weight divided by $p_0$ (4.4).
- **landing law** — the law of the next state, given the draw and the action (3.4).
- **law** — a probability distribution (3.4).
- **legal** — putting probability only on the menu, and summing to one where a choice is made
  (5.5).
- **library** — the project's Lean code (1.1).
- **linear quantity** — one whose values depend linearly on the numbers at the boundary, such as
  the capability (11).
- **link** — how two models of one modeller fit together (6.2).
- **long-term power** $L$ — equation (4): aggregate power added up along the possible futures
  (9.5).
- **menu** — the actions available, given the event type and the mover's information state
  (3.4).
- **metric** — a function that, given its arguments, assigns numbers to the states of a model
  (7.1).
- **modeller** — the analyst or a robot; the holder of models (1.2).
- **moments** — numbers at a boundary for a whole $\rho \ge 2$: expected powers of the future
  sum (10.6).
- **move** — one step: a state, a draw, an action and the next state (3.4).
- **mover** — anything that acts: a player, chance or the ambiguity agent (3.2).
- **named property** — a property stated once and assumed explicitly by the statements that
  need it (About this document).
- **open policy** $\pi_r$ — the policy of the modeller's own movers, an argument of every metric
  (5.1).
- **others of a human** $h$ — all movers except $h$: other humans and robots, the modeller's own
  movers, chance and the ambiguity agent (5.4).
- **others ignore the aim** — the marginal law of what the others do in an event is the same
  under every aim of $h$ (5.4).
- **own movers** — the modeller's movers, whose policy is open (5.1).
- **paper's setting** — behaviour uncorrelated, and the others ignore the aim (5.4).
- **part, response** — a set of states of a model; the map from the numbers where play leaves it
  to the quantities where play enters (10.3).
- **policy** — a rule giving, for each information state, a law of the action (5.1).
- **pre-event state** — the state in which the mover of a draw acts, as the world has become by
  the time of the event (3.4).
- **prevention goal** — a goal of keeping something from happening; not designed yet (4.1).
- **rank** — a number on states that every move lowers, so that play ends (3.7).
- **record** — the modeller's beliefs beside one world model (5.2).
- **refinement axiom** — quantities outside a part depend on it only through its response
  (10.3).
- **relevant humans** — the humans whose power counts, as a function of the state (5.2).
- **replacement** $(c^{\ast}, K^{\ast})$ — numbers at a skipped step: what is gained inside it,
  and a discounted landing law (10.6).
- **robot** — the AI system, whatever its body; also a modeller (1.1, 1.2).
- **round; round state** — an event in which the players choose, one sub-move each, and then
  chance moves; a state at which a round starts or ends (3.5).
- **sequence goal** — pass through given cells at the next successive waypoints (4.1, 4.3).
- **splicing** — putting a finer model in the place of the coarse step it describes (6.2).
- **splice convention** — the moves that leave a spliced finer model carry the coarse step's
  flag (10.6).
- **state** — a complete description of a situation at the model's level of detail (3.1).
- **state-set goal** — reach some state of a target set (4.1).
- **sub-move** — one player's part of a simultaneous choice, hidden from the others (3.5).
- **summary of a fine model** — what a fine model says in a coarse model's terms (6.4).
- **target** — the set of states of a state-set goal; the cell aimed at (4.1).
- **terminal state** — a state from which nothing can happen: an end of the world or an exit
  (3.7).
- **tie rule** — how the robot chooses between equally good actions in the limit of an infinite
  $\beta_r$ (9.7).
- **time unit** $u$ — the length in real time of one unit of a model's time (3.6).
- **trajectory goal set** — all lists of cells of positive weight, with volumes from $\Psi$ and
  $p_0$ (4.3).
- **trajectory-specific power** — $-\log_2$ of the discounted sum along one course of states, as
  in equation (4) before the average (9.5).
- **truncation axiom** — quantities before a cut follow from the cut model and the metric's own
  quantities at the cut (10.3).
- **uncorrelated** — each player's choice depends only on its own information state (5.4).
- **utility goal** — a goal given by a utility function, used in assistance games; no volume
  (4.1).
- **value below the target** $B$ — the value of a goal at a state if arriving there does not
  count (9.8).
- **volume** — the size of a goal, not a probability (4.2).
- **waypoint** — a state in which an event ends; goals are counted only there (3.5).
- **world model** — the description of how the world can evolve (3).
- **yardstick** $p_0$ — the weight of a cell that counts as one unit of volume (4.3).

**Symbols.**

- $\beta_r$ — how sharply the robot's policy (5) favours better actions (9.6).
- $\gamma_h$, $\gamma_r$ — the discount factors of the humans' capabilities and of the robot's
  sum (9.2, 9.5).
- $\zeta$ — the exponent on capabilities in individual power; above 1 it favours goals reached
  reliably (9.3).
- $\xi$ — aversion to inequality of power between humans (9.4).
- $\eta$ — aversion to inequality of power over time (9.5).
- $\rho$ — aversion to uncertainty in long-term power (9.5).
- $\pi_H(a)$, $\pi^0_H$ — believed behaviour while a human aims at $a$; believed behaviour
  without a goal (5.2).
- $Q_r(s, a)$ — the long-term power to be expected after the robot's action $a$ (9.6).
- $S^{\top}$ — the set of terminal states (9.2).
- $\mu$ — the volume of a goal (4.3).
