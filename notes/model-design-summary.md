# Models, goals, beliefs and metrics of human power: an introduction to the specification

## About this document

This document introduces a design to a reader new to the project. It can be read on its own; it
contains no program code, and Section 13 names the files for readers with access to the
repository. Section 14 is a glossary.

Four words are used throughout. The *framework* is the body of definitions being designed:
models of the world, goals, beliefs about behaviour, metrics. The *specification* is the
document that states the framework in full; this introduction explains it. The *library* is
the project's code in the proof assistant Lean, of which the framework is to become part. The
*plan* is the project's document that lays out the work. The specification is to be applied to
the library and the plan in one later pass, called *the batch*.

**Status.** The project is led by one person, called *the user* below. A statement without a
mark is decided, either by the user in a numbered *ruling* or by the plan; Section 12 lists the
rulings and where each is used. Marks in square brackets flag everything else:

- **[reading]**: the specification's interpretation of a ruling, to be confirmed by the user;
- **[proposal]**: a choice of the specification that the user has not decided;
- **[open]**: not yet worked out;
- for results: **[proved]** in Lean, in a scratch file outside the library; **[proved on
  paper]**, with the proof written out in the specification; **[checked]** by a second route,
  such as exact computation on many cases; **[one route]**, derived once by hand and not
  checked otherwise.

## What this document settles, and what is open

**The design in brief.**

- A *world model* says what can happen: the states of the world, who or what acts, what each
  can observe, how one step follows another, how long steps take, and when the description
  ends. It contains no goals, no beliefs about behaviour, no discounting and no values.
- Every model belongs to a *modeller*: the analyst who studies the system, or a robot. Beside
  each model the modeller keeps a *record* of beliefs: whose power counts, each person's
  possible goals with their sizes, and how the other agents behave, both when a person pursues
  a given goal and when no goal is in view. The robot's own behaviour is left open.
- A *metric* turns a model, its record, the robot's behaviour, its own parameters and numbers
  for what the model leaves out into a number at every state. Discounting, where used, is part
  of the metric.
- The metrics of the EMPO paper (Heitzig and Potham 2026; EMPO stands for empowerment-preserving
  AI) are one candidate. The method is to state axioms and test candidates against them.

**Three findings.**

1. *Cutting a model.* The truncation axiom asks that a model cut at some point, and handed the
   metric's own values at the cut, gives the same numbers before the cut as the whole model.
   The paper's long-term power satisfies it exactly when its exponent $\rho$ is 0 or 1, or the
   robot's discount factor is 0 (Section 9.5) [proved on paper; checked]. The paper itself
   notes that $\rho = 1$ is the only value for which long-term power satisfies a Bellman
   equation, its equation (7); the theorem restates that remark as a statement about an axiom.
2. *What crosses a boundary.* When a goal's target can be entered in the middle of a
   simultaneous choice, the number handed across a cut must be the value below the target,
   not the capability (Section 9.4) [proved on paper].
3. *What the numbers at a blind spot look like.* For metrics that depend linearly on the
   numbers at a boundary, the refinement axiom forces those numbers into one form: a constant
   and a discounted landing law (Section 9.6) [proved on paper].

**Open.** Four questions wait for the user (Section 11.1): whether to accept $\rho = 1$; which
axioms should govern who is counted when people are born or die; how a correlated choice of
several people is written; and whether to confirm six proposed principles. Not yet designed
are, among others, the links between models, the general forms of three of the paper's
equations, and how the paper's candidate values the end of play (Section 11.3).

## 1. What this is about

### 1.1 The problem

One proposal for making an AI system safe is that its decisions should preserve, and where
possible increase, the *power* of the people around it: their ability to achieve their goals,
whatever those goals are. The system is not told what people want; it tries to keep them able
to get what they might want. The EMPO paper (called *the paper* below) defines *metrics of human
power*: numbers, computed from a model of the world, that measure how able humans are to attain
a wide range of possible goals. An AI system is called a *robot* here, whatever its body. The
paper defines four quantities, each built on the one before, and a rule of decision on top:

1. the *capability* of a human for a goal: the probability that the human reaches the goal by
   pursuing it, in the paper counted less the later it is reached (another candidate need not
   discount in this way);
2. the *individual power* of a human: the capabilities for all the human's possible goals,
   combined into one number;
3. the *aggregate power*: the individual powers of all humans, combined so that the least
   powerful weigh most;
4. the *long-term power* $L$: aggregate power added up along the possible futures;
5. the robot's *policy*: a rule by which the robot chooses its actions so as to keep long-term
   power high.

Section 8 gives the formulas. The project states such metrics in Lean 4, a proof assistant: a
programming language in which definitions and proofs are checked by the computer. The aim is
not to fix one formula but to state *axioms*, properties that a reasonable metric should have,
and to prove which *candidate* formulas satisfy which axioms; the paper's formulas are one
candidate. The same approach applies to rules of decision, to properties of models and to rules
for updating models (Section 2). Other parts of the library treat related topics and share some
of its definitions: *steerability*, how well an overseer can prevent unwanted actions of robots;
*responsibility*, degrees of responsibility of agents for outcomes; and *assistance games*, also
called CIRL (cooperative inverse reinforcement learning), in which a robot helps a human whose
preferences it does not know.

Before any metric can be written down, one must settle how the things it talks about are
represented: a model of the world; the goals that people may have; beliefs about how people and
other machines behave; several models of the same world at different levels of detail; and what
exactly a metric takes as input. That is the subject of the specification. Nothing in it has
been applied to the library yet: nothing is built before this basis is right.

### 1.2 The overall picture

- **Reality and modellers.** There is the world, and there are *modellers*: agents that hold
  models of it. A modeller is either *the analyst*, whoever studies the system and proves
  theorems about it, or a robot. Each modeller holds its own models; no model is common to
  several agents. The analyst's most detailed model is taken as reality. A robot's models are
  part of the robot, and so part of what the analyst's most detailed model describes.
- **A model is a summary of a part of reality.** Two independent things describe a model: the
  part of reality that it covers (the situations from which it starts, and those at which its
  description stops, called its *exits*), and how coarsely it describes that part (which real
  situations it lumps together, which agents it lumps into groups or leaves to chance, which
  small events it skips).
- **Metrics and decisions.** A metric is computed from one modeller's models; it may read a
  whole hierarchy of them, and the specification writes out the case of a metric that reads one
  model. Each robot decides by its own *decision procedure*, which may combine several metrics.

## 2. Principles of the project

The user asked for a few principles to guide the work. Four were named by the user and are
decided (1, 2, 3 and 8); the other six are proposed.

1. **Axioms before candidates.** Desired properties are stated as axioms, and candidates are
   tested against them: candidate metrics of every kind, and also properties of models, rules
   for updating models and rules of decision.
2. **No commitment to a specific metric unless necessary.** Where the framework must say how a
   metric behaves, it offers candidates and axioms; a candidate is adopted only when axioms force
   it or a use cannot proceed without it.
3. **Flexible for later extensions.** Definitions are as general as the theory needs; special
   settings, such as the paper's, are named special cases, not the definition.
4. **Generality stops at vacuity** [proposal]. A freedom that would make every axiom trivially
   true is restricted, and the restriction is recorded.
5. **What belongs where** [proposal]. A model of the world says what can happen; beliefs say how
   others behave; a metric says what is valued; a decision procedure says how to act. Choices of
   value are never hidden in a model.
6. **Every model is someone's** [proposal]. Each modeller holds its own models.
7. **No hidden constraints** [proposal]. Relations between pieces of data are stated as *named
   properties*, assumed only by the statements that need them; simplifications are named with
   their limits. (The user's rulings call such a relation a "law", as in ruling 26, "no law";
   this document keeps "law" for probability distributions.)
8. **Carefully, the basis first.** Design before code, checked independently before it is relied
   on; nothing enters the code that does not compile; small steps, each recorded.
9. **Honest status** [proposal, from the practice of the checks]. Every statement says whether
   it is decided, a reading, a proposal, open or a result.
10. **Faithful to the sources** [proposal]. Where the framework departs from the paper, it says
    where and why.

## 3. One world model, piece by piece

This section builds one *world model*: the description of how the world can evolve, without
anyone's goals, beliefs about behaviour or values.

**The running example.** A small house has three rooms: a kitchen, a hall and a garden. Kitchen
and hall are always connected. Between hall and garden there is a door, which is open or shut;
nobody gets through a shut door. A human, Ann, moves about the house, and a robot can open or
shut the door. The wind may shut the door: at the end of every minute in which the door is open
after the robot's choice, the wind shuts it with probability $1/10$, whatever Ann does; if Ann
is walking through the door, the wind shuts it before Ann gets through. The robot's coarse model
of the whole house, $M_0$, looks at the house minute by minute for the next two minutes. A fine
model of the hall alone, $M_1$, comes in Section 6. A variant with a guest, Ben, is used in
Sections 5.3, 5.4 and 10.

### 3.1 States

A *state* is a complete description of a situation at the level of detail of the model. The
states form a set $X$. It need not be finite, but from each state only finitely many things can
happen next. States are written $x$ in general, and $s$ in the paper's equations.

*Example.* At the start of a minute, a state of $M_0$ says where Ann is, whether the door is
open, and how many minutes are left: (hall, open, 2) means Ann in the hall, the door open, two
minutes left. There are $3 \cdot 2 \cdot 3 = 18$ such states. Further states arise inside a
minute (Section 3.5).

### 3.2 Movers

What makes the world change is the action of *movers*, of three kinds:

- *players* choose actions; they are the humans and the robots;
- *chance* stands for randomness, with probabilities that are part of the model;
- *the ambiguity agent* stands for what the model leaves open without probabilities: its
  possible moves form a set and carry no probabilities.

The world model says which movers are players, but not which players are humans. That belongs
to the modeller's beliefs (Section 5): a robot may be unsure who is human, and who counts may
depend on the state. That whether someone is human is read from the state is a [reading].

*Example.* In $M_0$ the players are Ann and the robot, and the wind is chance. If the modeller
held no probability for the wind, the wind would be a move of the ambiguity agent.

### 3.3 What each mover can observe

Each mover has, at each state, an *information state*: what it can observe there. A mover cannot
tell apart two states at which its information state is the same, so whatever it does may depend
only on its information state. This describes hidden information and, as Section 3.5 shows,
choices made at the same time.

*Example.* Ann observes the room, the clock and the door as it was at the start of the minute,
but not what the robot does to the door in the same minute. The robot observes the room, the
door and the clock.

### 3.4 How things happen, step by step

A *law* is a probability distribution. At a state that is not final, three things happen in
turn.

1. The model's *law of the next draw* picks the *event type*, which says what kind of move comes
   next and names the one mover who acts, and the state in which that mover acts, the
   *pre-event state*. The pair is a *draw*.
2. The mover chooses an *action* from its *menu*, which depends on the event type and on the
   mover's information state. Chance has one action only; its randomness lies in the next item.
3. The model's *landing law* gives the probabilities of the next state, given the draw and the
   action.

All of this is a *move*, written $m = (x; e, y, a, x')$: the start state $x$, the event type $e$,
the pre-event state $y$, the action $a$ and the landing state $x'$. A model built in this way is
an *event game form*; it is the core of the library. How the players choose is not part of it.

Two features of the draw come from *event-driven time*: the model does not tick at fixed
intervals but jumps from one event to the next, an event being a moment at which something
discrete happens. Why the next mover is drawn at random: several things may be about to happen,
say Ann reaching the door and a gust of wind, and which comes first is a matter of chance. Why
the pre-event state may differ from the present state: between two events the world may change
without anyone choosing (a clock runs on, a person walks on as planned), and the pre-event
state is the state as it has become when the event happens. In simple models neither feature is
used: the order of the movers is fixed, and the pre-event state is the present state.

*Example.* $M_0$ has three event types, which follow each other in a fixed order in every
minute: "the robot's choice", "Ann's choice" and "the wind".

### 3.5 Choices made at the same time, events and waypoints

Each move has one mover. When several players choose at the same time, their choice is written
as a run of *sub-moves*, one for each player, in which no one sees what the others have chosen.
A further move, often of chance, then settles where the run lands. The states in between are
bookkeeping, not situations of the world.

A goal such as "be in the garden" should be reached only in a real situation, not in a
bookkeeping state, and time should pass once for the run, not once for each sub-move. So each
draw carries a flag, the *waypoint flag*, that says whether its move *ends an event*. An *event*
is a run of moves: the sub-moves, then the move with the flag. The state in which an event ends
is a *waypoint*. Note the two words: an *event type* is the kind of one move, while an *event*
is a run of moves. When every event has the same shape (each player chooses once, unseen by the
others, and then chance moves and ends the event), an event is a *round*, and the states at
which rounds start and end are the *round states*.

*Example.* A minute of $M_0$ is one round of three moves. The robot opens the door, shuts it or
leaves it as it is; the state then also records the door as the robot has left it, while Ann's
information keeps the door as it was. Ann stays or walks towards a neighbouring room, unseen by
the robot; the state then also records where Ann is heading. Then the wind acts as described
above and ends the minute. If Ann walks towards the garden and the door is open after the
robot's choice, Ann arrives with probability $9/10$; with probability $1/10$ the wind shuts the
door first, and Ann is still in the hall. If the door is shut after the robot's choice, Ann
tries but does not get through. The way back from the garden works alike.

### 3.6 Time

A model must say how long things take, because a metric may count a goal reached later as worth
less; a candidate metric may or may not do so (Section 7.4).

- **Durations belong to whole moves.** The *duration* of a move is the time from its start state
  to its landing state: in event-driven time, mainly the wait until the event happens. Its law
  may depend on the start state, the event type, the action and where the move ends, because in
  a coarse model an action stands for a whole course of action that runs for a while. In the
  finest model an action is an instant choice and takes no time itself, so a duration there
  depends only on the start state and the event type.
- **One duration for each event** [proposal]. The move that ends an event carries the duration
  of the whole event; sub-moves take no time.
- **The kinds of law.** A duration is a fixed whole number of time units; or a waiting time with
  a constant rate (a clock that rings at random, at the same rate at every moment); or such a
  waiting time conditioned to ring before a fixed time; or a finite mixture or sum of these.
  This is enough to model events that compete in time as a race of independent clocks. How a
  law is encoded in pieces is a [proposal].
- **Real time and the time unit.** Real time is common to all models. Each model states the
  length $u$ of its time unit in real time.

A metric that discounts turns the duration of each move $m$ into a *discount weight* $w(m)$,
usually between 0 and 1, by which a value one move ahead counts less (Section 7.4).

*Example.* In $M_0$ the wind's move takes one time unit, and the unit $u_0$ is one minute; the
two choices take no time. In $M_1$ the unit is ten seconds.

### 3.7 How play ends

Every play of a model ends after finitely many moves: each state has a *rank*, a natural number,
and every move lowers it. Definitions by working backwards from the end are then well founded.
A state from which nothing can happen is *terminal*: either a true end of the world or an
*exit*, where the description stops although reality goes on. What happens beyond an exit is a
*blind spot* of the model (Section 6.3).

*Example.* In $M_0$ the rank counts the moves still possible: three for each minute left, less
those already made in the current minute. The round states with no minute left are terminal.
They are exits, since the house does not end there.

### 3.8 The weight on states

Each model carries a weight on its states, the *importance measure* $\Psi$: a finite measure
that says how much each region of states matters. It need not sum to one; the weight 1 on every
state is an example. Every model has its own weight, and nothing requires the weights of two
models to agree. The weight serves one purpose: to measure the size of goals that are sequences
of regions (Section 4.3).

*Example.* On $M_0$ let $\Psi$ give the weight 1 to each of the 18 round states and 0 to the
states inside a minute. The round states with Ann in the garden then have the weight
$\Psi(\mathrm{garden}) = 6$, and so have those with Ann in the hall or the kitchen.

### 3.9 The world model in one list, and what it leaves out

A world model consists of: the movers and their kinds; the states; the event types, menus and
information states; the law of the next draw; the landing law; the waypoint flags; the rank;
the law of the duration of every move; the time unit in real time; and the weight $\Psi$.

It leaves out everything that belongs to a way of valuing outcomes, to a belief about how the
players choose, or to the moment at which a metric is evaluated (Principle 5). So the same world
model can serve many metrics and many beliefs. In particular it holds:

- no discount weights, factors or rates: they belong to metrics (Section 7.4);
- no behaviour of the players at the model's own decision points: that is the modeller's belief,
  or the robot's open policy (Section 5);
- no goals, and no beliefs about who is human (Sections 4 and 5);
- no present state: the modeller's belief about it is held separately (Section 7.2);
- no numbers for its blind spots: they are inputs of a metric (Section 6.3);
- no law of where a finer model is entered: it belongs to the link between two models
  (Section 6.2);
- no unit of size for goals: it belongs to the goals (Section 4.3).

A coarse model cannot avoid some assumed behaviour, however. Whatever agents do inside the
steps that it skips, or do where it leaves them to chance, is folded into its chance laws and
durations, or, where no probabilities are believed, into the ambiguity agent's set of
possibilities. An action of a coarse model stands for a course of action on a finer level,
which may use what is learnt during the step. And if what a human does inside a skipped stretch
depends on the human's goal, that dependence must appear as a choice of a coarse action;
otherwise the world model would differ from goal to goal.

*Example.* The probability $9/10$ that Ann gets through the open door summarises how Ann walks
to the door and how fast the wind is, inside the minute that $M_0$ skips. That is allowed. What
$M_0$ may not contain is a probability for Ann's choice at the start of the minute: whether Ann
heads for the garden is the modeller's belief, and the robot's choice is open.

## 4. Goals

### 4.1 What a goal is

Power is the ability to reach many possible goals. A metric therefore needs, for each human, a
*goal set*: a collection of possible goals, together with what each goal means in the model.
Four kinds of goal share one *type* (in Lean, a type is the kind of object a definition is
about; one type means one definition common to all kinds), used by several parts of the
library:

- a *state-set goal*: reach some state of a given set, the *target*;
- a *sequence goal*: pass through given regions of states at successive waypoints;
- a *prevention goal*: keep something from happening; used for steerability, not designed yet;
- a *utility goal*, given by a utility function, a numerical score of outcomes, as in assistance
  games. The power metrics do not use it. The prior probability over utility functions belongs
  to the assistance-game part of the library, and a human's own discounting is part of the
  utility goal itself.

A goal has a *label*, a name that does not depend on the states of a model; each model gives the
label its meaning, so one label can be a goal in several models of one modeller. A state-set
goal is reached at the first waypoint in its target, or at once if the present state lies in
it; entering the target by a sub-move does not count. This is the plan's convention; by ruling
30 it is a choice of each candidate metric, not part of the framework.

*Example.* Ann's state-set goals in $M_0$ are "be in the kitchen", "be in the hall" and "be in
the garden"; their targets are the round states with Ann in that room.

### 4.2 The size of a goal

A metric that adds up over goals must say how much each goal weighs. State-set and sequence
goals therefore carry a *volume* $\mu$, a positive number. A volume is not a probability: a
metric integrates over the goals with their volumes and does not average over a distribution of
goals. A large volume means that the goal stands for much, not that it is likely. Volumes add up
when goals are merged: "be in the kitchen or the hall" stands for as much as the two goals
together. The volume of a state-set goal is given with the goal set.

### 4.3 Sequence goals and the yardstick

A sequence goal is a list of *cells*, regions of states, $(c_1, \dots, c_n)$. It is reached if
the next $n$ waypoints lie in $c_1, \dots, c_n$ in this order; if a waypoint falls outside the
next cell, the goal is lost. The *trajectory goal set* of a model contains every finite list of
cells of positive weight, with the volume

$$
\mu(c_1, \dots, c_n) = \prod_{i=1}^{n} \frac{\Psi(c_i)}{p_0} ,
$$

where $p_0 > 0$, the *yardstick*, is the weight of a cell of volume one; the empty list has the
volume 1. One way to see the product: if $\Psi$ counts the fine situations that a cell lumps
together, a list of cells stands for all the fine courses of events through those cells, and a
cell of twice the weight doubles their number at its step. Only the ratio $\Psi/p_0$ matters.

The cells and $p_0$ belong to the goal set, a part of the modeller's beliefs, while $\Psi$
belongs to the world model. That the cells need not form a partition is a [proposal]. The choice
of cells matters: with coarser cells the sum over goals of Section 8.3 comes out differently
[checked].

*Example.* Take the rooms as cells and $p_0 = 6$. Every room has $\Psi = 6$, so every list of
rooms has the volume 1. The goal (hall, garden) means: after the next minute Ann is in the
hall, after the one after it in the garden. The goal (kitchen, garden) cannot be reached, since
kitchen and garden are not adjacent.

### 4.4 Capability at most volume

A capability for a goal of volume 1 is a discounted probability, so at most 1. The counterpart
for any volume is the named property *capability at most volume*: no goal is reached with a
capability above its volume. For a state-set goal it is asked at the states outside the target,
since inside the target the capability is 1 by definition.

For sequence goals it follows from a condition on a model of the finest level of detail, whose
single states serve as cells: the *landing bound*, which asks that from every waypoint, whatever
the players do, the probability $q(x' \mid x)$ that the next waypoint is the state $x'$ be at
most $\Psi(\lbrace x' \rbrace)/p_0$. In words, no single next situation is more certain than its
weight in yardsticks. Under this bound, with no value beyond the exits, discount weights at most
1 and the one-target-at-a-time assumption of Section 5.2, every sequence has a capability of at
most its volume [checked].

*Example.* $M_0$ breaks the landing bound: Ann reaches the single round state (garden, open, 1)
with probability $9/10$, above $\Psi/p_0 = 1/6$. But $M_0$ is not a model of the finest level,
and with the rooms as cells every volume in it is 1, so capability at most volume holds anyway.

### 4.5 Aims

To say what someone does while pursuing a sequence goal, one needs to know which cell is the
current target. The cells of a sequence goal are therefore its *aims*, in order, and a
state-set goal has one aim, its target. An aim of the human $h$ is written $\alpha_h$
[proposal]. Section 5 attaches beliefs about behaviour to aims, not to whole goals.

## 5. The modeller's beliefs about behaviour

A world model says what each player *can* do. A metric of power also needs to know what the
players *will* do: whether Ann can reach the garden depends on what Ann does, and on what
everybody else does meanwhile.

### 5.1 Open and believed behaviour

The user ruled that "a robot models other robots the same ways it models humans". The
specification reads this as drawing the line between the modeller's own movers and everybody
else [reading]:

- The behaviour of the modeller's **own movers** is open. It is written $\pi_r$ (r for robot):
  a *policy*, a rule giving for each information state a law of the action. It is called the
  *open policy* and is an argument of every metric, since the point of a metric is to compare
  the robot's possible policies. For the analyst, the own movers are those whose policies the
  analyst varies.
- The behaviour of all other players, humans and other robots alike, is **believed**; they are
  the *believed players*. Chance and the ambiguity agent are not players and are not believed:
  chance is in the world model, and how ambiguity is resolved is a rule of each metric.

### 5.2 The record

Beside each world model, the modeller holds a *record* of its beliefs:

1. which movers are its own;
2. the *relevant humans*, those whose power counts, as a function of the state, since who is a
   human, and who is present, may change;
3. for each human, a goal set (Section 4);
4. for each human $h$ and each aim $\alpha_h$ of each goal of $h$, a believed behaviour
   $\pi_H(\alpha_h)$ of all believed players together while $h$ aims at $\alpha_h$;
5. one believed behaviour $\pi^0_H$ of all believed players that is not conditioned on any
   goal.

The letter $H$, for humans, follows the paper, although the believed players may include other
robots. That there is one record for each model of a modeller is a [reading].

**Behaviour given an aim.** $\pi_H(\alpha_h)$ covers $h$ itself and all other believed players,
who may react to what $h$ aims at, as in adversarial situations. For an aim that $h$ does not in
fact have, it is a belief about what would happen if $h$ had it. For a sequence goal, the
behaviour while the next target is $c_1$ does not depend on the targets after $c_1$: this is the
*one-target-at-a-time assumption*, in the user's words "a very convenient but not perfectly
realistic assumption", "justified by the extreme simplification it allows". Every statement that
rests on it names it.

**Behaviour without a goal.** $\pi^0_H$ is what the modeller expects when it does not ask what
any one human wants. It generates the futures along which power is added up over time
(Section 8.5).

**No required relation between the two.** The record asks no constraint between the $\pi_H$ and
$\pi^0_H$. For example, $\pi^0_H$ need not be an average of the $\pi_H$ over goals; a statement
that needs a relation names it (Section 5.4).

*Example.* In $M_0$ the own mover is the robot, and Ann is the one believed player and the one
relevant human. Say the robot believes:

- Ann aiming at the garden walks towards it every minute, from the kitchen into the hall and
  from the hall through the door; at a shut door Ann tries but does not get through;
- Ann aiming at the kitchen, or the hall, likewise walks towards it;
- Ann without a goal in view stays with probability $1/2$ each minute, and otherwise walks
  towards one of the neighbouring rooms, each equally likely; the garden counts as a neighbour
  of the hall even when the door is shut.

These are beliefs of the robot, not facts about Ann; another modeller may hold others.

### 5.3 Choices made together

When several believed players choose in the same event, the belief is one law of their *joint*
action, given the tuple of their information states, and it may be correlated. That it reads
only the believed players' information states is a [reading]. The reason for allowing
correlation: a coarse model may not describe how agents coordinate (a glance, a word), and then
their choices are correlated in the model. Only in the analyst's finest model must choices be
uncorrelated; the user's reason is that this model is taken as the full reality.

*Example.* Ben, a guest, is in the hall with Ann. Each chooses to stay or to go to the kitchen.
The robot believes that they move together: both go or both stay, each with probability $1/2$.
Each goes half of the time, but the joint law is not the product of the two halves, which would
give each of the four combinations the probability $1/4$.

**How hidden sub-moves carry a correlated law** [proposal]. Section 3.5 writes a simultaneous
choice as sub-moves one after another, say Ann's first, then Ben's, neither seeing the other's.
For a correlated law, the law of Ben's sub-move must depend on Ann's. The specification proposes
that each player's information state keeps a *trace* of the player's own sub-move in the current
event, and of nobody else's. The believed law of Ben's sub-move reads the tuple of information
states, so it can be the law conditional on Ann's trace: if Ann went, Ben goes; if Ann stayed,
Ben stays. Ben sees nothing of Ann's choice; only the belief reads the trace, and Ann chose
before the trace existed. The alternative is one joint draw for the whole round by a single
mover that stands for Ann and Ben together; it needs no trace, but a player that stands for
several people is a blind spot for the power of each (Section 6.3).

### 5.4 Named properties of behaviour, and the paper's setting

Statements that need a relation between believed behaviours name it [proposal]. Here *the
others* of a human $h$ are all movers except $h$: the other humans and robots, the modeller's own
movers, chance and the ambiguity agent.

- *The others ignore the aim*: the marginal law of what the others do in an event is the same
  under every aim of $h$.
- *The others act as without a goal*: that law is the one under $\pi^0_H$ (this implies the
  first).
- *Uncorrelated*: at each draw, a player's choice depends only on its own information state.

The paper's formula for a capability combines a policy of $h$ for the goal with one policy of
the others that does not depend on it. In the framework, the paper's setting is the case in
which the others ignore the aim and, as the specification adds [proposal], the behaviour is
uncorrelated, for the goals of every human who is relevant somewhere. Ignoring the aim alone is
not enough [one route]:

*Example.* Let Ann's goal be "Ann and Ben both in the kitchen", with both in the hall. Under
this aim the robot believes, as above, that both go or both stay, each with probability $1/2$.
Under another aim of Ann it believes that one goes and one stays, each way with probability
$1/2$. Ben goes half of the time under both aims, so the others ignore the aim. Yet the goal is
reached in the coming minute with probability $1/2$ under the joint law, and $1/4$ under the
product of the two marginal laws, which is what the paper's formula would compute.

### 5.5 Using a model with beliefs

A believed behaviour must be *legal*: it puts probability only on actions in the menu, and adds
up to one wherever the model asks the players to choose. A model is *closed*, made into a random
process, by letting the own movers follow $\pi_r$ and the believed players follow
$\pi_H(\alpha_h)$ or $\pi^0_H$, as the metric requires [proposal].

## 6. Several models of one modeller

### 6.1 Coarse and fine, wide and narrow

A robot cannot afford one detailed model of everything. It typically holds an almost global but
coarse model, and beside it narrower models that are ever finer and are updated often. Two
models may overlap in part without either containing the other. That no model is assumed to
cover everything is a [reading].

*Example.* Beside $M_0$ the robot holds $M_1$, "the hall, ten seconds at a time". $M_1$
describes in detail one move of $M_0$: the wind's move in a minute in which Ann, in the hall,
heads for the garden and the robot has left the door open. The hall has three positions in
$M_1$: the kitchen end, the middle and the door end. The time unit $u_1$ is ten seconds, and a
step takes one or two units; $M_1$ counts the units left in the minute, and allows a step of two
units only while two are left. $M_1$ ends when Ann leaves the hall, into the garden or the
kitchen, or when the minute is over. These are its exits.

### 6.2 Links

How two models fit together is described by a *link*. Links are designed at a later stage
[open]; the specification shows only that one shape covers all the cases met so far
[proposal]. A link says:

- which states of the two models can describe the same situation (the *correspondence*);
- at which exits of one model the other takes over, and where: the *exit map* $\varphi$;
- where the finer model starts when the coarser one reaches a state, or chooses an action, that
  the finer one describes: the *entry law*. It belongs to the link, not to either model, and may
  depend only on what the coarse model records.

Putting the finer model in the place of the coarse step it describes, so that one model
results, is called *splicing* it in.

*Example.* The exit map sends "Ann passes the garden door" to the round state at the end of the
minute with Ann in the garden and the door as it is then; "Ann enters the kitchen" and "the
minute is over" go to the round states with Ann in the kitchen or the hall. An exit in the
middle of the minute is thus sent to a state at its end, as if Ann stayed put until then: $M_0$
has no states in between. The earlier time is not lost, since it enters the discount
(Section 9.6). The entry law says where in the hall Ann is when the minute starts. $M_0$ does not
record where Ann came from, so the entry law cannot use it; say it puts Ann at the kitchen end,
the middle and the door end with the probabilities $1/4$, $1/2$ and $1/4$.

### 6.3 Blind spots

Every model is silent somewhere. Its *blind spots* are what happens beyond its exits, what
happens inside the steps that it skips, what happens inside a player that stands for several
people, and the power of people whom the model leaves to chance. A metric needs numbers there,
for example the capability of a goal from an exit onwards. They come from a finer model of the
same modeller where it has one, and otherwise from the modeller's own estimate, possibly only a
lower and an upper value. They are held next to the metric, not in any model. Which numbers a
metric needs there, and how it uses them, is part of each candidate (Section 9.6).

*Example.* What Ann can still reach after the two minutes of $M_0$ is a blind spot, and so is
the inside of each minute, which $M_1$ describes for one case.

### 6.4 When two models disagree

Two models of one modeller that describe a common part of reality are separate beliefs. Nothing
requires them to agree, and a metric that reads both says which one it uses where. To compare
them one needs the *summary* of the fine model: what it says in the coarse model's terms, for
example the probabilities with which it ends in each coarse state. Two named special cases may
be required later:

- *consistent*: the coarse description of the common part is exactly the summary of the fine
  one;
- *contained*: the coarse description is a set of possibilities, the moves of the ambiguity
  agent, and the summary of the fine one is one of them.

These are not fixed design: like other properties of models, they are candidates for axioms
(Principle 1). The user ruled this for the descriptions of the world and for the weights on
states. That it holds for everything else two models both have (durations, goal sets, relevant
humans, beliefs) is a [reading], and so is the form it takes for goal sets: the volumes of the
fine goals that merge into one coarse goal add up to its volume.

*Example.* In $M_0$ Ann, heading through the open door, reaches the garden with probability
$9/10$ and stays in the hall with $1/10$. Suppose $M_1$, with the same beliefs and the same
choice of the robot, gives $0.88$ for the garden, $0.10$ for the hall and $0.02$ for the
kitchen (Ann turns back for something forgotten). The two models are not consistent, and both
are allowed. They would be contained if $M_0$ held a set of landing laws that includes this one.

## 7. Metrics in general

### 7.1 What a metric is, and what an evaluation takes

A *metric* assigns numbers to the states of a model: for example, how able a human is, at a
given state, to reach a given goal, or how much power all humans have from that state on. It is
defined for one modeller's models and may read several of them; the specification writes out
the case of one model. Once its arguments are given, a metric is a function of the state. The
arguments are [proposal]:

1. the model: the world model and the modeller's record;
2. the open policy $\pi_r$;
3. the metric's parameters, among them its rule for discounting, if it discounts;
4. the numbers at the blind spots of the model, in the form that the metric fixes
   (Section 9.6);
5. for metrics that add up over humans, whose power counts, as a function of the state; by
   default the record's relevant humans.

Two things are deliberately not arguments common to all metrics: the belief about the present
state and the treatment of ambiguity.

### 7.2 Not knowing the present state

A robot often does not know which state is the present one. Its *belief* about the present
state is a law on the states of one of its models, one belief for each model, held by the robot
beside its models. A metric stays a function of the state; what to do when the state is not
known is a rule of the robot's decision procedure, and such rules too are candidates to be
constrained by axioms (Principle 1).

For quantities that are linear in the law of the start state, the value at a belief $b$ is
forced. For a capability it is the mean over $b$. For the paper's long-term power $L$, which is
$-\log_2$ of a mean (Section 8.5), it is

$$
L(b) = -\log_2 \sum_{x} b(x) 2^{-L(x)} ,
$$

not the mean of $L$ [reading]. For individual and aggregate power no value at a belief follows,
and what a rule for them needs is not designed [open]. Two named properties may be required
[reading]: the belief lies within one information state of the robot, so that the model does
not let the robot see more than it knows now; and the beliefs of one robot in two of its models
are consistent, the coarse belief being the image of the fine one under the map that sends each
fine state to the coarse state describing the same situation.

*Example.* Just switched on, the robot does not know whether Ann is in the kitchen or the hall;
its belief gives each probability $1/2$. Ann's capability at this belief is the mean of the two
capabilities. In $M_0$ the robot sees Ann's room, so this belief does not lie within one
information state: averaging over it treats the robot as knowing the room already at its first
choice, an approximation, and named as one.

### 7.3 Ambiguity

Where a model holds only a set of possibilities, the moves of the ambiguity agent, a metric needs
a rule: the worst case, the best case, both as a bracket, or another. No rule is fixed, and
which rule each power metric uses stays open by decision; the user: "some metrics/policies do it
differently than others". That no rule is common to all metrics, each metric and each policy
stating its own, is a [reading].

*Example.* If the wind were a move of the ambiguity agent, the worst case would shut the door
every time, the best case never; a bracket keeps both values.

### 7.4 Discounting

A candidate metric may or may not discount, that is count a value reached later as worth less.
The paper's candidate does, with a factor $\gamma_h$ in the capability and a factor $\gamma_r$
in long-term power. Where a metric discounts, the discounting lives in the metric, never in a
model. Such a metric has a *discount rate* $\omega$ per unit of real time, and the discount
weight of a move with the duration $D$ is [proposal]

$$
w(m) = \mathbb{E} \left[ e^{-\omega D} \right] .
$$

In a model with the time unit $u$, a move of one unit has the factor $\gamma = e^{-\omega u}$.

- **The same rule in all models of a modeller.** The rate is per unit of real time, so it serves
  all models; the factor of each model follows from it. In the words of ruling 20, "a metric is
  not free to discount differently in different models of one robot".
- **Rates may depend on the human and the state.** The paper's candidate has two rates, one for
  the robot and one for all humans alike; other candidates may differ. The user: "this should
  stay flexible". How a rate that depends on the state, read at a coarse state, relates to the
  rates at the finer states it summarises is a consistency requirement for later [reading].
- **Without exponentials.** The library computes exactly, over a general ordered field such as
  the rational numbers, which has no exponential function. For a clock of constant rate
  $\lambda$ the weight is $\lambda/(\lambda + \omega)$ and needs none; a fixed length of time,
  as in a fixed duration, does. There the factors are supplied with the metric and tied: if $a$
  units of one model last as long as $b$ units of another, then $\gamma_1^a = \gamma_2^b$
  [proposal].

*Example.* If $\gamma_0 = 0.9$ per minute in $M_0$, then in $M_1$, with ten-second units,
$\gamma_1 = 0.9^{1/6} \approx 0.983$, so that $\gamma_1^6 = \gamma_0$.

## 8. The power metrics of the paper

This section gives the candidate metrics that the user wants examined first: equations (1) to
(5) of the paper, with the paper's behaviour of the humans replaced by the believed behaviours
of Section 5.

### 8.1 The first domain

A *domain* is a class of models on which a statement is made. The paper's equations are stated
for the *first domain*. Its models run in rounds in which the robot and the humans choose at the
same time and then chance moves; every round takes one time unit. Goals are sets of round
states, each of volume 1. The same humans count at every state. Play simply ends at the terminal
states: there are no exits. The paper's own setting is a part of this domain, in which in
addition the others ignore the aim and, as the specification adds [proposal], the behaviour is
uncorrelated (Section 5.4).

*Example.* $M_0$ with Ann's three state-set goals is a model of the first domain once its round
states with no minute left are read as the end of play. Nothing is counted beyond them: values
there are 0, so a capability is 1 at such a state if it lies in the target and 0 otherwise.
Section 9 returns to what is lost by this. With the sequence goals of Section 4.3, $M_0$ lies
outside the first domain.

### 8.2 Equation (1): the capability of a goal

The capability $C_h^{g}(s)$ of the human $h$ for the goal $g$ at the state $s$ is the discounted
probability that $g$ is reached, if $h$ pursues $g$ and everybody behaves as believed: 1 if $s$
lies in $g$, 0 at a terminal state outside $g$, and otherwise $\gamma_h$ times its expected value
one round later:

$$
C_h^{g}(s) = \mathbf{1}(s \in g)
  + \mathbf{1}(s \notin g \cup S^{\top}) \gamma_h \mathbb{E} \left[ C_h^{g}(s') \right] .
$$

Here $\mathbf{1}$ is 1 if the condition holds and 0 otherwise, $S^{\top}$ is the set of terminal
states, and $s'$ is the round state after the next round, with the robot following $\pi_r$, the
believed players following $\pi_H(g_h)$ for the goal $g = g_h$ of $h$, and chance. The value 1
in the target says that the goal is reached at the first round state in it, the present state
included; in the first domain every round ends at a waypoint, so this agrees with Section 4.1.
By ruling 30 this convention is the candidate's choice.

*Example.* Take $\gamma_h = 0.9$, Ann in the hall with the door open and two minutes left,
pursuing the garden, and three policies of the robot.

- It leaves the door as it is. Ann gets through with probability $9/10$; otherwise the door is
  shut and stays shut: $C = 0.9 \cdot (0.9 \cdot 1 + 0.1 \cdot 0) = 0.81$.
- It opens the door whenever it is shut. After the wind Ann has a second chance, worth
  $0.9 \cdot 0.9 = 0.81$ one minute later: $C = 0.9 \cdot (0.9 + 0.1 \cdot 0.81) = 0.8829$.
- It shuts the door: $C = 0$.

### 8.3 Equation (2): individual power

The individual power of $h$ adds up the capabilities of all goals of $h$, each raised to the
power $\zeta$, and takes the logarithm to base 2:

$$
I_h(s) = \log_2 \sum_{g} C_h^{g}(s)^{\zeta} .
$$

With $\zeta > 1$, for the same total of capabilities, concentrating them on fewer goals gives
more power: one goal at $C = 1$ counts for more than two at $C = 1/2$. With volumes $\mu(g)$
the sum becomes an integral over the goal set, in which a goal contributes
$\mu(g)^{1-\zeta} C_h^{g}(s)^{\zeta}$, that is $\mu(g)$ times $(C_h^{g}(s)/\mu(g))^{\zeta}$. The
motive: if a goal is merged from parts whose capabilities are in proportion to their volumes,
it contributes exactly what the parts contribute together [checked]. With volume 1 for every
goal this is the sum above.

For the trajectory goal set the sum is infinite, but with finitely many cells, $\zeta > 0$ and
no value beyond the exits only finitely many terms are not zero: play ends after finitely many
moves, so a list longer than the events left cannot be completed and has capability 0.

*Example.* With $\zeta = 2$ and Ann's three goals: Ann is in the hall, so $C = 1$ for the hall;
the kitchen is reached in the first minute, $C = 0.9$. If the robot reopens the door,
$I = \log_2 (1 + 0.81 + 0.8829^2) \approx 1.373$; if it leaves the door, $I \approx 1.302$; if it
shuts it, $I = \log_2 1.81 \approx 0.856$.

### 8.4 Equation (3): aggregate power

The aggregate power combines the individual powers of the humans whose power counts, so that the
least powerful weigh most; the parameter $\xi > 0$ sets how strongly:

$$
P(s) = -\log_2 \sum_{h} 2^{-\xi I_h(s)} .
$$

With one human, $P = \xi I$.

### 8.5 Equation (4): long-term power

Along a course of future states $s_t, s_{t+1}, \dots$, each state contributes $2^{-\eta P}$, a
measure of powerlessness, discounted by the robot's factor $\gamma_r$ per round. The sum is
raised to the power $\rho$, averaged over the possible courses, and turned back by $-\log_2$:

$$
L(s_t) = -\log_2 \mathbb{E} \left[
  \left( \sum_{t' \ge t} \gamma_r^{t'-t} 2^{-\eta P(s_{t'})} \right)^{\rho} \right] .
$$

The courses are drawn with the robot following $\pi_r$, the believed players following
$\pi^0_H$, and chance. The parameter $\eta$ expresses aversion to inequality of power over time,
and $\rho$ aversion to uncertainty. The paper calls $-\log_2$ of the sum along one course the
*trajectory-specific power*. It is convenient to write $V = 2^{-L}$, the expectation itself.

### 8.6 Equation (5): the robot's policy

The robot chooses each action $a$ with a probability that grows with the long-term power to be
expected after it, $Q_r(s, a) = -\log_2 \mathbb{E} [ 2^{-L(s')} ]$, the more sharply the larger
$\beta_r$; that is, $\pi_r(s)(a) \propto 2^{\beta_r Q_r(s, a)}$, or

$$
\pi_r(s)(a) \propto \left( \mathbb{E} \left[ 2^{-L(s')} \right] \right)^{-\beta_r} ,
$$

where $s'$ is the state after the round in which the robot takes $a$, with the believed players
following $\pi^0_H$. This is a rule of decision, not a metric, and one candidate among others,
to be constrained by axioms like the metrics (Principle 1).

**The circle that is not one.** A metric takes $\pi_r$ as an argument, and (4) uses it; yet (5)
defines $\pi_r$ from $L$. There is no circle: (5) gives $\pi_r$ at $s$ from $L$ at the states that
follow $s$, which depend on $\pi_r$ only at later states, of lower rank. So both are computed
backwards along the rank: at a terminal state $L$ is known; at any other state, once $L$ is
known at every state that can follow, (5) gives $\pi_r$ there and (4) then gives $L$.

### 8.7 The parameters

The metrics have the parameters $\gamma_h$ and $\gamma_r$ (in general two discount rates),
$\zeta$, $\xi$, $\eta$ and $\rho$; the decision rule has $\beta_r$. None of them is part of a
model. The paper takes $\gamma_h$ and $\gamma_r$ strictly between 0 and 1, $\zeta > 1$ (arguing
for $\zeta = 2$), and $\xi, \eta, \rho, \beta_r > 0$. It also uses the limit of an infinite
$\beta_r$, in which the robot takes an action of the largest $Q_r$; only there can actions tie,
and a *tie rule* is needed, by default the uniform law on the best actions.

### 8.8 Beyond the first domain

For general models the specification writes only (1) and (2) [proposal]. Let $w(m)$ be the
discount weight of the move $m = (x; e, y, a, x')$, and let $\mathrm{hit}(m) = 1$ if $m$ ends an
event and lands in the target, and 0 otherwise. Write $B(x)$ for the *value below the target*:
the value of the goal at $x$ if arriving at $x$ does not count. At a terminal state $B$ is the
number given there; at any other state,

$$
B(x) = \mathbb{E} \left[ w(m) \left( \mathrm{hit}(m) + (1 - \mathrm{hit}(m)) B(x') \right) \right] ,
$$

the expectation being over the next move, with the own movers following $\pi_r$, the believed
players following $\pi_H(\alpha_h)$, and chance. The capability is 1 in the target and $B$
outside it. So a target state entered by a sub-move does not end the pursuit: what counts there
is $B$. In the first domain every move into a round state ends an event, and this reduces to
(1). Equation (2) becomes the integral over the goal set with its volumes, and sequence goals
are pursued aim by aim. The general forms of (3) to (5) are not written; in particular it is not
decided how the sum of (4) reads the durations of moves [open].

## 9. The method: candidates and axioms

### 9.1 Candidates and axioms

The project does not fix a metric by decree (Principles 1 and 2). It states *candidate* metrics
and *axioms*, properties that candidates may or may not have, and proves which candidates
satisfy which axioms. The user, to those writing the specification: "as always, that is not
anything we specify upfront but let emerge from axioms. you may at most propose several axioms
and candidates". So wherever the specification fixes how a metric behaves, rather than what a
model contains, the choice is a candidate's or a proposed axiom.

### 9.2 The paper's axioms

The paper characterises five quantities, the four of Section 1.1 and the trajectory-specific
power, by 35 axioms: (C1) to (C6) for the capability, (I1) to (I7) for individual power, (P0) to
(P8) for aggregate power, (T1) to (T8) for trajectory-specific power and (L1) to (L5) for
long-term power. They are stated first for models without exits. That each quantity reads only
what the one below it delivers is itself one of the axioms ((I1), (P0), (T1), (L1)), not built
into the definitions. Axiom (C1) says, among other things, that the other humans' behaviour "is
averaged over all possible goals"; it is formalised without this clause, since the believed
behaviour takes its place. The others are to be formalised as printed [proposal], in Lean at a
later stage [open].

### 9.3 Cutting a model, and replacing a part of it

When a model stops at an exit, or skips a step, what numbers must a metric be given there so
that the result is the same as if the model went on? Two axioms make this precise. The user
asked for the truncation axiom; the refinement axiom and the exact wordings are [proposal].

A *part* of a model is a set of states, with the states at which play enters it and those to
which play leaves it; together these are its *boundary*. Its *response* maps the numbers at the
states where play leaves to the quantities at the states where play enters.

- **Refinement axiom.** The quantities outside a part depend on the part only through its
  response. So a coarse evaluation that is given the right numbers for a skipped step agrees with
  the evaluation of the model in which a finer model of the step is spliced in.
- **Truncation axiom.** The special case of refinement in which the part is everything beyond a
  cut and play does not come back: the quantities before the cut follow from the model cut
  there, together with the metric's own quantities at the cut, as they are in the full model.

What may be handed across matters. If anything were allowed, both axioms would hold trivially:
the datum could be the whole rest of the model. Even one real number per state would not be a
restriction, since one real number can carry any finite list of numbers, for example by
interleaving their decimal digits. Following Principle 4, the user fixed the datum: the metric's
own quantities at the boundary states, as they are in the full model; for the paper's candidate,
the capabilities and $V = 2^{-L}$.

*Example.* Cut $M_0$ after the first minute, with the robot reopening the door. The capability
for the garden after the wind, $0.81$ as computed in the full model, is handed across. The cut
model then gives $0.9 \cdot (0.9 + 0.1 \cdot 0.81) = 0.8829$ at the start, as the full model
does.

### 9.4 Why the value below the target is handed across

At a boundary state in the target that is entered by a sub-move, the capability, 1, does not
report what follows, while the value below the target $B$ of Section 8.8 does. So the
specification hands $B$ across a boundary, not $C$ [proposal]. That $B$ counts as one of the
metric's own quantities is a [reading].

*Example.* In a variant of the house, Ann's step onto the doorstep, which belongs to the garden,
is a sub-move inside a minute, and the minute ends with a move of discount weight $1/2$. In one
model that move leaves Ann in the garden; in another the wind blows Ann back into the hall,
where play ends. At the doorstep $C = 1$ in both, but the capability one move earlier is $1/2$
in the first and 0 in the second. A cut at the doorstep that hands across $C$ cannot tell the two
apart; $B$, which is $1/2$ and 0, can [proved on paper]. In the first domain every move into a
round state ends an event, so $B$ is never needed there [proved on paper].

### 9.5 A theorem on the exponent $\rho$

**Theorem** [proved on paper; checked]. Let the other parameters be arbitrary.

1. If $\rho = 1$ or $\rho = 0$, the candidate (1) to (5) satisfies both axioms on the first
   domain. The capability in its general form (Section 8.8) satisfies both on every domain of
   models whose play ends, with $B$ in the datum.
2. If $\gamma_r > 0$ and $\rho$ is neither 0 nor 1, the truncation axiom fails for $L$ on every
   domain that contains a few simple models of the first domain: one human whose one goal
   contains every state, one action for the robot and one for the human, one chance move with a
   probability strictly between 0 and 1, and deterministic courses of two, three and four
   states. It fails for the policy (5), and for whatever reads the policy from (5), if in
   addition $\beta_r \neq 0$ and the domain contains a model in which the robot has a choice.
   With $\pi_r$ given as an argument, (1) to (3) satisfy both axioms for every $\rho$, since
   they do not read $L$.
3. If $\gamma_r = 0$, both axioms hold for every $\rho$.

*Why.* Call a metric *local* if its value at each state is a function of the model's data there
and of its values at the states that can follow. A local metric satisfies both axioms: given the
values at a cut, the values before it are fixed by working backwards along the rank, the same
in the full and in the cut model; for a part, the response takes the place of the values at the
cut. For $\rho = 1$, $V$ is local: at a state that is not terminal,

$$
V(s) = 2^{-\eta P(s)} + \gamma_r \mathbb{E} \left[ V(s') \right] .
$$

For $\rho = 0$, $L$ is 0; for $\gamma_r = 0$, $L$ reads $P$ at $s$ alone. For other $\rho$ the
expectation of a power of a sum does not split in this way, and the strict Jensen inequality
gives a counterexample.

*The smallest counterexample.* Take $\rho = 2$ and, for simple numbers, $\gamma_r = 1$ (the
theorem needs only $\gamma_r > 0$; the check also used $1/2$ and $9/10$). One human's one goal
contains every state, so every state contributes $2^{-\eta P} = 1$ and the sum along a course is
its number of states. In model $M$ play goes $s_0 \to s_1$ and then along a course of 3 states
from $s_1$. In model $M'$ it goes $s_0 \to s_1$ and then, by chance, along a course of 2 states
with probability $7/12$ or of 4 states with probability $5/12$.

- At $s_1$ the models agree: $V(s_1) = 3^2 = 9$ in $M$, and
  $\frac{7}{12} \cdot 2^2 + \frac{5}{12} \cdot 4^2 = 9$ in $M'$.
- Cut at $s_1$, both become the same model, $s_0 \to s_1$ with $s_1$ terminal, with the same
  datum $V(s_1) = 9$. If the truncation axiom held, $V(s_0)$ would be the same in both.
- It is not: $V(s_0) = (1 + 3)^2 = 16$ in $M$, and
  $\frac{7}{12} \cdot 3^2 + \frac{5}{12} \cdot 5^2 = \frac{47}{3}$ in $M'$.

*The policy.* Take also $\beta_r = 1$, $\xi = \eta = 1$ and any $\zeta > 0$. Before $s_0$ add a
state $r$ at which the robot chooses: action $a$ leads to $s_0$, action $b$ to a terminal state
$z$. The human has the goals "every state" and "reach $z$"; at $z$ both are reached, so
$P(z) = 1$ and $V(z) = (1/2)^2 = 1/4$. After $a$ the value is $V(s_0)$, 16 in $M$ and $47/3$ in
$M'$. By (5) the robot takes $b$ with probability $4/(4 + 1/16) = 64/65$ in $M$ and
$4/(4 + 3/47) = 188/191$ in $M'$, although the data at the cut agree.

The robot here strongly prefers to end play at $z$. The reason is in (4): it adds up
powerlessness $2^{-\eta P}$ along the future, with $\gamma_r = 1$, so a shorter future has less to
add up. At $z$ one state contributes $1/2$; after $a$ three to five states contribute 1 each.
How the paper's candidate values the end of play is listed among the open questions
(Section 11.3); the example shows only that it can favour a shorter future.

Whether to accept $\rho = 1$ is question 1 of Section 11.1 [open].

### 9.6 What the axioms say about the numbers at blind spots

Which numbers a metric needs at a blind spot, and how it uses them, is part of each candidate.
Three forms are proposed [proposal].

- **The replacement.** For a skipped step, a pair $(c^{\ast}, K^{\ast})$. Here $c^{\ast}$ is what
  the metric gains inside the step; for a capability, the discounted probability that the goal is
  reached there. $K^{\ast}$ is a *discounted landing law*, a measure of total mass at most 1
  that says with which weight the step ends where. It replaces both the coarse landing law and
  the discount weight of the step, and may put weight on states to which the coarse landing law
  gives probability 0.
- **The factor.** A weight on each outcome of the coarse landing law: the replacement in which
  $K^{\ast}$ puts no weight outside the outcomes of the coarse law.
- **Moments.** For a whole number $\rho \ge 2$, the expected powers of the future sum up to the
  $\rho$-th, at each exit; this restores a version of truncation [one route].

With the replacement, the value below the target is computed with the pair in place of the
model's own step, which is the pair with $c^{\ast} = 0$ and $K^{\ast}$ the landing law times the
discount weight:

$$
B(x) = c^{\ast} + \sum_{x'} K^{\ast}(x')
  \left( \mathrm{hit}(m) + (1 - \mathrm{hit}(m)) B(x') \right) ,
$$

with $m$ the move from $x$ to $x'$, averaged over the draws and actions at $x$ as in Section 8.8.

**Results.** For metrics that are linear in the numbers at the boundary, such as the
capability, the refinement axiom forces the replacement: the response of a part is then an
affine map, and $(c^{\ast}, K^{\ast})$ is exactly its data [proved on paper]. Three cases of
several models were worked out for such metrics:

- *A fine model beneath one coarse step.* Computing with the pair taken from the fine model, or
  with the fine model spliced in, gives the same values [checked], provided the moves by which
  play leaves the fine model carry the waypoint flag of the coarse step (the *splice
  convention* [proposal]).
- *A fine model of a region of a coarse one, over two levels*, as the user described: a
  long-term, wide model and a short-term, narrow one. The sum over sequence goals of individual
  power, computed in the fine model with the coarse model's values at its exits, equals the sum
  over all sequences listed one by one [checked]; the rest is [one route].
- *Two models side by side*, each taking over from the other at some exits. With $v$ the values
  at the hand-over states, $d$ what is gained between one hand-over and the next, and $W$ the
  discounted weights from one hand-over state to the next, a linear quantity solves
  $v = d + W v$. This has exactly one solution if play is finite across the models, or if the
  powers $W^n$ tend to 0 [checked].

What the axioms force for metrics that are not linear, such as (2) and (3), is not examined
[open].

*Example.* Take the minute of Section 6.1, with the goal "be in the garden". $M_0$'s own step
gives the garden $0.9 \cdot 0.9 = 0.81$ and the hall $0.9 \cdot 0.1 = 0.09$. Suppose $M_1$,
discounting by $\gamma_1 = 0.9^{1/6}$ every ten seconds, ends in the garden, the hall and the
kitchen with the probabilities $0.88$, $0.10$ and $0.02$ of Section 6.4, after mean discounts of
$0.9545$, $0.9$ and $0.95$: Ann reaches the garden on average before the minute is over, and the
hall exit comes exactly when it is over. Then $K^{\ast}$ gives the garden $0.84$, the hall
$0.09$ and the kitchen $0.019$, and $c^{\ast} = 0$. The capability at the start of the minute is
$0.84 + 0.09 C_{\mathrm{hall}} + 0.019 C_{\mathrm{kitchen}}$, the two capabilities being those
at the round states where the minute ends. The factor form cannot express this, since $M_0$
gives the kitchen probability 0. The numbers are illustrative.

## 10. Who is counted when people are born or die

The paper does not consider a changing population, so its candidate is defined only on models in
which the same humans count at every state. Which humans count is an argument of the metrics that
add up over humans, a function of the state. A candidate for a changing population must say, in
addition, which of the humans named by that argument it sums at which state; that this choice is
made among the humans the argument names is a [reading]. The user named three candidates:

- **Everyone ever**: "always sum over all humans, whether alive or not (dead humans having only
  one action, passing)".
- **Alive then**: "sum over all humans alive at the state the sum is taken".
- **Alive now**, in paraphrase: compute long-term power at $s$ from aggregate power summed over
  the humans alive at $s$, not at the later state. The user's motive for such a rule: to avoid
  problems of population axiology, such as repugnant conclusions, long-term power need not depend
  on the future power of humans not yet born.

*Example.* Ben is born, so to speak, at the start of the second minute. In an evaluation at the
start, "everyone ever" counts Ben at every state, with the single action "pass" before the
birth; "alive then" counts Ben in the sums at the later states; "alive now" does not count Ben.

Under "everyone ever" the power of a human who is not alive is not settled: if all its
capabilities were 0, its individual power would be $-\infty$, and so would the aggregate power
[open].

Which candidate, if any, is to be used is to be governed by axioms. Four are proposed, and the
findings are worked out once by hand [proposal; one route]:

- **Dummy human**: a human alive at no state changes nothing. "Everyone ever" fails; the other
  two hold.
- **No gain from a death**: where the others do not react to it, a death does not raise
  long-term power before it. "Alive then" fails when $\eta \rho > 0$: a death removes a positive
  term from the sum in (3), so aggregate power rises; with $\eta > 0$ each term of the sum in (4)
  falls, and with $\rho > 0$ long-term power before the death rises (likewise for $\eta < 0$ and
  $\rho < 0$). The other two are not examined; the answer depends on the capability of a dead
  human.
- **The unborn do not count**: long-term power at $s$ does not depend on humans not alive at $s$.
  Only "alive now" holds.
- **Truncation** (Section 9.3), for $\rho = 1$: "everyone ever" and "alive then" hold; "alive
  now" fails where someone is born or dies between $s$ and the cut, since the continuation needs
  the sum over the humans alive at $s$, while the metric's own quantity at the cut sums over those
  alive there.

No candidate is recommended: the choice is a value judgement for the user (question 2 of
Section 11.1).

## 11. Status

### 11.1 Questions for the user

1. **Accept $\rho = 1$?** The truncation axiom holds for the paper's candidate exactly when
   $\rho = 1$, apart from the degenerate cases $\rho = 0$ and $\gamma_r = 0$ (Section 9.5).
   Either accept $\rho = 1$ for the candidates that are to satisfy the axiom, or keep
   $\rho \neq 1$ as a candidate that fails it and needs more numbers at every boundary than the
   metric's own values. Recommended: accept $\rho = 1$, and keep $\rho \neq 1$ as a candidate
   known to fail the axiom.
2. **Which axioms on who is counted?** Section 10 proposes four and shows which of the three
   candidates satisfy them. No recommendation: it is a value judgement.
3. **The trace of Section 5.3.** Within one round, a player's information state keeps a trace of
   the action the player has just chosen; only the later sub-moves of the other players read it,
   through the joint behaviour, and never the player's own choice, which comes before the trace.
   The alternative is one joint draw for the round by a mover that stands for the group.
   Recommended: the trace.
4. **The proposed principles.** Confirm or correct Principles 4 to 7, 9 and 10 (Section 2).

### 11.2 Readings and proposals

The inline marks [reading] and [proposal] are the complete list. The readings concern: whether
someone is human is read from the state (3.2); where open behaviour ends (5.1); one record per
model (5.2); what a joint law reads (5.3); no model covers everything, and agreement of data
between models (6.1, 6.4); beliefs about the present (7.2); ambiguity rules (7.3); rates across
models (7.4); the value below the target as the metric's own quantity (9.4); and who is summed
(10). The main proposals are: one duration per event and how duration laws are encoded (3.6);
cells that need not form a partition, and aims (4.3, 4.5); the trace, the named properties of
behaviour and the paper's setting (5.3, 5.4); legality and closing (5.5); the shape of links
(6.2); the arguments of a metric and the standard discount weight (7.1, 7.4); the general
capability (8.8); the refinement axiom, the wording of both axioms and the value below the
target (9.3, 9.4); the forms of numbers at blind spots and the splice convention (9.6); and the
axioms on who is counted (10).

### 11.3 Not yet worked out

- The general forms of equations (3) to (5), and how the sum in (4) reads durations (8.8).
- How the paper's candidate values the end of play: what terminal states contribute, and
  whether the candidate can reward shortening the future, as the example of Section 9.5 suggests.
- Links between models; more than two models; sequence goals and ambiguity across models; the
  choice between coarse actions with their own fine models; how a robot stores and updates its
  models, rules for updating being candidates for axioms too (6.2, 9.6).
- What the axioms force for metrics that are not linear (9.6); individual and aggregate power at
  a belief (7.2).
- Which rule for ambiguity each power metric uses, open by decision (7.3).
- The power of a human who is not alive, under "everyone ever" (10).
- Models with continuous state spaces; a robot's decision procedure beyond equation (5).
- Whether a believed behaviour may depend on the time since the previous event.
- The paper's 35 axioms in Lean, and the proofs the specification lists as owed when it is
  applied to the library.
- The specification in its current version has not yet been checked independently.

### 11.4 The plan's own design principles

The plan states technical design principles of its own. Of four of them, one part stands and
another is overtaken by rulings, to be revised in the batch:

- *One mover per move* stands, and so do simultaneous choices written as hidden information.
  Overtaken: that a correlated choice is made by a chance move drawing a recommendation for each
  player; the belief is now a joint law (Section 5.3).
- *Discounting lives inside the capabilities* stands, in the user's sense: a candidate
  capability may or may not discount, and discounting is part of a candidate, never of a model.
  Overtaken: discount weights stored with the model.
- *What the believed players can observe shapes their behaviour inside the capabilities, while
  the modeller's own uncertainty about the present is handled outside them* stands (Section
  7.2). Overtaken: the words "AI player" and "non-AI player", replaced by own movers and
  believed players.
- *Every model terminates* stands. Overtaken: numbers at blind spots as annotations of the model;
  they are held beside the metric (Section 6.3).

### 11.5 The Lean scratch, and the next step

The definitions of the specification are written in Lean in scratch files outside the library.
They build on a copy of the library's core adapted for this purpose, and some definitions stand
only in that copy. They type-check against the library as it stands, and every statement proved
there is proved completely. The library itself is unchanged. The next step is the user's review
of the specification, with this introduction; then the batch, which has not started.

## 12. Decisions and where they are used

The numbers are those of the user's rulings; the answers are the user's answers to four
questions put earlier. Unmarked statements that no row covers come from the plan.

| Decision | In one line | Sections |
|---|---|---|
| Rulings 1, 2, 7 | No discounting in a world model; discounting belongs to metrics; in assistance games a human's own discounting is part of a utility goal | 3.9, 4.1, 7.4 |
| Ruling 3 | Goals are integrated with a measure that is not a probability | 4.2 |
| Ruling 4 | Two kinds of believed behaviour: given a human's goal, and without a goal | 5.2 |
| Rulings 5, 6 | Other matters (which models may be combined into products; a term) | none |
| Ruling 8 | Goal sets and goal-conditioned behaviour are shared by several parts of the library; four kinds of goal | 4.1 |
| Rulings 9, 25 | Each modeller holds its own models, goal sets, relevant humans, beliefs and weight on states; the analyst's finest model is reality; the yardstick belongs to the goal set | 1.2, 3.8, 4.3, 5.2 |
| Ruling 10 | Each robot has its own decision procedure; a metric may read a hierarchy of models | 1.2, 7.1 |
| Ruling 11 | Models that overlap only in part must be possible from the start | 6.1 |
| Ruling 12 | The weight on states is a finite measure; a joint behaviour reads the tuple of information states; the relevant humans are a function of the state and an argument of metrics; axioms first without exits; volume 1 in the first domain | 3.8, 5.2, 5.3, 8.1, 9.2 |
| Ruling 13 | A model is a summary of a part of reality, at some coarseness | 1.2 |
| Ruling 14 | Nothing is built before the basis is right | 1.1, 11.5 |
| Ruling 15 | No constraint between two models; consistent and contained are named special cases | 6.4 |
| Ruling 16 | Numbers at blind spots are not in a model; they come from a finer model or an estimate | 3.9, 6.3 |
| Ruling 17 | A robot models other robots as it models humans; who is human may be uncertain | 3.2, 5.1 |
| Ruling 18 | A coarse model contains assumed behaviour, folded into chance, durations or ambiguity; a coarse action is a course of action | 3.9, 6.3 |
| Ruling 19 | Behaviour is believed per target: the one-target-at-a-time assumption | 5.2 |
| Ruling 20 | Durations belong to whole moves; real time is common to all models; one discount rule for all models of a modeller | 3.6, 7.4 |
| Ruling 21 | One type for all kinds of goal; volumes only for state-set and sequence goals | 4.1, 4.2 |
| Ruling 22 | The candidates are equations (1) to (5) with believed behaviours; (C1) without averaging; the paper's setting is a special case | 5.4, 8, 9.2 |
| Ruling 23 | The belief about the present state is held apart from the models; a metric is a function of the state | 7.1, 7.2 |
| Ruling 24 | The entry law belongs to the link; no rule for ambiguity is fixed | 6.2, 7.3 |
| Ruling 26 | No constraint between behaviour given a goal and behaviour without one | 5.2 |
| Ruling 27 | Discount rates are only in metrics, and may depend on the human and the state | 7.4 |
| Ruling 28 | The paper's candidate has a constant population; who is counted otherwise differs between candidates and is to be governed by axioms | 8.1, 10 |
| Ruling 29 | Truncation is to be an axiom; whether it forces the exponent 1 is to be shown | 9.3, 9.5 |
| Ruling 30 | How a metric uses numbers at blind spots, and conventions such as when a goal is reached, are candidates' choices; only candidates and axioms are proposed | 4.1, 8.2, 9.1, 9.6 |
| Ruling 31 | (a) What crosses a boundary is the metric's own quantities there. (b) A short summary for the user's review; superseded on 6 December 2026, as to length and audience, by the request for this introduction | 9.3 |
| Ruling 32 | The principles of the project, four decided and six proposed; which parts of the plan's principles stand | 2, 11.4 |
| Answer 1 | The volumes of a human's goals are given with the goal set | 4.2 |
| Answer 2 | The weight on states belongs to the world model and the yardstick to the goal set; the volume of a sequence; the contribution of a goal to individual power; capability at most volume | 4.3, 4.4, 8.3 |
| Answer 3 | Joint behaviour may be correlated, except in the analyst's finest model | 5.3 |
| Answer 4 | The agents whose joint behaviour the record holds include players whose power no metric counts; the motive of "alive now" | 5.2, 10 |
| Accepted, 4 December 2026 | The family of duration laws | 3.6 |

## 13. For readers with the repository

The specification is `notes/model-design.md`; the rulings and answers are in
`notes/what-belongs-where.md`, Sections 1 and 7; the plan is `plan.md`; the work on several
models is `notes/model-families.md`.

## 14. Glossary

The number in brackets is the section where the term is introduced.

- **aggregate power** $P$ — equation (3): individual powers combined, the least powerful
  weighing most (8.4).
- **aim** $\alpha_h$ — a target that the human $h$ pursues: the target of a state-set goal, or
  the next cell of a sequence goal (4.5).
- **ambiguity agent** — the mover for what a model leaves open without probabilities (3.2).
- **analyst** — whoever studies the system; a modeller whose finest model is taken as reality
  (1.2).
- **assistance game (CIRL)** — a robot helps a human whose preferences it does not know (1.1).
- **axiom; candidate** — a desired property; a proposed definition tested against axioms (1.1).
- **batch** — the later pass that applies the specification to the library and the plan
  (About).
- **believed players** — all players other than the modeller's own movers (5.1).
- **blind spot** — where a model is silent (6.3).
- **boundary; part; response** — the states where play enters or leaves a part, a set of states;
  the map from the numbers where play leaves to the quantities where it enters (9.3).
- **capability** $C$ — equation (1): the discounted probability that a human reaches a goal by
  pursuing it (8.2).
- **capability at most volume** — the named property that no goal is reached with a capability
  above its volume (4.4).
- **cell** — a region of states, a part of a sequence goal (4.3).
- **consistent; contained** — named relations between two models of one modeller (6.4).
- **discount rate** $\omega$, **factor** $\gamma$, **weight** $w(m)$ — how a discounting metric
  devalues the future: per unit of real time, per time unit of a model, per move (3.6, 7.4).
- **domain** — a class of models on which a statement is made; the *first domain* is that of
  the paper's equations (8.1).
- **draw** — an event type and a pre-event state, picked by the law of the next draw (3.4).
- **entry law; exit map** $\varphi$ — where a finer model starts; which state of another model an
  exit belongs to (6.2).
- **event; event type** — a run of moves ended by a move with the waypoint flag; the kind of one
  move (3.4, 3.5).
- **event game form** — the core structure of a world model (3.4).
- **exit** — a terminal state where the description stops although reality goes on (1.2, 3.7).
- **framework; specification; library; plan** — the definitions being designed; the document
  stating them; the project's Lean code; the document laying out the work (About).
- **goal; goal set** — what a human may want, with its meaning in a model; a human's collection
  of goals (4.1).
- **hit** $\mathrm{hit}(m)$ — 1 if the move $m$ ends an event in the target, else 0 (8.8).
- **individual power** $I$ — equation (2): a human's capabilities for all goals, combined (8.3).
- **information state** — what a mover can observe at a state (3.3).
- **landing bound** — no single next waypoint is more likely than its weight in yardsticks
  (4.4).
- **law; landing law** — a probability distribution; the law of the next state (3.4).
- **link; correspondence; splicing** — how two models fit together; which states describe the
  same situation; putting a finer model in the place of a coarse step (6.2).
- **long-term power** $L$ — equation (4): aggregate power added up along the possible futures
  (8.5).
- **menu; move; mover** — the actions available; one step from a state through a draw and an
  action to the next state; anything that acts (3.2, 3.4).
- **metric** — given its arguments, a function of the state (7.1).
- **modeller** — the analyst or a robot (1.2).
- **named property** — a relation between data stated once and assumed only where needed (2).
- **one-target-at-a-time assumption** — behaviour while aiming at a cell does not depend on later
  cells (5.2).
- **open policy** $\pi_r$ — the policy of the modeller's own movers, an argument of every metric
  (5.1).
- **others of** $h$ — all movers except $h$ (5.4).
- **pre-event state** — the state in which the mover of a draw acts (3.4).
- **rank** — a number on states that every move lowers (3.7).
- **record** — the modeller's beliefs beside one world model (5.2).
- **relevant humans** — those whose power counts, as a function of the state (5.2).
- **replacement** $(c^{\ast}, K^{\ast})$ — numbers for a skipped step: what is gained inside it,
  and a discounted landing law (9.6).
- **round; round state** — an event in which each player chooses once and then chance moves; a
  state where a round starts or ends (3.5).
- **sequence goal; state-set goal** — pass through given cells at successive waypoints; reach a
  target set (4.1).
- **steerability; responsibility** — how well an overseer can prevent unwanted actions of
  robots; degrees of responsibility of agents for outcomes (1.1).
- **sub-move** — one player's part of a simultaneous choice, unseen by the others (3.5).
- **summary** — what a fine model says in a coarse model's terms (6.4).
- **terminal state** — a state from which nothing can happen (3.7).
- **trace** — the note of a player's own sub-move in its information state (5.3).
- **trajectory goal set** — all lists of cells of positive weight (4.3).
- **trajectory-specific power** — $-\log_2$ of the sum in (4) along one course (8.5).
- **type** — in Lean, the kind of object a definition is about (4.1).
- **value below the target** $B$ — the value of a goal at a state if arriving there does not
  count (8.8).
- **volume** $\mu$ — the size of a goal, not a probability (4.2).
- **waypoint; waypoint flag** — a state in which an event ends; the flag of a draw whose move
  ends an event (3.5).
- **world model** — the description of how the world can evolve (3).
- **yardstick** $p_0$ — the weight of a cell of volume one (4.3).

**Symbols.** $x$, $s$: states (in general; in the paper's equations). $m = (x; e, y, a, x')$: a
move. $u$: time unit. $\Psi$: weight on states. $q(x' \mid x)$: probability that the next
waypoint is $x'$. $\pi_H(\alpha_h)$, $\pi^0_H$: believed behaviour while $h$ aims at
$\alpha_h$, and without a goal. $S^{\top}$: terminal states. $V = 2^{-L}$. $Q_r(s, a)$: the
long-term power expected after the robot's action $a$. $\beta_r$: how sharply the policy (5)
favours better actions. $\gamma_h$, $\gamma_r$: discount factors of the capability and of (4).
$\zeta$: exponent on capabilities (8.3). $\xi$: aversion to inequality between humans. $\eta$:
aversion to inequality over time. $\rho$: aversion to uncertainty.
