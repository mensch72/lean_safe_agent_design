# Models, goals, beliefs and metrics of human power: an introduction to the specification

This document introduces `model-design.md` (the specification, Version 2.3) to a reader who
knows nothing of this project. It explains what is being specified and why, builds the
concepts up one at a time, and follows one small example throughout. It contains no program
code. Where it simplifies the specification, it says so. Section 12 maps its sections to those
of the specification, and Section 13 is a glossary.

*Draft in progress: Sections 1 to 4 are written; the rest follows.*

## 1. What this is about

### 1.1 The problem

One proposal for making an AI system safe is that its decisions should preserve, and where
possible increase, the *power* of the people around it: their ability to achieve their goals,
whatever those goals are. The system is not told what people want; it tries to keep them able
to get what they might want. A paper on this proposal (Heitzig and Potham 2026, called *the
paper* below) defines *metrics of human power*: numbers, computed from a model of the world,
that measure the capability of humans to attain a wide range of possible goals, aggregated over
goals, over people, over time and over uncertainty. It also gives a rule by which an AI system,
called a *robot* here whatever its body, chooses its actions so as to keep these numbers high.

This project states such metrics in Lean 4, a proof assistant: a programming language in which
definitions and proofs are checked by the computer. The aim is not to fix one formula. It is to
state *axioms*, properties that a reasonable metric of power should have, and to prove which
formulas satisfy which axioms. The paper's formulas are one *candidate* among possible others.

Before any of this can be written down, one must settle how the things that a metric talks
about are represented: a model of the world; the goals that people may have; beliefs about how
people and other machines behave; several models of the same world at different levels of
detail; and what exactly a metric takes as input. That is the subject of the specification. It
is a design for the user (the person who leads the project) to review. Nothing in it has been
applied to the code of the library yet: nothing is built before this basis is right
*[ruled 14]*.

### 1.2 The overall picture

- **Reality and modellers.** There is the world, and there are *modellers*: agents that hold
  models of it. A modeller is either *the analyst*, whoever studies the system and proves
  theorems about it, or *a robot*. Each modeller holds its own models; no model is common to
  several agents. The analyst's most detailed model is taken as reality, and a robot's models
  are part of that robot's state within it *[ruled 9, 25]*.
- **A model is a summary of a part of reality.** Two independent things describe a model: the
  part of reality that it covers (the situations from which it starts, and those at which its
  description stops, called its *exits*), and how coarsely it describes that part (which real
  situations it lumps together, which agents it lumps into groups or leaves to chance, which
  small events it skips) *[ruled 13]*.
- **Hierarchies.** A robot typically holds an almost global but coarse model, and beside it
  narrower models that are ever finer and are updated often. Two models may overlap in part,
  and neither need contain the other *[ruled 11, 13]*.
- **Metrics** are functions of one modeller's models and of the metric's own parameters. A
  metric may read a whole hierarchy *[ruled 10]*; the specification writes out the case of a
  metric that reads one model. Each robot decides by its own *decision procedure*, which may
  combine several metrics *[ruled 10]*.

### 1.3 How to read this document

Every substantive statement carries one of these marks.

- *[ruled n]*: the user decided it; n is the number of the ruling in
  `what-belongs-where.md`.
- *[plan]*: settled before the specification, in the project plan or the library as it stands,
  and not changed by the specification.
- *[reading]*: our interpretation of a ruling, to be confirmed by the user.
- *[proposal]*: a choice of the specification, an axiom or a candidate, not decided by the user.
- *[open]*: not yet worked out, or waiting for the user.
- *[proved]* or *[checked]*: a mathematical fact, proved (on paper or in a Lean file outside
  the library) or checked by exact computation on many cases.

The specification treats *discrete* models, in which every random step has finitely many
outcomes. The plan also foresees models with continuous state spaces; they are not treated
here.

## 2. One world model, piece by piece

This section builds one *world model*: the description of how the world can evolve, without
anyone's goals, beliefs about behaviour or values. It builds only on the picture of Section 1.2.

**The running example.** A small house has three rooms: a kitchen K, a hall H and a garden G.
Kitchen and hall are always connected. Between hall and garden there is a door, which is either
open or locked. A human, Ann, moves about the house. A robot can open or lock the door. The wind
may slam the door shut. The robot's coarse model of the whole house, called $M_0$, looks at the
house minute by minute for the next two minutes. A fine model of the hall alone, $M_1$, comes
in Section 6.

### 2.1 States

A *state* is a complete description of a situation at the level of detail of the model. The
states form a set $X$. It need not be finite, but from each state only finitely many things can
happen next *[plan]*.

*Example.* A round state of $M_0$ says where Ann is, whether the door is open, and how many
minutes are left: (H, open, 2) means Ann in the hall, the door open, two minutes left. There
are $3 \cdot 2 \cdot 3 = 18$ round states. Section 2.5 adds a few bookkeeping states.

### 2.2 Movers

What makes the world change is the action of *movers*. There are three kinds *[plan]*.

- *Players* choose actions. They are the humans and the robots.
- *Chance* stands for randomness: what it does follows probabilities that are part of the
  model.
- *The ambiguity agent* stands for what the model leaves open and for which the modeller holds
  no probabilities. Its possible moves form a set and carry no probabilities *[ruled 18]*.

The world model says which movers are players, but not which players are humans. That belongs
to the modeller's beliefs (Section 5): a robot may be unsure who is human, and who counts as
human may depend on the state *[ruled 12, 17]*.

*Example.* In $M_0$ the players are Ann and the robot. The wind is chance: in every minute in
which the door is open, it slams the door shut with probability $1/10$ before anyone gets
through. If the modeller held no probability for the wind at all, the wind would be a move of
the ambiguity agent instead.

### 2.3 What each mover can observe

A mover often does not see everything. Each mover therefore has, at each state, an *information
state*: what it can observe there. A mover cannot tell apart two states at which its
information state is the same, so whatever it does may depend only on its information state.
This describes hidden information, and, as Section 2.5 shows, choices made at the same time
*[plan]*.

*Example.* Ann observes the room, the door and the clock, but not what the robot does in the
same minute. The robot observes the room, the door and the clock.

### 2.4 How things happen, step by step

At a state that is not final, three things happen in turn *[plan]*.

1. The model's *law of the next draw* picks what happens next: a kind of event, called an
   *event type*, which names the one mover who acts, and the state in which it acts, called the
   *pre-event state* (in simple models the present state itself). This pair is a *draw*.
2. The mover chooses an *action* from its *menu*, the list of actions available to it, which
   depends on the event type and on the mover's information state. Chance has one action only;
   its randomness lies in the next item.
3. The model's *landing law* gives the probabilities of the next state, depending on the draw
   and the action.

All of this, from a state through a draw and an action to the next state, is a *move*. A move
is written $m = (x; e, y, a, x')$: the start state $x$, the event type $e$, the pre-event state
$y$, the action $a$ and the landing state $x'$. A model built in this way is an *event game
form*; it is the core of the library *[plan]*. How the players choose is not part of it
(Section 3).

### 2.5 Choices made at the same time, and waypoints

Each move has one mover. When several agents choose at the same time, their choice is written
as a run of *sub-moves*, one for each agent, in which no one sees what the others have chosen;
the last move of the run settles where the run lands. The states in between are bookkeeping and
not situations of the world *[plan]*.

This creates a need. A goal such as "be in the garden" should count as reached only in a real
situation, not in a bookkeeping state; and time should pass once for the run, not once for each
sub-move. So each draw carries a flag that says whether its move *ends an event*, an event being
such a run. The state in which an event ends is called a *waypoint*. Progress towards goals is
counted only at waypoints *[plan]*.

*Example.* A minute of $M_0$ is one event of three moves: the robot chooses to open, lock or
leave the door; then Ann chooses to stay or to walk to a neighbouring room, without seeing the
robot's choice; then chance decides whether the wind slams the door. Only the chance move ends
the minute, so it is the only one with the flag; the states at the end of a minute are the
waypoints. The landing law of the chance move: if Ann walks towards the garden and the door is
open after the robot's choice, Ann arrives with probability $9/10$; with probability $1/10$ the
door slams first, and Ann is still in the hall, with the door locked.

### 2.6 Time

A model must say how long things take, because a metric may count a goal reached later as worth
less (Section 7).

- **Durations belong to whole moves.** For every move there is a law of how long it takes,
  which may depend on the start state, the event, the action and where the move ends
  *[ruled 20]*. The reason: in a coarse model an action stands for a whole course of action that
  runs for a while, so its duration may depend on what is done and where it ends. In the finest
  model a duration depends on the state and the event only *[ruled 20]*.
- **One duration for each event.** The move that ends an event carries the duration of the
  event; the sub-moves before it take no time *[proposal, stated as a named property that
  statements cite]*.
- **The kinds of law** *[proposal]*: a fixed whole number of time units; an exponential waiting
  time (a clock that rings at a constant rate); such a waiting time cut off after a fixed time;
  and finite mixtures and sums of these. This is enough to write a race of independent clocks,
  the usual way of modelling events that compete in time.
- **Real time and the time unit.** Real time is common to all models. Each model states the
  length $u$ of its time unit in real time *[ruled 20]*.

*Example.* In $M_0$ the move that ends a minute takes one time unit, and the unit $u_0$ is one
minute; the robot's and Ann's sub-moves take no time. In the fine model $M_1$ of Section 6 the
unit is ten seconds.

### 2.7 How play ends

Every play of a model ends after finitely many moves. To guarantee this, each state has a
*rank*, a natural number, and every move lowers it *[plan]*. Definitions by working backwards
from the end are then well founded. A state from which nothing can happen is *terminal*. A
terminal state is either a true end of the world or an *exit*: a place where the description
stops although reality goes on. What happens beyond an exit is a *blind spot* of the model
(Section 6).

*Example.* In $M_0$ the rank counts the moves still possible: three for each minute left, less
those already made in the current minute. The states with no minute left are terminal. They
are exits, since the house does not end there.

### 2.8 The weight on states

Each model carries a weight on its states, the *importance measure* $\Psi$: a finite measure
that says how much each region of states matters. It need not sum to one; the counting measure,
the weight 1 on every state, is an example *[ruled 12, 25]*. Every model of every modeller has
its own weight, and nothing requires the weights of two models to agree *[ruled 25]*. The weight
is used for one purpose: to measure the size of goals that are sequences of regions
(Section 4.3).

*Example.* On $M_0$ let $\Psi$ give the weight 1 to each of the 18 round states and 0 to the
bookkeeping states. The six round states with Ann in the garden then have the weight
$\Psi(G) = 6$, and so have the hall and the kitchen.

### 2.9 The world model in one list

A world model consists of: the movers and their kinds; the states; the event types, menus and
information states; the law of the next draw; the landing law; the flags that mark the ends of
events; the rank; the law of the duration of every move; the time unit in real time; and the
weight $\Psi$ *[plan, with the time data ruled 20 and the weight ruled 25]*.

## 3. What a world model does not contain, and why

Section 2 listed what a world model contains. As important is what it leaves out. The items
below share one idea: a world model says how the world works, and holds nothing that belongs
to a way of valuing outcomes, to a belief about how the players choose, or to the moment at
which a metric is evaluated. The same world model can then serve many metrics and many
beliefs. Each item below is introduced properly in the section named.

- **No discounting.** A metric may count a goal reached later as worth less. How much less is
  the metric's business: discount weights, factors and rates are not data of a world model
  *[ruled 1, 2, 7, 27]*. The world model holds durations, from which a metric computes its own
  weights (Section 7). The library as it stands stored a weight for each discount rate in the
  model, for ease of computation; that is to be undone.
- **No behaviour at the model's own decision points.** How the players choose is the
  modeller's belief or the robot's open policy (Section 5), not part of the world
  *[ruled 4, 7]*. A coarse model cannot avoid some assumed behaviour, however *[ruled 18]*:
  - whatever agents do inside the steps that the model skips, and whatever agents do that the
    model leaves to chance, is folded into its chance laws and its durations, or, where no
    probabilities are believed, into the ambiguity agent's set of possibilities;
  - an action of a coarse model stands for a course of action on a finer level, which may use
    what is learnt during the step;
  - if what a human does inside a skipped stretch depends on the human's goal, that dependence
    must appear as a choice of a coarse action. Otherwise the world model would differ from goal
    to goal.
- **No goals and no beliefs about who is human.** These are the modeller's beliefs, held beside
  the world model (Sections 4 and 5).
- **No present state.** A world model says how the world can evolve from any state, not which
  state is the present one. The modeller's belief about the present state is a separate item
  of its state *[ruled 23]* (Section 7.2).
- **No numbers for blind spots.** A metric needs numbers where a model is silent, for example
  beyond its exits. They depend on the metric's parameters, so they are not part of the world
  model; they are inputs of an evaluation *[ruled 16]* (Sections 6 and 9).
- **No law of where a finer model starts.** When a finer model describes one step of a coarser
  one, the law of where the finer model is entered belongs to the link between the two models
  *[ruled 24]* (Section 6).
- **No yardstick for goals.** The constant $p_0$ that sets the unit of size for sequence goals
  is stored with the goal set *[ruled 25]* (Section 4.3).

*Example.* In $M_0$ the probability $9/10$ that Ann gets through the open door summarises how
Ann walks to the door and how fast the wind is: behaviour and physics inside the minute that
$M_0$ skips. That is allowed by ruling 18. What $M_0$ may not contain is a probability for
Ann's choice at the start of the minute: whether Ann heads for the garden is the modeller's
belief (Section 5), and the robot's choice is open.

## 4. Goals

This section builds on the world model of Section 2. It says what a goal of a human is and how
large a goal is. Who believes what about the humans' goals is the subject of Section 5.

### 4.1 What a goal is

Power is the ability to reach many possible goals. A metric therefore needs, for each human, a
collection of possible goals, together with what each goal means in the model. Three kinds are
foreseen, under one common type *[ruled 21]*:

- a *state-set goal*: reach some state of a given set (the *target*);
- a *sequence goal*: pass through given regions of states at successive waypoints;
- a *utility goal*, as used in assistance games, where a human has a utility function. It is
  used by a neighbouring library, not by the power metrics. Its prior probability belongs to
  that library, and a human's own discounting is part of the utility goal itself *[ruled 21]*.

A goal has a *label*, a name, which does not depend on the states of a model; each model gives
the label its meaning. So one label can be a goal in several models of one modeller
*[plan]*. A state-set goal counts as reached at the first waypoint in its target, or at once if
the present state lies in it *[plan]*.

*Example.* Ann's state-set goals in $M_0$ are "be in the kitchen", "be in the hall" and "be in
the garden"; their targets are the round states with Ann in that room.

### 4.2 The size of a goal

A metric that aggregates over goals must say how much each goal counts. Goals of the first two
kinds therefore carry a *volume*, a positive number *[ruled 21]*. A volume is not a
probability: the metric integrates over goals with their volumes, it does not average over a
distribution of goals *[ruled 3]*. A large volume does not mean that the goal is likely; it
means that the goal stands for much. In the first domain of Section 8, every goal has the
volume 1 *[ruled 12]*.

### 4.3 Sequence goals and the yardstick

A sequence goal is a list of *cells*, regions of states, $(c_1, \dots, c_n)$. It is reached if
the next $n$ waypoints lie in $c_1, \dots, c_n$ in this order *[plan]*. If a waypoint falls
outside the next cell, the goal is lost.

The *trajectory goal set* of a model contains every finite list of cells that have positive
weight. The volume of a list is computed from the weight $\Psi$ of Section 2.8:

$$
\mu(c_1, \dots, c_n) = \prod_{i=1}^{n} \frac{\Psi(c_i)}{p_0} ,
$$

where $p_0 > 0$ is the *yardstick*: a cell of weight $p_0$ counts as one unit *[proposal]*.
The empty list has the volume 1. Only the ratio $\Psi/p_0$ matters, so multiplying $\Psi$ and
$p_0$ by the same positive number changes nothing *[proved]*. The cells and $p_0$ are part of the goal set, and
the goal set is stored with the modeller's beliefs, not in the world model *[ruled 25]*. That
the cells form a partition, so that every state lies in exactly one cell, is not required; a
statement that needs it says so *[proposal]*.

The choice of the cells matters: with coarser cells, the aggregate over goals of Section 8
comes out differently *[checked]*. So the division into cells is part of the goal set.

*Example.* Take the rooms as cells and $p_0 = 6$. With the weight of Section 2.8 every room
has $\Psi = 6$, so every cell counts as one unit and every list of rooms has the volume 1. The
goal (H, G) means: after the next minute Ann is in the hall, after the one after it in the
garden. The goal (K, G) cannot be reached, since kitchen and garden are not adjacent.

### 4.4 Aims

To say what someone does while pursuing a sequence goal, one needs to know which cell is the
current target. The cells of a sequence goal are therefore its *aims*, in order; a state-set
goal has one aim, itself *[proposal, after ruling 19]*. Section 5 attaches beliefs about
behaviour to aims, not to whole goals.
