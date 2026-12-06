# Models, goals, beliefs and metrics of human power: an introduction to the specification

This document introduces `model-design.md` (the specification, Version 2.3) to a reader who
knows nothing of this project. It explains what is being specified and why, builds the
concepts up one at a time, and follows one small example throughout. It contains no program
code. Where it simplifies the specification, it says so. Section 12 maps its sections to those
of the specification, and Section 13 is a glossary.

*Draft in progress: Sections 1 and 2 are written; the rest follows.*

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
