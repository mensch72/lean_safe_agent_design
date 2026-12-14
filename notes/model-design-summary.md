# Models of the world for power, steerability, responsibility and assistance games

Working paper of the project lean_safe_agent_design; draft for review by the project lead; 6 December 2026, revised 10 December 2026

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

## Abstract

AI systems that act among people raise several formal questions: how much power people keep, that is, how able they are to reach a wide range of possible goals; how well an overseer can steer such systems; how much responsibility individuals and groups bear for undesired outcomes; and how a system can help a person whose preferences it does not know, as in assistance games. A project formalises these theories in one mathematical framework, checked by computer, and this document describes its basis: the models of the world on which all of them are stated. What any quantity computed on such a model can express depends on how the model represents time, information, simultaneous choices, goals and others' behaviour. The document says what a model contains, how goals and how much each counts are represented, how beliefs about others' behaviour are recorded, how several models of one world relate, and what a metric, a rule that assigns numbers such as power to states, takes as input. Metrics of power are treated in most detail: those of Heitzig and Potham (2026) enter as one candidate, to be examined against stated requirements rather than adopted by decree.

## 1. Introduction

### 1.1 Motivation

AI systems increasingly act among people. Heitzig and Potham (2026), called *the paper* below, propose that such a system should preserve, and where possible increase, the *power* of the people around it: their ability to reach a wide range of possible goals. The system is not told what people want; it tries to keep them able to get whatever they might want. The paper turns this into numbers computed from a description of how the world can evolve; a rule that assigns such numbers is called a *metric*. Any such number is only as meaningful as the description.

### 1.2 The project

Here an AI system is called a *robot*, whatever its body, and a person a *human*. The project lean_safe_agent_design builds one mathematical framework for several theories about robots that act among humans, and formalises it in Lean (de Moura and Ullrich 2021), a programming language in which definitions and proofs are checked by the computer. The project's Lean code is *the library*, the person who directs the project *the project lead*, and the written plan of work that the project lead approved *the plan*. It has five strands:

1. **Human power**: the paper's metrics of how able humans are to reach their goals.
2. **Steerability**: how well an overseer can prevent unwanted actions of one robot or a fleet of robots (Heitzig 2026a).
3. **Responsibility**: degrees of responsibility of individuals and groups for undesired outcomes under uncertainty (Heitzig and Hiller 2020), formalised in a Lean library of the project lead (Heitzig 2026).
4. **Assistance games**: a robot helps a human whose preferences it does not know and learns them from behaviour (Hadfield-Menell et al. 2016; Laidlaw et al. 2025).
5. **Updating models and beliefs**: how a description of the world is refined or made coarser, and how beliefs within one description are updated.

The framework must also take theories added later without a change of its core. The plan names two test cases: *active inference*, in which agents act so as to minimise an "expected free energy" (Da Costa et al. 2020; Friston et al. 2021), first as a model of how humans behave; and *aspiration-based* rules for choosing actions, under which a robot maximises nothing but acts so that the expected totals of several quantities lie in a set it was given (Dima et al. 2025).

### 1.3 Why models come first

Every metric is computed on a model of the world, and the model decides what the metric can see. If time advances in fixed rounds, no metric can tell an early arrival within a round from a late one; if goals can only be places, "first the hall, then the garden" cannot be stated; and an assumption about values hidden in a model is inherited, unseen, by every metric computed on it. So the project first settles these representations. The design is stated in full in a technical document, *the specification*, now in its Version 2.3; this document is its self-contained introduction and sketches the proofs given there. It does not choose a metric: the paper's metrics are examined as one candidate.

### 1.4 Roadmap

Section 2 states the paper's metrics on an example and Section 3 design principles. Sections 4 to 9 build the framework: models of the world, goals, beliefs, metrics, the paper's metrics among them, and several models of one world. Section 10 states requirements on metrics, called *axioms*, and examines the paper's metrics against them. Sections 11 to 14 treat populations that change, limitations, questions for the project lead and further work. Appendices A and B list every symbol and term; Appendices C and D, for the project lead and readers of the project's repository, list the project lead's decisions and say where each topic is treated.

### 1.5 Status of statements

Each section of the body ends with a paragraph **Status**, which marks only what its section states, in the following words. A statement is *decided* if the project lead decided it, separately or as one of the decisions recorded in the plan; *set in the plan* if it is part of the plan without such a decision (a default, a principle or a task of the plan), approved with the plan as a whole; *proposed* if the specification or this document proposes it for the project lead to decide; an *interpretation awaiting confirmation* if it reads the project lead's words in a way not yet confirmed; and *open* if nothing is settled. A result is *proved on paper* (the proof is written out in the specification); *derived once* (worked out once by hand, without an independent second derivation); *checked by computation* (tested by a program, with exact arithmetic, on many generated cases); or *computed for this document* (numbers of an example, recomputed exactly by a script). Examples, restatements of the paper and descriptions of the project decide nothing and carry no status word.

**Status.** Set in the plan: the five strands and the two test cases.

## 2. The paper's metrics on an example

This section states the paper's five equations on an example used throughout.

```text
  +---------+  always passable  +------+  door: open or shut  +--------+
  | kitchen |-------------------| hall |----------------------| garden |
  +---------+                   +------+                      +--------+
```

**The house.** A human, Ann, moves about a house with a kitchen, a hall and a garden, and a robot can open or shut the door between hall and garden. The robot is not told what Ann wants. Shutting the door does Ann no harm if she wants the kitchen, but it takes the garden out of her reach. A description of the house looks at it minute by minute, for two minutes. Its *states*, the situations that it distinguishes, are written (room, door, minutes left), as in (hall, open, 2); there are 18. Every minute is one *round*, a period in which everyone chooses at the same time and then chance acts:

- the robot opens the door, shuts it or leaves it as it is, and at the same time Ann stays or walks towards a neighbouring room; both see the state, and neither sees the other's choice;
- then, if the door is open after the robot's choice, the wind shuts it at the end of the minute with probability $1/10$, whatever Ann does;
- walking between kitchen and hall always succeeds; walking towards a door that is open after the robot's choice succeeds unless the wind shuts it, so with probability $9/10$; otherwise Ann stays where she was.

The states with no minute left are *terminal*: the description ends there, although the house goes on. This description is the robot's model of the house, called $M_0$.

**Policies and expectations.** A *policy* says, for each state, with which probabilities the robot or a human takes each of its actions; the robot's is written $\pi_r$. In the paper a human $h$ pursues a goal $g$ by a policy $\pi_h(g)$, and the humans have a behaviour when no goal is singled out, written here $\pi^0_H$. Say that Ann, pursuing a room, walks towards it every minute (at a shut door in vain) and stays once there; without a goal she stays with probability $1/2$ and otherwise walks towards a neighbouring room, each equally likely, the garden counting as a neighbour of the hall even when the door is shut. When everyone follows given policies, the sequence of states, its *trajectory*, is random; an *expectation* $\mathbb{E}$ is a mean over trajectories, with everyone following the policies named with it.

**Goals.** In the paper a goal $g$ is reached when the state lies in a set of states, its *target* $\mathrm{target}(g)$. The set $\mathcal{G}_h$ of the possible goals of $h$ must cover the states: every state lies in the target of at least one of them. Ann's goals are "be in the kitchen", "be in the hall" and "be in the garden".

**Five layers.** The paper's idea is to measure what Ann *could* reach, over all goals she might have, and to let the robot keep this high. It has five layers: four metrics, (1) to (4), and a rule (5) for the robot's choice. In the equations, $x$ is a state (the paper writes $s$), $x'$ the state after the next round, $X^{\top}$ the set of terminal states, and $\mathbf{1}(\cdot)$ is 1 if the condition holds and 0 otherwise. The paper takes $\gamma_h$ and $\gamma_r$ strictly between 0 and 1, $\zeta > 1$ (arguing for $\zeta = 2$), and $\xi$, $\eta$, $\rho$ and $\beta_r$ positive; the examples take $\gamma_h = \gamma_r = 0.9$, $\zeta = 2$ and $\xi = \eta = \rho = 1$.

*Equation (1), capability.* With $h$ following $\pi_h(g)$, the other humans one policy $\pi_{-h}$ that does not depend on $g$, the robot $\pi_r$, and chance,

$$
C_h^{g}(x) = \mathbf{1}\bigl(x \in \mathrm{target}(g)\bigr)
  + \mathbf{1}\bigl(x \notin \mathrm{target}(g) \cup X^{\top}\bigr) \, \gamma_h \,
  \mathbb{E}_{\pi_h(g),\, \pi_{-h},\, \pi_r} \bigl[ C_h^{g}(x') \bigr] :
$$

the probability of reaching the target by pursuing it, multiplied by the *discount factor* $\gamma_h$ once for each round that it takes. *Example:* Ann at (hall, open, 2) pursues the garden. If the robot always leaves the door as it is, she gets through in the first minute with probability $0.9$, and otherwise the door stays shut: $C = 0.9 \cdot 0.9 = 0.81$. If the robot reopens a shut door, $C = 0.9 \cdot (0.9 + 0.1 \cdot 0.81) = 0.8829$. If it shuts the door, $C = 0$. For the kitchen $C = 0.9$, and for the hall $C = 1$, whatever the robot does.

*Equation (2), individual power.*

$$
I_h(x) = \log_2 \sum_{g \in \mathcal{G}_h} C_h^{g}(x)^{\zeta} .
$$

For $\zeta > 1$ and the same total, concentrated capabilities count more: with $\zeta = 2$, one goal at $C = 1$ adds 1 to the sum, two goals at $C = 1/2$ add $1/2$ together. *Example:* at (hall, open, 2) Ann has $I = 1.302$, $1.373$ or $0.856$ in the three cases above.

*Equation (3), aggregate power.* Over the set $\mathcal{H}$ of humans,

$$
P(x) = -\log_2 \sum_{h \in \mathcal{H}} 2^{-\xi I_h(x)} .
$$

The least powerful count most, the more so the larger $\xi$; for Ann alone and $\xi = 1$, $P = I$.

*Equation (4), long-term power.* Along the trajectory $x_t, x_{t+1}, \dots$ from $x_t$ up to and including a terminal state, with the humans following $\pi^0_H$ and the robot $\pi_r$,

$$
L(x_t) = -\log_2 \mathbb{E}_{\pi^0_H,\, \pi_r} \left[
  \left( \sum_{t' \ge t} \gamma_r^{\,t'-t} \, 2^{-\eta P(x_{t'})} \right)^{\rho} \right] .
$$

Each state contributes $2^{-\eta P}$, an amount of powerlessness, discounted by the robot's factor $\gamma_r$ per round; $\eta$ expresses aversion to unequal power over time. For $\rho > 1$ trajectories with a large sum count more than in proportion, which expresses aversion to uncertainty; for $\rho = 1$ the mean is that of the sum itself. The paper calls $-\log_2$ of the sum along one trajectory the *trajectory-specific power*. Write $V(x) = 2^{-L(x)}$ for the expectation. *Example:* with the robot following one policy throughout, also inside $P$, $L$ at (hall, open, 2) is $-0.734$ if it always leaves the door, $-0.709$ if it always reopens it and $-0.895$ if it always shuts it; negative, since the terminal state alone, where $P = 0$, contributes $0.9^2 = 0.81$ to the sum.

*Equation (5), the robot's policy.* The robot takes each action $a$ with the probability

$$
\pi_r(x)(a) \propto \left( \mathbb{E}_{\pi^0_H} \left[ 2^{-L(x')} \right] \right)^{-\beta_r} ,
$$

where $x'$ is the state after the round in which it takes $a$; the larger $\beta_r$, the more decidedly the robot prefers actions after which $V$ is small. *Example:* with $\beta_r = 10$, and the robot following (5) at every state, also inside the capabilities, at (hall, open, 2) it slightly prefers to shut the door ($0.38$ against $0.31$ for each other action): without a goal Ann may wander into the garden, from which fewer rooms are within reach.

This power is not information-theoretic empowerment, a channel capacity between actions and later states.

**Status.** Computed for this document: the numbers of the example.

## 3. Design principles

Four terms first. A *decision rule* says how a robot chooses what to do; (5) is one. A proposed metric or decision rule, or a package of them such as equations (1) to (5), is a *candidate*; a property that a candidate may or may not have is an *axiom*. A *modeller* is whoever holds a model of the world: the *analyst*, who studies robots and humans from outside, or a robot.

1. **Axioms before candidates.** Desired properties are stated as axioms, and candidates are tested against them; the purpose is theorems on which candidate satisfies which axiom, which axioms force a form, and which are incompatible, as in the project lead's Lean library on responsibility. No axiom is required, kept or chosen by decision: variants of an axiom are axioms of their own, and the results say which candidates satisfy them. The project lead's views on which axioms are more desirable guide the search for candidates; the choice of axioms is ultimately society's, and the theory states which metrics result from each choice. It applies not only to metrics of responsibility, steerability and power, but also to properties of models, rules for updating them, and decision rules, also in assistance games. *Rationale:* a formula adopted by decree cannot be defended; an axiom can be argued for and checked.
2. **No commitment to a specific metric unless necessary.** Where the framework must say how a metric behaves, it offers candidates and axioms, and adopts a candidate only when axioms force it or a use cannot proceed without it. For example, a candidate capability may or may not discount later arrivals. *Rationale:* the framework is to outlive any one proposal.
3. **Flexible for later extensions.** Definitions are as general as the theory needs; special settings, such as the paper's, are kept as special cases. *Rationale:* later theories must fit without rewriting the basic definitions.
4. **Generality stops at vacuity.** A freedom that would make every axiom trivially true is restricted, and the restriction is written down, as for the numbers given where a model is cut short (Section 10.2). *Rationale:* generality is worthless where nothing can fail.
5. **What belongs where.** A model of the world says what can happen; beliefs say how others behave; a metric says what is valued; a decision rule says how to act. *Rationale:* one model can serve many metrics, and every value judgement stays visible.
6. **Every model is someone's.** Each modeller holds its own models; no model is shared by several modellers. *Rationale:* robots differ in what they know and believe.
7. **No hidden constraints.** A relation between pieces of data is a *named property*: a hypothesis with a name, assumed only by the statements that need it; simplifications are named with their limits. *Rationale:* a constraint built into a definition silently excludes cases.
8. **Carefully, the basis first.** Design before code; independent checks before a design is relied on; nothing enters the library that does not compile; small, documented changes. *Rationale:* everything else rests on this basis.
9. **Honest status.** Every statement says what its status is, in the words of Section 1.5. *Rationale:* a reader must know what to rely on.
10. **Faithful to the sources.** Where the framework departs from the paper, it says where and why. *Rationale:* results must stay comparable with the paper.

**Status.** Decided: Principles 1, 2, 3 and 8, including the extension of Principle 1 beyond metrics and the remark on discounting in Principle 2; and, on 10 December 2026, the other six, for now (Section 13).

## 4. World models

A *world model* describes how the world can evolve, without anyone's goals, beliefs about behaviour or values; each is held by one modeller. It resembles a finite stochastic game, or an extensive-form game with chance moves and imperfect information, but chance also draws which mover acts next and in which state, and it has waypoints, random durations and an ambiguity agent (all defined below).

**Definition 4.1 (states).** A world model has a set $X$ of *states*, complete descriptions of a situation at the model's level of detail. $X$ may be infinite, but from each state only finitely many things can happen next. The *present state* is the state that the world is actually in now; a world model does not say which one it is. *Example:* the 18 states of Section 2, called *round states* below, are states of $M_0$; Definition 4.5 adds states inside a minute.

**Definition 4.2 (movers).** What makes the world change are the *movers*, finitely many, of three kinds: *players* choose actions (people and robots; which of them are humans is recorded beside the model, Section 6); *chance* stands for randomness whose probabilities are part of the model; the *ambiguity agent* stands for what the model leaves open without probabilities. *Example:* in $M_0$ the players are Ann and the robot, and the wind is chance.

**Definition 4.3 (information states).** Each mover $i$ has at each state $x$ an *information state* $\mathrm{info}_i(x)$, what it can observe. A mover cannot tell apart two states with the same information state, so its own policy may depend only on that; a modeller's belief about several players may still correlate their choices (Section 6). *Example:* in $M_0$ Ann and the robot see the round state at the start of a minute and neither sees the other's choice in it.

**Definition 4.4 (laws, draws, steps and moves).** Throughout this document a *law* is a probability distribution. At a state $x$ from which something can still happen, three things happen in turn.

1. The model's *law of the next draw* gives a *draw* $(e, y)$: a *move type* $e$, which says what kind of move comes next and names the one mover who makes it, and a *pre-move state* $y$, the state in which that mover acts.
2. The mover chooses an *action* $a$ from its *menu*, which depends on $e$ and on the mover's information state at $y$. Chance has a single action; its randomness lies in the next item.
3. The model's *landing law* $\ell(\cdot \mid e, y, a)$ gives the probabilities of the next state $x'$.

A state with a draw and an action, $(x; e, y, a)$, is a *step*; with the next state it is a *move* $m = (x; e, y, a, x')$. The draw serves *event-driven time*: the model jumps from one moment at which something happens to the next, which may be a matter of chance, and the world may change in between, so $y$ may differ from $x$. *Example:* $M_0$ has three move types in a fixed order every minute, "the robot's choice", "Ann's choice" and "the wind", and always $y = x$. In a finer model of the hall, from a state $x$ with Ann walking from the kitchen end towards the door, the next draw may be a gust that shuts the door, whose pre-move state $y$ has her half-way across.

**Definition 4.5 (sub-moves, events, waypoints, trajectories, rounds).** Each move has one mover, so players who choose at the same time are written as a run of moves, one for each, in which no one sees the others' choices; a further move, often of chance, then settles where the run lands. The states in between are bookkeeping, where goals should not count and time should not pass; so each draw carries a *waypoint flag* $\mathrm{wp}(e, y) \in \lbrace 0, 1 \rbrace$, and a move whose draw has the flag 1 *ends an event*. An *event* is a run of consecutive moves of which the last, and no earlier one, ends an event; its earlier moves are *sub-moves*. The state in which an event ends is a *waypoint*, and the sequence of waypoints passed in turn is a *trajectory*. A *round* is an event in which each player chooses once, unseen by the others, and then chance moves and ends it; the states where rounds start and end are *round states*. *Example:* a minute of $M_0$ is one round of three moves. After the robot's sub-move the state also records the door as the robot has left it, unseen by Ann; after Ann's, the room she heads for or stays in. So $M_0$ has 58 states: 18 round states, 12 after the robot's sub-move and 28 after Ann's.

**What a world model leaves out.** Following Principle 5: discount rates, the players' behaviour, goals, who is human, the present state, and numbers for what lies beyond its reach. A *coarse* model lumps a stretch of time into one step and *skips* what happens inside it, as $M_0$ does with the minute of the wind's step; what players do there is folded into its laws, durations or ambiguity: the probability $9/10$ that Ann gets through the open door summarises how she walks and how the wind blows. A modeller's *finest model* is the most detailed of the several that it may hold (Section 9). A *coarse action*, such as "walk towards the garden", stands for a sequence of finer actions; where what a human does inside a skipped step depends on the human's goal, that must appear as a choice between coarse actions.

**Definition 4.6 (durations).** Time is one real variable, measured on a single scale that is common to the whole project and to all models; no model has a time unit of its own. Each move has a *duration*, the time it takes: a non-negative real number, possibly random. Sub-moves take no time; the move that ends an event takes the time of the whole event, which may be any real time, for instance the moment at which a quantity crosses a threshold. The law of a duration may depend on the whole move, since a coarse action may take time. A duration law may be any probability law on the non-negative real numbers. Those for which the library has the discount factor in closed form (Definition 7.2) are: a fixed duration $d \ge 0$; the waiting time of a clock that rings at a constant rate, possibly conditioned to ring before a fixed time; and finite mixtures and sums of these. *Example:* in the house, time is counted in minutes; in $M_0$ the wind's move has the duration 1, and the two choices have the duration 0.

**Definition 4.7 (rank, terminal states, exits, play).** Each state $x$ has a *rank* $\mathrm{rank}(x)$, a natural number that every move lowers. The rank counts moves, not time: it bounds how many moves can still follow, whatever their durations. It is a technical device; what it secures is that every play ends, so that definitions may work backwards from the end. A state from which nothing can happen is *terminal*: a true end of the world, or an *exit*, where the description stops although reality goes on. A *play* is a sequence of moves from a state to a terminal state. *Example:* in $M_0$ the rank counts the moves still possible; the round states with no minute left are terminal, and they are exits.

**Definition 4.8 (the weight on states).** Each world model carries a *weight on states* $\Psi$, saying how much a region of states matters: a finite measure on $X$, in a discrete model a non-negative number for each state. It need not sum to one; here it only sizes goals that are sequences of regions (Section 5). *Example:* let $\Psi$ give 1 to each round state of $M_0$ and 0 to the other states; then the round states with Ann in any one room weigh 6 together.

**Definition 4.9 (world model).** A *world model* consists of the data of Definitions 4.1 to 4.8.

**Definition 4.10 (blind spots).** The *blind spots* of a model are what happens beyond its exits, inside the steps that it skips and inside a player that stands for several people, and the power of people whom it leaves to chance; in $M_0$, for example, what Ann can still reach after the two minutes. A metric needs numbers there (Sections 7, 9 and 10).

**Continuous models.** The definitions above are those of models in which only finitely many things can happen next. In a *continuous model* the states form a continuum, such as positions and speeds, and change between events along a continuous evolution; players still choose only at events and hold their choice, which may be a rule that reads the state, until the next event. Such a model enters the framework through two laws only: the joint law of the waiting time, the move type and the pre-move state of the next event, which takes the place of the law of the next draw with its duration; and the expected time that the state spends in each region before that event, which quantities that add up over real time need. Neither holds a discount rate. The one kind of dynamics built is that of ordinary differential equations between events, with events that come at random at rates depending on the state, events forced when the state reaches a threshold, and jumps at events. Stochastic differential equations are admitted by positing the two laws, with stated properties, without constructing them, since the proof assistant's library has no stochastic integral yet; fields described by partial differential equations enter by discretising space; other kinds enter by similar reductions. Every play still ends: a model in which events can come without bound is cut after a large number of them, with a bound on the error.

**Status.** Set in the plan: one mover per move, unseen sub-moves, event-driven time, that $X$ may be infinite and that menus may depend on the information state. Proposed: that an event's duration sits on its last move. Decided on 10 December 2026 (ruling 38): one time scale for the whole project, durations that are non-negative real numbers, and no time units; the specification and the library, which had stated fixed durations as whole numbers of a model's time unit without the project lead having asked for it, are revised accordingly. Decided: the rest, waypoints, the ambiguity agent and the rank as decisions recorded in the plan; and, for continuous models, the two laws, the one kind built, and the treatment of stochastic and partial differential equations. Proposed: the other reductions and the form of the stated properties.

## 5. Goals

**Definition 5.1 (goals and goal sets).** A *goal* has a *label*, a name independent of the states of any model, and each model gives the label a *meaning*; so one label can be a goal in several models of one modeller. The *goal set* $\mathcal{G}_h$ of a human $h$ is the collection of $h$'s possible goals. Four kinds of goal share one definition in all strands:

- a *state-set goal* $g$: reach some state of a given set, its *target* $\mathrm{target}(g)$;
- a *sequence goal*: pass through given regions of states at successive waypoints (Definition 5.3);
- a *prevention goal*: keep something from happening; needed for steerability, not designed yet;
- a *utility goal*: a numerical score of plays, including the human's own discounting, as in assistance games; the power metrics do not use these.

When a state-set goal counts as reached is a choice of each candidate metric; the candidates here count it as reached at the first waypoint in its target, or at once if the present state lies in it, but not when the target is entered by a sub-move.

**Definition 5.2 (volumes).** State-set and sequence goals carry a *volume* $\mu(g) > 0$, given with the goal set, which says how much the goal counts. A volume is not a probability: a large volume means that a goal stands for much, not that it is likely. Volumes should add up when goals are merged: "be in the kitchen or the hall" stands for as much as the two goals together. Where one model's goal set holds a goal merged from goals of another's, that its volume is their sum is a named property of the two models (Section 9).

**Definition 5.3 (sequence goals, trajectory goal set, yardstick).** A sequence goal is a list of *cells* $(A_1, \dots, A_n)$, each a set of states; the cells need not partition the states. It is reached if the next $n$ waypoints lie in $A_1, \dots, A_n$ in this order, and lost as soon as a waypoint falls outside the next cell. Unlike a state-set goal, it fixes when each cell must be reached: the list $(A)$ of one cell asks that the very next waypoint lie in $A$. A *trajectory goal set* is given by a family of cells; it contains every finite list of cells of the family that have positive weight, with the volume

$$
\mu(A_1, \dots, A_n) = \prod_{k=1}^{n} \frac{\Psi(A_k)}{p_0} ,
$$

where $p_0 > 0$, the *yardstick*, is the weight of a cell of volume one; the empty list, reached at once, has the volume 1. Only the ratio $\Psi / p_0$ matters, yet $p_0$ is not a mere unit: changing it changes the volumes of long lists relative to short ones. The cells and $p_0$ belong to the goal set, $\Psi$ to the world model. *Example:* with the rooms as cells and $p_0 = 6$, every list of rooms has the volume 1 (Definition 4.8). The goal "hall, then garden" means: at the end of the next minute Ann is in the hall, at the end of the one after in the garden. The robot may believe that Ann's goal set is this one, or the three rooms.

**Definition 5.4 (aims).** The *aims* of a sequence goal are its cells, in order, each the current target while it is pursued; a state-set goal has one aim, its target. An aim of the human $h$ is written $\alpha_h$.

**Status.** Proposed: that cells need not partition the states, and the notation for aims. Interpretations awaiting confirmation: that when a state-set goal counts as reached is a choice of each candidate, and that "volumes add up" is a named property of two models. Decided: the rest.

## 6. Beliefs about behaviour

A world model says what each player *can* do; a metric of power also needs what they *will* do. "Belief" has three senses here, each with its own name: the *believed behaviour* of players and the *record* of a modeller's beliefs (this section), and the *belief about the present state* (Section 7).

**Definition 6.1 (policies, own movers, believed players).** In general a *policy* of a mover gives, for each of its move types and information states, a law of its action on its menu. A modeller's *own movers* are those whose behaviour it is deciding: for a robot, itself; for the analyst, the robots whose policies it varies. Their policy $\pi_r$ is left *open*, as an argument of every metric, since metrics serve to compare policies. All other players, humans and other robots alike, are *believed players*: their behaviour is the modeller's belief. Chance and the ambiguity agent are not believed players (on ambiguity, see Section 7).

**Definition 6.2 (the record).** Beside each world model, the modeller keeps a *record* of its beliefs:

1. which movers are its own;
2. the *relevant humans* $\mathcal{H}(x)$ at each state $x$, those whose power counts there; they depend on the state because who is present, and even who is human, may change;
3. for each human $h$, a goal set $\mathcal{G}_h$;
4. for each human $h$ and each aim $\alpha_h$ of a goal of $h$, a *believed behaviour given the aim*, $\pi_H(\alpha_h)$: a behaviour of all believed players together, $h$ included, while $h$ aims at $\alpha_h$; for a state-set goal $g$ it is written $\pi_H(g)$;
5. a *believed behaviour without a goal*, $\pi^0_H$, not conditioned on anyone's goal.

The subscript $H$ follows the paper and is a label, not the set $\mathcal{H}(x)$. Item 4 lets the others react to what $h$ aims at; for an aim that $h$ does not have, it says what would happen if $h$ had it. A sequence goal is pursued aim by aim: the behaviour while the next cell is $A_1$ does not depend on the later cells. This *one-target-at-a-time assumption*, convenient but not fully realistic, is named wherever it is used. Item 5 generates the trajectories in (4). No relation between items 4 and 5 is required. *Example:* in $M_0$ the robot is the own mover, Ann the one believed player and relevant human, and her behaviours of Section 2 are the robot's beliefs, $\pi_H(g)$ and $\pi^0_H$.

**Choices made together.** When several believed players choose in the same event, the believed behaviour is one law of their *joint* action, given the tuple of their information states; it may be correlated, since a coarse model may not describe how people coordinate. Only in the analyst's finest model, treated as reality (Section 9), must choices be uncorrelated. *Example:* in a variant of $M_0$ with a guest, Ben, who moves as Ann does, both are in the hall, and each chooses to stay or to go to the kitchen. The robot believes that both go or both stay, each with probability $1/2$: each goes half of the time, yet the believed behaviour is not the product of the two halves.

**The trace.** Written as sub-moves, Ann's and then Ben's, a correlated choice needs Ben's sub-move to depend on Ann's, which Ben does not see. The design, confirmed by the project lead on 10 December 2026: each player's information state keeps a *trace* of its own sub-move in the current event, and the believed behaviour, reading the believed players' information states, lets Ben's sub-move depend on Ann's trace. The alternative, one joint choice by a single mover standing for both, is a blind spot for the power of each.

**Definition 6.3 (named properties of behaviour).** The *others* of a human $h$ are all movers except $h$.

- *The others ignore the aim*: in every event, the law of what the others do, taken alone and not given what $h$ does, is the same under every aim of every goal of $h$, whatever the modeller's own movers do and however ambiguity is resolved.
- *Uncorrelated*: at each draw, the law of a player's action depends only on its own information state.

**The paper's setting.** Equation (1) uses one policy $\pi_{-h}$ of the other humans for every goal. In the framework, *the paper's setting* is the case in which the believed behaviour is uncorrelated and the others ignore the aim, for every goal of every human relevant at some state. Ignoring the aim alone is not enough. *Example:* under Ann's aim "Ann and Ben both in the kitchen" the robot believes, as above, that both go or both stay; under "Ann and Ben in different rooms", that one goes and one stays. Ben goes half of the time under both aims, so the others ignore the aim. Yet the first goal is reached in the coming minute with probability $1/2$, against $1/4$ under the product of the two separate laws, which is what the paper's formula computes.

**Status.** Decided on 10 December 2026: the trace (Section 13). Proposed: "uncorrelated" as part of the paper's setting. Interpretations awaiting confirmation: that the line runs between the own movers and everybody else, that the believed behaviour reads only the believed players' information states, and that there is one record for each world model. Computed for this document: the numbers of the example with Ben. Decided: the rest.

## 7. Metrics in general

**Definition 7.1 (metric, evaluation).** A *metric* assigns numbers to the states of a model; given its arguments, it is a function of the state. Its *own quantities* are all the numbers it computes at a state; for the paper's candidate, the capabilities, individual, aggregate and long-term power, and the policy. An *evaluation* of a metric takes as arguments: (1) the *model*, here and below a world model together with the modeller's record; (2) the open policy $\pi_r$; (3) the metric's parameters, among them its rule for discounting, if any; (4) numbers at the blind spots of the model, such as the value of each goal beyond an exit, in a form that the metric fixes (Sections 10.2 and 10.5); (5) for metrics that add up over humans, whose power counts at each state, by default the relevant humans. The belief about the present state and the treatment of ambiguity are not among them. With the own movers following $\pi_r$, the believed players $\pi_H(\alpha_h)$ or $\pi^0_H$, and ambiguity resolved by the metric's rule, the model becomes a random process.

**Not knowing the present state.** A robot's *belief about the present state*, $b$, is a law on the states of one of its models, held beside that model. A metric stays a function of the state; what to do when the state is not known is a matter of the robot's decision rule. A metric linear in the law of the start state, as a probability of reaching a goal is, then has at $b$ the mean of its values over $b$; for long-term power, $V(b)$ is the mean of $V$ over $b$ and $L(b) = -\log_2 V(b)$. Two named properties may be asked: that the belief lies within one information state of the robot, and that its beliefs in two of its models agree. Without the first, the mean over $b$ treats the robot as if it knew what it could observe: an approximation, named as one.

**Ambiguity.** Where a model holds only a set of possibilities, the ambiguity agent's actions, a metric needs a rule: the worst case, the best case, both as a bracket, or another. Each metric and each decision rule states its own.

**Aspiration-based rules.** The aspiration-based rules of Section 1.2 are decision rules that read several metrics at once, as a vector of expected totals, and guarantee that this vector lies in the given set at the state where the set is given. Their metrics are metrics in the sense of this section, with their own discounting. At blind spots they need sets of attainable vectors instead of numbers. The rule's memory, the aspiration it currently pursues, is held by the robot beside its models, like its belief about the present state. Which vectors are attainable when the robot does not know the present state, and in continuous models, is not yet worked out.

**Definition 7.2 (discount rate, discount factor of a move).** Where a candidate metric counts a goal reached later as worth less, the discounting lives in the metric, never in a world model. Such a metric has a *discount rate* $\omega \ge 0$ per unit of time. A move $m$ whose duration is the random time $D$ gets the *discount factor*

$$
w(m) = \mathbb{E} \left[ \exp(-\omega D) \right] ,
$$

so a move of the fixed duration $d$ has the factor $\exp(-\omega d) = \gamma^{d}$, where $\gamma = \exp(-\omega)$ is the factor of a duration of 1. The paper's candidate has one rate for the robot and one for all humans, whose factors for one round are $\gamma_r$ and $\gamma_h$; other candidates may give each human, or each state, its own rate. For the duration laws listed in Definition 4.6 the factor has a closed form: $\exp(-\omega d)$ for a fixed duration $d$; $\lambda / (\lambda + \omega)$ for the waiting time of a clock with rate $\lambda$; that times $(1 - \sigma \exp(-\omega d)) / (1 - \sigma)$ for a clock conditioned to ring before the time $d$, where $\sigma = \exp(-\lambda d)$ is the probability that, unconditioned, it would not; the mean for a mixture and the product for a sum. The library computes over a general ordered field, which need not have an exponential function, so that examples can be checked exactly over the rational numbers. This concerns values only, not time: a computation over such a field is given, beside the rate $\omega$, the factor of every duration that occurs, as a number, and that these numbers are $\exp(-\omega d)$ is a stated hypothesis about the real numbers. *Example:* with the factor $0.9$ for a duration of 1, a minute in the house, a move of duration $1/2$ has the factor $0.9^{1/2} \approx 0.9487$.

**Status.** Proposed: the list of arguments, the discount factor for a random duration, and how a computation over a field without an exponential function is given its factors. Set in the plan: the aspiration-based rules and their guarantee. Proposed: their sets at blind spots and where their memory is held. Interpretations awaiting confirmation: the mean over $b$ for linear metrics, $L(b)$, the two named properties of a belief, and that each metric and decision rule states its own rule for ambiguity. Open: how a rate that depends on the state relates across models; aspiration-based rules when the present state is unknown and in continuous models. Decided: the rest.

## 8. The paper's candidate within the framework

The candidate that the project lead wants examined first is the paper's equations (1) to (5) with the believed behaviours of Section 6: in (1) the expectation is taken under $\pi_H(g)$ and $\pi_r$ instead of $\pi_h(g)$, $\pi_{-h}$ and $\pi_r$, which in the paper's setting is the same; in (4) and (5) $\pi^0_H$ is the believed behaviour without a goal. The paper obtains the humans' behaviour by averaging one policy of all humans for a profile of goals, one for each human, over the others' possible goals; the framework takes no such policy as given, but averaging one is a way of obtaining $\pi_H(g)$ and $\pi^0_H$.

**Definition 8.1 (domains; the Round domain).** A *domain* is a class of models on which a statement is made. The *Round domain* is the class on which the paper's equations are stated: models in which

- there is one robot, and play runs in rounds, in each of which the robot and the humans choose at the same time and then chance moves;
- every mover observes the round state at the start of each round;
- each round has the duration 1;
- goals are state-set goals whose targets are sets of round states, each of volume 1, and every round state lies in the target of at least one goal of each human (*coverage*);
- the same humans count at every state;
- play ends at the terminal states, beyond which nothing is counted.

*Example:* $M_0$ with Ann's three room goals, its last round states read as the end of play.

**No circle.** A metric takes $\pi_r$ as an argument, yet (5) defines $\pi_r$ from $L$; but $L$ at the states after $x$ depends on $\pi_r$ only at states of lower rank, so both are computed backwards along the rank.

**What rule (5) does not see.** The aggregate power at the present state depends, through the capabilities, on the robot's choice there; (5) compares only the expected $V$ after the round, so this effect does not enter. *Example:* with (5) at the later states, Ann's capability for the garden at (hall, open, 2) is $0.834$ if the robot leaves the door open now and $0.243$ if it shuts it; yet (5) slightly prefers to shut.

**Beyond the Round domain.** Only (1) and (2) are written for general models so far.

**Definition 8.2 (value below the target).** A target may be entered by a sub-move, which does not count as reaching it, and left again; so the recursion must carry the value of a goal as if arriving did not count. The factor $\gamma_h$ per round becomes the discount factor $w(m)$ of each move, computed with the humans' rate. Let $\mathrm{hit}(m) = 1$ if the move $m$ ends an event and lands in the target, and 0 otherwise. The *value below the target* $B_h^{g}(x)$ is the value of the goal at $x$ as if arriving at $x$ did not count: at a terminal state the number given there (0 if nothing lies beyond; Section 10), and elsewhere, with the next move drawn under $\pi_r$, $\pi_H(g)$ and chance,

$$
B_h^{g}(x) = \mathbb{E} \left[ w(m) \left( \mathrm{hit}(m)
  + (1 - \mathrm{hit}(m)) \, B_h^{g}(x') \right) \right] .
$$

The capability at the state of evaluation is 1 in the target and $B_h^{g}$ outside it. In the Round domain this reduces to (1). Sequence goals are pursued aim by aim, under the one-target-at-a-time assumption.

**Definition 8.3 (volumes in (2)).** A goal that stands for much should count for more, and a goal merged from parts as much as the parts. So the sum in (2) becomes an integral over the goal set with its volumes, in which a goal contributes $\mu(g)^{1-\zeta} C_h^{g}(x)^{\zeta}$, that is $\mu(g)$ times $(C_h^{g}(x) / \mu(g))^{\zeta}$. A goal merged from parts, with the sum of their capabilities, then contributes what the parts contribute together if their capabilities are in proportion to their volumes. For the trajectory goal set finitely many terms are not zero if there are finitely many cells and nothing is counted beyond the exits.

**Definition 8.4 (capability at most volume; landing bound).** A goal whose capability is at most its volume contributes at most its volume to (2), for $\zeta > 0$: it counts for no more than it stands for. The named property *capability at most volume* asks this of every goal (of a state-set goal, at the states outside its target). For sequence goals it follows, by summing over the states of each cell, from the *landing bound* on a finest model whose single states serve as cells: from every waypoint, whatever the players do, the probability $q(x' \mid x)$ that the next waypoint is $x'$ is at most $\Psi(\lbrace x' \rbrace) / p_0$. The derivation needs that nothing is counted beyond the exits, discount factors between 0 and 1, and the one-target-at-a-time assumption. $M_0$ is no finest model and need not meet the bound: with $p_0 = 6$, as in Section 5, Ann walks from the kitchen to the hall with probability 1, not at most $1/6$.

**Orders of aggregation.** The paper aggregates in one order: a human's goals at a state, then the humans at that state, then time along a trajectory, then the trajectories. Long-term power therefore reads a trajectory only through aggregate power, which treats all humans alike; it cannot tell a human who trades their own future power for present power from a trade of a later cohort's power for the present cohort's, since exchanging two humans' powers at one time changes nothing. Welfare theory knows both alternatives. Over time, it distinguishes equality between complete lives from equality between simultaneous segments of lives (McKerlie 1989; Temkin 1993; Kappel 1997), and some views aggregate whole lives first (Adler 2012; Blackorby, Bossert and Donaldson 2005); the paper's order compares simultaneous segments. Over uncertainty, it distinguishes aggregating each person's expected well-being (ex ante) from taking the expectation of an aggregate (ex post) (Harsanyi 1955; Diamond 1967; Hammond 1981; Fleurbaey 2010); the paper's order is ex post. The framework therefore also types the orders in which each human's power is first aggregated over time and trajectories and only then across humans. When every exponent that acts on a sum over time, trajectories or humans is 1, and individual power enters each order through the same exponent, the orders give one double sum, and none of them tells the two trades apart; the order that aggregates each life over time and then over trajectories before aggregating across humans tells them apart when it treats lives non-linearly. The axioms of these orders, and how they treat births and deaths, are open.

**Status.** Decided (ruling 36): the orders in which each human's power is first aggregated over time and trajectories are typed, by four objects per human; which order to use, and the axioms of the other orders, are open. Decided, among the decisions recorded in the plan: one robot, the round state observed by all, and coverage, in the Round domain. Proposed: Definition 8.2 beyond the Round domain. Checked by computation in the specification: the claims on merged goals, that finitely many terms are not zero, and that the landing bound implies capability at most volume. Computed for this document: the capabilities under (5). Open: the general forms of (3) to (5), and how (4) reads durations. Decided: the rest, including that no policy for a profile of goals is given.

## 9. Several models

A robot cannot afford one detailed model of everything. Each modeller holds several models, typically an almost global coarse one and finer, narrower ones; the analyst's finest is treated as reality. Models may overlap in part, and no model is assumed to cover everything.

*Example.* Beside $M_0$ the robot holds $M_1$, "the hall, half a minute at a time", which describes one step of $M_0$ in more detail: the wind's step in the first minute when Ann, in the hall, walks towards the garden and the door is open after the robot's choice.

- *States:* Ann's place (the kitchen end of the hall, the door end of the hall, the garden or the kitchen), the door (open or shut) and the half-minutes left (2, 1 or 0).
- *Moves:* each half-minute is one move of chance, which ends an event and has the duration $1/2$. In it, first the wind, in the first half-minute only, shuts the open door with probability $1/10$. Then Ann, at the kitchen end, reaches the door end, except that with probability $1/10$ she turns back into the kitchen; at the door end she passes into the garden if the door is open, and otherwise stays; in the garden or the kitchen she stays.
- *Exits:* the states with no half-minute left, so that every play of $M_1$ lasts one minute.

**Definition 9.1 (link, splicing).** How two models of one modeller fit together is described by a *link*: which states of the two can describe the same situation (the *correspondence*); at which exits of one model the other takes over, and at which state (the *exit map*); and where the finer model starts when the coarser one reaches a state, or chooses an action, that the finer one describes (the *entry law*). The entry law belongs to the link and may depend only on what the coarser model describes. Putting the finer model in place of the coarse step that it describes is *splicing* it in. *Example:* the exit map sends each exit of $M_1$ to the round state of $M_0$ with the same room (either end of the hall counting as the hall), the same door and one minute left. The correspondence also relates the starting states of $M_1$ to the state of $M_0$ at which the wind moves. The entry law cannot use where Ann came from, which $M_0$ does not note; say it puts her at either end of the hall with probability $1/2$, the door open and two half-minutes left.

**Definition 9.2 (summary; consistent and contained models).** Two models of one modeller that describe a common part of reality need not agree, nor need their weights on states, goal sets, relevant humans and believed behaviours; a metric that reads both says which it uses where. To compare them one needs the *summary* of the finer one, what it says in the coarser one's terms, such as the probabilities with which it ends in each coarse state. Two named special cases may be required later: the models are *consistent* if the coarse description of the common part is the summary of the fine one, and *contained* if it is a set of possibilities, the ambiguity agent's actions, that includes the summary. *Example:* for the step that $M_1$ describes, $M_0$ gives (garden, open, 1) the probability $0.9$ and (hall, shut, 1) $0.1$. The summary of $M_1$, with its entry law, gives them $0.855$ and $0.095$, and the kitchen states $0.05$: from the door end $M_1$ agrees with $M_0$, but from the kitchen end Ann may turn back. The models are not consistent; both are allowed.

**Status.** Proposed: the three-part shape of a link. Interpretations awaiting confirmation: that no model is assumed to cover everything, and that goal sets, relevant humans and believed behaviours of two models need not agree. Computed for this document: the summary of $M_1$. Open: links in general, families of more than two models, and how a robot stores and updates its models. Decided: the rest.

## 10. Axioms and results

### 10.1 The method, and the paper's axioms

Candidates are tested against axioms (Principle 1). The paper characterises five quantities by 35 axioms: the four metrics of layers (1) to (4) and the trajectory-specific power (Section 2); the rule (5) has none. Those for the capability are labelled (C1) to (C6). The axioms are to be stated first for models without exits, as in the paper. Axiom (C1) says, among other things, that the other humans' behaviour "is averaged over all possible goals"; it is formalised without this clause, which the believed behaviour replaces. The other 34 axioms are to be formalised as printed in the paper.

### 10.2 Cutting a model short, and replacing a part of it

When a model stops at an exit, or skips a step, which numbers must a metric be given there so that the result is as if the model went on?

**Definition 10.1 (part, boundary, datum, response).** A *part* of a model is a set of states, with its *boundary*: the states where play enters it and those, outside it, to which play leaves it. The *datum* at a state is the list of the metric's own quantities there, as they are in the full model and for the same arguments as the evaluation, for example the same set of humans whose power counts (Section 11). The *response* of a part maps data given where play leaves it to the metric's quantities where play enters it; it is computed in the part alone, with the states where play leaves made terminal and given these data.

- **Refinement axiom.** Quantities outside a part depend on the part only through its response: two models that agree outside a part, and whose parts have the same response, have the same quantities outside it. So a coarse evaluation given the right numbers for a skipped step agrees with the model in which a finer model of the step is spliced in.
- **Truncation axiom.** The special case in which the part is everything beyond a cut, from which play does not come back: the quantities before the cut follow from the model cut there, with the cut states made terminal, together with the data at the cut states.

In practice the data come from a finer model (Section 9) or from an estimate, perhaps only bounds. If any numbers were allowed as data, both axioms would hold trivially, since even one real number per state can encode the whole rest of the model. So the datum is the metric's own quantities and nothing else (Principle 4); for the paper's candidate on the Round domain, the capabilities and $V = 2^{-L}$, from which its other quantities there follow. *Example:* cut $M_0$ after the first minute, the robot reopening the door; given the capability $0.81$ for the garden at (hall, shut, 1), the cut model gives $0.8829$ at (hall, open, 2), as the full model does.

### 10.3 Why the value below the target is needed at a cut

**Proposition 10.2.** Beyond the Round domain, the capabilities alone are not a sufficient datum for equation (1) at a cut; the values below the target $B$ are.

*Proof by example.* Take two small models with one human and the goal "be in the garden", whose target contains the doorstep. From a state $x$ outside the target a sub-move takes the human for sure onto the doorstep; then the move that ends the event, with the discount factor $1/2$, leads to a terminal state: back into the hall, outside the target, in the first model, and into the garden in the second. At the doorstep $C = 1$ in both. But the capability at $x$ equals $B$ at the doorstep, since arriving there by a sub-move does not count: 0 in the first model and $1/2$ in the second. A cut at the doorstep with $C$ as datum cannot tell the models apart; $B$ can, and suffices because its recursion reads only the next states. In the Round domain every move into a round state ends an event, so $B$ is not needed.

### 10.4 The theorem on the exponent $\rho$

**Theorem 10.3 (truncation and the exponent $\rho$).** Let $\zeta$, $\xi$, $\eta$ and $\gamma_h$ be arbitrary, and let the datum at a cut be the metric's own quantities, including $B$ beyond the Round domain. Besides the paper's ranges, $\rho$ may be 0 or negative, and $\gamma_r$ may be 0 or at least 1.

1. If $\rho = 1$, $\rho = 0$ or $\gamma_r = 0$, the candidate (1) to (5) satisfies the truncation and the refinement axiom whenever all models compared belong to the Round domain. The capability in its general form satisfies both for all models.
2. If $\gamma_r > 0$ and $\rho$ is neither 0 nor 1, the truncation axiom fails for $L$ on every domain that contains the following two models $N$ and $N'$ of the Round domain. Both have one human, whose one goal has every state in its target, and one action for the robot and one for the human at every state. In $N$ play goes from a state $z_0$ to $z_1$ and on along a chain of 3 states that starts at $z_1$. In $N'$ it goes from $z_0$ to $z_1$ and on, by chance, along a chain of 2 states that starts at $z_1$, with probability $\theta$, or of 4, where $\theta$ in $(0, 1)$ solves $\theta S_2^{\rho} + (1 - \theta) S_4^{\rho} = S_3^{\rho}$, with $S_2 = 1 + \gamma_r$, $S_3 = S_2 + \gamma_r^2$ and $S_4 = S_3 + \gamma_r^3$ the sums along chains of 2, 3 and 4 states. As $\theta$ need not be a fraction, probabilities must be allowed to be any real numbers. If in addition $\beta_r \neq 0$ and the domain contains $N$ and $N'$ each extended by a state $z_{-1}$ before $z_0$, at which the robot chooses between $z_0$ and one further state that, with all that follows it, is the same in both, the axiom fails also for the policy (5) at $z_{-1}$. A quantity that reads that policy fails as well if the domain also contains such models in which the quantity depends on the robot's choice at $z_{-1}$; in these extensions of $N$ and $N'$ the capabilities, $I$ and $P$ do not, since the one goal contains every state.
3. With $\pi_r$ given as an argument, (1) to (3) satisfy both axioms for every $\rho$, since they do not read $L$.

So within the paper's ranges, $\rho > 0$ and $0 < \gamma_r < 1$, the truncation axiom holds for long-term power on the Round domain exactly when $\rho = 1$. (For $\rho = 1/2$ and $\gamma_r = 1$, $\theta = (2 - \sqrt{3}) / (2 - \sqrt{2})$, not a fraction.)

*Proof sketch.* A metric is *local* if its value at each state is a function of the model's data there and of its values at the states that can follow. A local metric satisfies both axioms, since working backwards along the rank from the data at a cut, or from the response of a part, fixes the same values in both models. Equations (1) to (3) and (5) are local, and so is (1) in its general form with $B$. For $\rho = 1$, $V$ is local: at a state that is not terminal

$$
V(x) = 2^{-\eta P(x)} + \gamma_r \, \mathbb{E} \left[ V(x') \right] .
$$

For $\rho = 0$, $L = 0$; for $\gamma_r = 0$, $L(x) = \rho \eta P(x)$ reads $x$ alone. For other $\rho$, $N$ and $N'$ have the same datum at $z_1$, since the sums from $z_1$ on have the same mean $\rho$-th power; but their spreads differ, and the map from the $\rho$-th power of that sum to the $\rho$-th power of the sum from $z_0$ is strictly concave or strictly convex, so by the strict Jensen inequality $V(z_0)$ differs. The full proof is in the specification.

*A counterexample*, computed for this document with exact fractions, as were other values of $\gamma_r > 0$ and $\rho$. Take $\rho = 2$ and, for simple numbers, $\gamma_r = 1$, which the theorem allows although the paper's range does not. Then $P = 0$, every state contributes 1, the sum along a trajectory is its number of states, and $\theta = 7/12$.

- At $z_1$ the models agree: $V(z_1) = 3^2 = 9$ in $N$, and $\frac{7}{12} \cdot 2^2 + \frac{5}{12} \cdot 4^2 = 9$ in $N'$. Cut at $z_1$, they become the same model with the same datum.
- Before the cut they differ: $V(z_0) = (1 + 3)^2 = 16$ in $N$, and $\frac{7}{12} \cdot 3^2 + \frac{5}{12} \cdot 5^2 = \frac{47}{3}$ in $N'$.
- For the policy, add before $z_0$ a state $z_{-1}$ at which the robot chooses between $z_0$ and a separate chain of 4 states, the same in both models, whose $V$ is 16. With $\beta_r = 1$, rule (5) takes the second action with probability $1/2$ in $N$ and $47/95$ in $N'$.

With $\rho = 1$, by contrast, $V(z_0) = 1 + V(z_1)$ in every such model. The example also shows a feature of (4): every state adds powerlessness, so, other things equal, a future with fewer states scores better. From $z_1$ on, $N'$ has $17/6$ states on average, against 3 in $N$, which is why (5) leans towards $z_0$ in $N'$. With $\rho = 2$ and $\gamma_r = 1/2$, inside the paper's ranges, $\theta = 29/81$, and $V(z_0)$ is $225/64$ in $N$ against $6059/1728$ in $N'$.

The paper notes that only for $\rho = 1$ does long-term power satisfy a Bellman equation, its equation (7), the recursion for $V$ above; the theorem recasts this as a statement about an axiom.

### 10.5 What the axioms imply for the numbers at blind spots

At an exit, a metric needs the datum of Section 10.2. Inside a skipped step, each candidate fixes which numbers it needs; three forms are proposed.

- **The replacement**, for a skipped step, given for each human and goal: a pair $(c^{\ast}, K^{\ast})$, where $c^{\ast}$ is what the metric collects inside the step (for a capability, the discounted probability of reaching the goal there) and $K^{\ast}$, the *discounted landing measure*, gives each state the probability that the step ends there without the goal reached inside, times the discount factor of getting there, a total of at most 1. So no play is counted twice. $K^{\ast}$ replaces the coarse landing law and the step's discount factor, and may charge states that the coarse law excludes; the model's own step is $c^{\ast} = 0$ with $K^{\ast}$ the landing law times the discount factor. With a pair for each step at $x$,

  $$
  B_h^{g}(x) = c^{\ast} + \sum_{x'} K^{\ast}(x')
    \left( \mathrm{hit}(m) + (1 - \mathrm{hit}(m)) \, B_h^{g}(x') \right) ,
  $$

  averaged over the draws and actions at $x$, where $m$ is the move from $x$ to $x'$, read with the coarse draw's waypoint flag.
- **Rescaling**: a non-negative multiplier for each outcome of the coarse landing law, that is, a replacement whose $K^{\ast}$ charges only those outcomes; it cannot express that Ann turns back into the kitchen.
- **Moments**: for a whole number $\rho \ge 2$, the means of the first $\rho$ powers of the sum in (4) beyond each exit; with them in the datum, the truncation axiom holds again.

*Example.* Take Ann's garden goal and the step of $M_0$ that $M_1$ describes, with the factor $0.9^{1/2}$ per half-minute. From the door end, where the entry law puts her with probability $1/2$, Ann reaches the garden after one half-minute with probability $9/10$, so $c^{\ast} = \frac{1}{2} \cdot \frac{9}{10} \cdot 0.9^{1/2} \approx 0.427$. Every other play ends after the minute, with the factor $0.9$: $K^{\ast}$ gives (garden, open, 1) $0.3645$, (hall, shut, 1) $0.0855$ and the kitchen states $0.045$ together. If the robot leaves the door as it is, Ann's capability for the garden at (hall, open, 2) is then $0.427 + 0.3645 \approx 0.791$, since from the other landing states the garden is out of reach, against $0.81$ in $M_0$ alone.

**Proposition 10.4.** For metrics whose values depend linearly, up to a constant, on the numbers given at the boundary, such as the capability with $B$, and $V$ with $\rho = 1$ for a given $\pi_r$, the refinement axiom forces the replacement: the response of a part is then an affine map, a constant plus a linear map, and $(c^{\ast}, K^{\ast})$ are exactly its constant and its coefficients.

For such metrics three cases were worked out: a fine model beneath one coarse step, as $M_1$ beneath $M_0$; a fine model of a region of a coarse one; and two models each handing play to the other at some of its exits. In the first, the pair taken from the fine model gives the same values as splicing it in if the moves that leave it carry the coarse step's waypoint flag (the *splice convention*); with the fine model's own flags, a target reached at an exit by a fine move that ends no event would not count.

**Status.** Decided: the method; the 35 axioms first without exits; (C1) without its clause; the truncation axiom with the metric's own quantities as datum. Set in the plan: the other 34 axioms as printed. Proposed: the refinement axiom, the wording of both axioms, the three forms, the splice convention. Interpretation awaiting confirmation: $B$ as one of the metric's own quantities. Proved on paper: Theorem 10.3 and Propositions 10.2 and 10.4. Derived once: that the moments suffice, and the second of the three cases. Checked by computation as well: Theorem 10.3, the moments for $\rho = 2$, the first and the third case, and the second in part. Computed for this document: the counterexample, that it favours shorter futures, and the replacement for $M_1$. Decided on 10 December 2026: the candidates that are to satisfy the truncation axiom have $\rho = 1$, and other values stay as candidates known to fail it (Section 13). Open: what the axioms force for metrics that are not linear.

## 11. Who is counted when people are born or die

The paper's candidate assumes that the same humans count at every state. Whose power counts is an argument of the metrics (Definition 7.1); for a changing population a candidate must also say which of them it sums at which state. The project lead named three candidates.

- **Everyone ever**: always sum over all humans, alive or not, the dead having one action, passing.
- **Alive then**: sum over the humans alive at the state where the sum is taken.
- **Alive now**: compute long-term power at $x$ from aggregate power summed over the humans alive at $x$, not at the later state. The motive: to avoid problems of population ethics such as the *repugnant conclusion*, that a huge population with lives barely worth living could be judged better than a smaller one living well.

*Example.* If, in a variant of $M_0$, Ben is born at the start of the second minute, then, evaluated at the start, "everyone ever" counts him at every state, "alive then" at the later states, and "alive now" not at all. The power of a human who is not alive is settled by the project lead: goals do not depend on being alive and can be attained after death (say, that one's great-great-grandchildren have a good life), and a dead human has no decisions, or one action, remaining dead. So equation (1) runs on unchanged after a death, and the capabilities of the dead are those of a human who no longer chooses.

Four axioms are proposed to tell the candidates apart. None is required: as everywhere in the project (Principle 1), the aim is to prove which candidate satisfies which axiom.

| Proposed axiom | Everyone ever | Alive then | Alive now |
|---|---|---|---|
| *Dummy human*: a human alive at no state changes nothing | fails | holds | holds |
| *No gain from a death*: if the others' behaviour does not change because of a death, the death does not raise long-term power at the states before it | holds, with equality | fails if $\eta \rho > 0$ | holds, with equality |
| *The unborn do not count*: long-term power at $x$ does not depend on humans not alive at $x$ | fails | fails | holds |
| *Truncation* (Section 10.2), with $\rho = 1$ | holds | holds | holds, if the numbers given at the cut are the continuation values for the humans alive at $x$ |

"Alive then" fails the second axiom: a death removes a positive term from the sum in (3), so aggregate power rises and, if $\eta \rho > 0$, so does long-term power before the death. For "alive now", continuing from a cut needs the sum over the humans alive at $x$, while the value that the candidate itself assigns at a cut state sums over those alive there. The project lead ruled on 10 December 2026 that the numbers given at a cut are the continuation values for the set of humans of the evaluation. Write $L^{H}$ for long-term power computed with the same set $H$ of humans at every state; "alive now" is then $L(x) = L^{H(x)}(x)$, with $H(x)$ the humans alive at $x$. For $\rho = 1$ and a fixed $H$, the expectation $V^{H} = 2^{-L^{H}}$ satisfies the recursion of Section 10.4, so one value for each cut state suffices, and "alive now" satisfies truncation. These values have to be estimated anew whenever someone is born or dies. With the capability of the dead as above, a death that leaves the world unchanged changes nothing under "everyone ever" and "alive now". Under a stronger form of the axiom, in which the world may change because the dead person no longer acts while the others are unaffected, all three candidates fail: a death can raise long-term power where the living person was believed to choose noisily, or to walk into a worse state. No candidate is recommended, and no axiom is required: the table is the result. That the unborn do not count does not put them beyond concern: their welfare can still be taken into account indirectly, through the goals and the choices of those alive.

**Status.** Decided: that the paper's candidate is meant for a constant population; the three candidates; that the candidates are told apart by axioms, none of which is required (ruling 46); that goals do not end at death and a dead human has no decisions (ruling 46). Interpretation awaiting confirmation: that a candidate's rule says which of the humans whose power counts it sums at which state. Decided on 10 December 2026: that the numbers given at a cut are continuation values for the set of humans of the evaluation. Proposed: the four axioms. Derived once: each entry of the table, and the failure of all three candidates under the stronger form. Open: the robot's rule (5) under "alive now", where its later choices are made with the humans alive then.

## 12. Discussion

**Relation to the paper.** The paper's equations stand. By decision of the project lead, the framework departs from two sentences of its prose (Sections 8 and 10.1), and keeps the paper's setting as a special case of a wider one.

**Limitations.** Every model is finite in what can happen next and ends after finitely many moves; cyclic models and endless play are not treated. For continuous models only the design of Section 4 exists; nothing about them is specified in Lean or proved. Two observations deserve attention before the paper's candidate is adopted: it can favour shorter futures (Section 10.4), and rule (5) does not see an action's effect on present power (Section 8). The design was applied to the library and the plan on 9 and 10 December 2026 (Section 14). The specification's versions 1 to 2.3 were each checked independently; edits made after the last check have not been.

**Status.** Besides summarising Sections 8 to 11, this section adds the limitations, which are open, and the state of the checks of the specification.

## 13. Questions for the project lead

1. **Make $\rho = 1$ the rule?** The project lead has said that $\rho = 1$ is the default and other values are expected to be rare; and the plan decides $\rho = 1$ for long-term power that adds up powerlessness over real time instead of over rounds, discounted at the robot's rate, with the paper's axioms restated for it. By Theorem 10.3, within the paper's ranges the paper's candidate meets the truncation axiom only for $\rho = 1$; other values need more numbers at every boundary (the moments of Section 10.5). *Recommended:* confirm $\rho = 1$ wherever the axiom is asked, and keep $\rho \neq 1$ as a candidate known to fail it. *Answered on 10 December 2026 (ruling 41):* as recommended; the larger datum of moments is not adopted.
2. **Which axioms on who is counted?** Section 11 proposes four and shows which of the three candidates satisfy them. *No recommendation:* this is a value judgement. *Deferred on 10 December 2026 (ruling 42):* the project lead decides once the table of Section 11 is complete. *Withdrawn on 10 December 2026 (ruling 46):* no axiom is required; the table is a result.
3. **The trace of Section 6, or one joint choice for the round by a mover that stands for the group?** *Recommended:* the trace, since it needs no new kind of mover and keeps each member of the group a player whose own actions stay visible. *Answered on 10 December 2026 (ruling 43):* the trace.
4. **The proposed principles.** Confirm or correct Principles 4 to 7, 9 and 10 (Section 3). *Answered on 10 December 2026 (ruling 45):* confirmed for now.

**Status.** Questions 1, 3 and 4 are answered; question 2 is withdrawn (ruling 46). Decided: that $\rho = 1$ is the default; as a decision recorded in the plan, $\rho = 1$ for long-term power added up over real time; and, on 10 December 2026, that the candidates which are to satisfy the truncation axiom have $\rho = 1$, with $\rho \neq 1$ kept as a candidate known to fail it.

## 14. Further work

The project lead reviews the specification with this document and answers the questions of Section 13. On 9 December 2026 the project lead asked that the design be applied to the library and the plan now, in parallel, without fixing anything that may later be regretted: what the questions of Section 13 and the proposals leave open stays open in the code, as an argument, a hypothesis or a named property. That revision was made on 9 and 10 December 2026. It met one point that needed a decision of the project lead: taken as a property of general models, the paper's setting is not always preserved by the product of two models as the library first defined it, because that product also has players that pair a human of one model with the robot of the other. The project lead decided on 10 December 2026 that the product is formed along a matching of the players, the robot with the robot and the humans in their listed order (the specification, Section 11.1, item 21). The specification and the library were changed accordingly on the same day. For the product in this form the library proves that the product of two models in the paper's setting is again in the paper's setting, if the robot is matched with the robot, the humans with the humans in their listed order, and the chance movers that move at the same time with each other (the specification, Section 8.4). The edits made to the specification since its last independent check are still to be checked; the paper's axioms and the results of Section 10 are then stated and proved in Lean.

**Status.** Decided: that the design is relied on only after independent checks (Principle 8). Set in the plan, and carried out on 9 and 10 December 2026: one coordinated revision of the library and the plan. Proposed: the rest of this order.

## References

- Adler, M.D. (2012) *Well-Being and Fair Distribution: Beyond Cost-Benefit Analysis*. Oxford University Press.
- Blackorby, C., Bossert, W. and Donaldson, D. (2005) *Population Issues in Social Choice Theory, Welfare Economics, and Ethics*. Econometric Society Monographs 39. Cambridge University Press.
- Da Costa, L., Parr, T., Sajid, N., Veselic, S., Neacsu, V. and Friston, K. (2020) 'Active inference on discrete state-spaces: a synthesis', *Journal of Mathematical Psychology*, 99, 102447. <https://doi.org/10.1016/j.jmp.2020.102447>
- de Moura, L. and Ullrich, S. (2021) 'The Lean 4 theorem prover and programming language', in Platzer, A. and Sutcliffe, G. (eds) *Automated Deduction – CADE 28*. Lecture Notes in Computer Science, 12699. Cham: Springer, pp. 625–635. <https://doi.org/10.1007/978-3-030-79876-5_37>
- Diamond, P.A. (1967) 'Cardinal welfare, individualistic ethics, and interpersonal comparison of utility: comment', *Journal of Political Economy*, 75(5), pp. 765–766. <https://doi.org/10.1086/259353>
- Dima, S., Fischer, S., Heitzig, J. and Oliver, J. (2025) 'Non-maximizing policies that fulfill multi-criterion aspirations in expectation', in Freeman, R. and Mattei, N. (eds) *Algorithmic Decision Theory. ADT 2024*. Lecture Notes in Computer Science, 15248. Cham: Springer. arXiv:2408.04385. <https://doi.org/10.48550/arXiv.2408.04385>
- Epstein, L.G. and Zin, S.E. (1989) 'Substitution, risk aversion, and the temporal behavior of consumption and asset returns: a theoretical framework', *Econometrica*, 57(4), pp. 937–969. <https://www.jstor.org/stable/1913778>
- Fleurbaey, M. (2010) 'Assessing risky social situations', *Journal of Political Economy*, 118(4), pp. 649–680. <https://doi.org/10.1086/656513>
- Friston, K., Da Costa, L., Hafner, D., Hesp, C. and Parr, T. (2021) 'Sophisticated inference', *Neural Computation*, 33(3), pp. 713–763. <https://doi.org/10.1162/neco_a_01351>
- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2016) 'Cooperative inverse reinforcement learning', *Advances in Neural Information Processing Systems 29*. arXiv:1606.03137. <https://doi.org/10.48550/arXiv.1606.03137>
- Hammond, P.J. (1981) 'Ex-ante and ex-post welfare optimality under uncertainty', *Economica*, 48, pp. 235–250.
- Harsanyi, J.C. (1955) 'Cardinal welfare, individualistic ethics, and interpersonal comparisons of utility', *Journal of Political Economy*, 63(4), pp. 309–321.
- Heitzig, J. (2026a) 'Steerability of a robot fleet by one overseer: mirrored axioms and their relation to human power', working note. <https://mensch72.github.io/posts/2026-11-fleet-steerability/>
- Heitzig, J. (2026) *responsibility_theory* [Lean 4 library]. Not public at present.
- Heitzig, J. and Hiller, S. (2020) 'Degrees of individual and groupwise backward and forward responsibility in extensive-form games with ambiguity, and their application to social choice problems', arXiv:2007.07352. <https://doi.org/10.48550/arXiv.2007.07352>
- Heitzig, J. and Potham, R. (2026) 'A fair objective for human-empowerment-preserving AI: desiderata, design, and likely behavioral consequences', arXiv:2608.08240. <https://doi.org/10.48550/arXiv.2608.08240>
- Kappel, K. (1997) 'Equality, priority, and time', *Utilitas*, 9(2), pp. 203–225. <https://doi.org/10.1017/S0953820800005288>
- Laidlaw, C., Bronstein, E., Guo, T., Feng, D., Berglund, L., Svegliato, J., Russell, S. and Dragan, A. (2025) 'AssistanceZero: scalably solving assistance games', *Proceedings of the 42nd International Conference on Machine Learning*, PMLR 267, pp. 32278–32305. arXiv:2504.07091. <https://doi.org/10.48550/arXiv.2504.07091>
- McKerlie, D. (1989) 'Equality and time', *Ethics*, 99(3), pp. 475–491.
- Temkin, L.S. (1993) *Inequality*. Oxford University Press.

## Appendix A. Notation

Every symbol has one meaning in the whole document. The paper writes $s$ for a state; this document writes $x$. Subscripts are labels: $h$ names a human; $r$ names the robot, and in $\pi_r$ the modeller's own movers, which in the paper's setting are the robot; $H$ in $\pi_H$ and $\pi^0_H$ follows the paper and names the believed players.

| Symbol | Meaning | Defined in |
|---|---|---|
| $M_0$, $M_1$ | the robot's coarse model of the house; its finer model of the hall | Sections 2, 9 |
| $x$, $x'$ | a state; the next state (in Section 2 the state after the next round) | Section 2; Definitions 4.1, 4.4 |
| $x_t$, $x_{t'}$ | the states of a trajectory after $t$ and $t'$ rounds | Section 2, (4) |
| $t$, $t'$ | numbers of rounds along a trajectory | Section 2, (4) |
| $X^{\top}$ | the set of terminal states | Section 2 |
| $\mathbf{1}(\cdot)$ | 1 if the condition holds, else 0 | Section 2 |
| $\mathbb{E}$ | expectation; a subscript names the policies followed | Section 2 |
| $h$ | a human | Section 2 |
| $g$ | a goal | Section 2; Definition 5.1 |
| $\mathrm{target}(g)$ | the target of a state-set goal | Section 2; Definition 5.1 |
| $\mathcal{G}_h$ | the goal set of $h$ | Section 2; Definition 5.1 |
| $\mathcal{H}$ | the set of humans in the paper's equation (3) | Section 2 |
| $a$ | an action | Section 2; Definition 4.4 |
| $\pi_r$ | the robot's policy; in general the open policy of the modeller's own movers | Section 2; Definition 6.1 |
| $\pi_h(g)$, $\pi_{-h}$ | the paper's policy of $h$ for $g$; the paper's policy of the other humans | Section 2 |
| $\pi^0_H$ | the behaviour of the humans without a goal; in general the believed behaviour without a goal | Section 2; Definition 6.2 |
| $\gamma_h$, $\gamma_r$ | the discount factors of one round for the humans and for the robot | Section 2; Definition 7.2 |
| $C_h^{g}(x)$ | the capability of $h$ for $g$ at $x$ | Section 2, (1) |
| $\zeta$ | the exponent of (2) | Section 2, (2) |
| $I_h(x)$ | individual power | Section 2, (2) |
| $\xi$ | the exponent of (3) | Section 2, (3) |
| $P(x)$ | aggregate power | Section 2, (3) |
| $\eta$, $\rho$ | the exponents of (4) | Section 2, (4) |
| $L(x)$ | long-term power | Section 2, (4) |
| $V(x)$ | $2^{-L(x)}$ | Section 2, (4) |
| $\beta_r$ | the parameter of (5) | Section 2, (5) |
| $X$ | the set of states of a world model | Definition 4.1 |
| $i$ | a mover | Definition 4.3 |
| $\mathrm{info}_i(x)$ | the information state of mover $i$ at state $x$ | Definition 4.3 |
| $e$ | a move type | Definition 4.4 |
| $y$ | a pre-move state | Definition 4.4 |
| $(e, y)$ | a draw | Definition 4.4 |
| $\ell(\cdot \mid e, y, a)$ | the landing law | Definition 4.4 |
| $m = (x; e, y, a, x')$ | a move | Definition 4.4 |
| $\mathrm{wp}(e, y)$ | the waypoint flag of a draw | Definition 4.5 |
| $d$ | a fixed duration, a non-negative real number | Definition 4.6 |
| $\mathrm{rank}(x)$ | the rank of a state | Definition 4.7 |
| $\Psi$ | the weight on states | Definition 4.8 |
| $\mu(g)$ | the volume of a goal | Definition 5.2 |
| $A_1, \dots, A_n$ | the cells of a sequence goal; $n$ its length, $k$ an index | Definition 5.3 |
| $p_0$ | the yardstick | Definition 5.3 |
| $\alpha_h$ | an aim of $h$ | Definition 5.4 |
| $\mathcal{H}(x)$ | the relevant humans at $x$ | Definition 6.2 |
| $\pi_H(\alpha_h)$, $\pi_H(g)$ | the believed behaviour while $h$ aims at $\alpha_h$, or at the target of $g$ | Definition 6.2 |
| $b$ | a belief about the present state, a law on $X$ | Section 7 |
| $V(b)$, $L(b)$ | the mean of $V$ over $b$; long-term power at a belief, $-\log_2 V(b)$ | Section 7 |
| $\omega$ | a discount rate per unit of time | Definition 7.2 |
| $D$ | the random duration of a move | Definition 7.2 |
| $\lambda$ | the rate of a clock that rings at a constant rate | Definition 7.2 |
| $\sigma$ | the probability that a clock would not ring before the time that it is conditioned to | Definition 7.2 |
| $\exp$ | the exponential function | Definition 7.2 |
| $w(m)$ | the discount factor of a move | Definition 7.2 |
| $\gamma$ | the discount factor of a duration of 1, $\exp(-\omega)$ | Definition 7.2 |
| $\mathrm{hit}(m)$ | 1 if $m$ ends an event and lands in the target, else 0 | Definition 8.2 |
| $B_h^{g}(x)$ | the value below the target | Definition 8.2 |
| $q(x' \mid x)$ | the probability that the next waypoint is $x'$ | Definition 8.4 |
| (C1) | the paper's first axiom on the capability | Section 10.1 |
| $N$, $N'$ | the two models of the counterexample | Section 10.4 |
| $z_0$, $z_1$; $z_{-1}$ | their first and second states; the state added before $z_0$ | Section 10.4 |
| $\theta$ | the probability of the chance move in Theorem 10.3 | Section 10.4 |
| $S_2$, $S_3$, $S_4$ | the sums $1 + \gamma_r$, and so on, along chains of 2, 3 and 4 states | Section 10.4 |
| $c^{\ast}$, $K^{\ast}$ | the replacement for a skipped step, given for each human and goal | Section 10.5 |

## Appendix B. Glossary

The section in brackets is where the term is explained.

- **active inference**: a theory in which agents act so as to minimise an expected free energy; a test case of the plan (1).
- **aggregate power** $P$: equation (3), individual powers combined so that the least powerful count most (2).
- **aim** $\alpha_h$: the current target of a goal: the target of a state-set goal, or the next cell of a sequence goal (5).
- **ambiguity agent**: the mover that stands for what a model leaves open without probabilities (4).
- **analyst**: whoever studies robots and humans from outside; its finest model is treated as reality (3, 9).
- **aspiration-based rule**: a decision rule that makes the expected totals of several metrics lie in a given set instead of maximising; a test case of the plan (1, 7).
- **assistance game**: a robot helps a human whose preferences it does not know (1).
- **axiom; candidate**: a property that a candidate may or may not have; a proposed metric or decision rule, or a package of them (3).
- **belief about the present state** $b$: a robot's law on the states of one of its models (7).
- **believed behaviour; believed players**: the modeller's belief about how the players other than its own movers act; those players (6).
- **blind spot**: where a model is silent (4).
- **capability** $C$: equation (1), the discounted probability of reaching a goal by pursuing it (2, 8).
- **capability at most volume; landing bound**: no goal is reached with a capability above its volume; a condition on a finest model that implies it for sequence goals (8).
- **cell**: a set of states, one element of a sequence goal (5).
- **coarse; coarse action**: lumping together what happens in a stretch of time; an action that stands for a sequence of finer actions (4).
- **consistent; contained**: named relations between two models of one modeller (9).
- **coverage**: every state lies in the target of at least one goal of each human; in the Round domain, every round state (2, 8).
- **datum**: the list of a metric's own quantities at a state, given where a model is cut (10).
- **decision rule**: a rule by which a robot chooses what to do (3).
- **discount factor**: the number by which a metric multiplies a later value: $\gamma_h$ or $\gamma_r$ per round, $\gamma$ for a duration of 1, $w(m)$ for a move (2, 7).
- **discount rate** $\omega$: devaluation of the future per unit of time (7).
- **discounted landing measure** $K^{\ast}$: for one human and goal and each state, the probability that a skipped step ends there without the goal reached inside, times the discount factor of getting there (10).
- **domain; Round domain**: a class of models on which a statement is made; the class on which the paper's equations are stated (8).
- **draw**: a move type with a pre-move state (4).
- **duration**: the time a move takes, a non-negative real number, possibly random (4).
- **entry law; exit map; correspondence; link**: the parts of the description of how two models fit together (9).
- **evaluation**: a metric with its arguments (7).
- **event-driven time**: time that jumps from one moment at which something happens to the next (4).
- **event; sub-move; waypoint; round; round state**: a run of moves that ends with a move whose draw carries the waypoint flag; an earlier move of the run; the state where an event ends; an event in which each player chooses once and then chance moves; a state where a round starts or ends (2, 4).
- **exit; terminal state**: a terminal state where the description stops although reality goes on; a state from which nothing can happen (2, 4).
- **expectation** $\mathbb{E}$: a mean over trajectories (2).
- **finest model**: the most detailed model that a modeller holds (4).
- **goal kinds**: state-set goals, sequence goals, prevention goals and utility goals (5).
- **goal; goal set; label; target**: what a human may want, with its meaning in a model; a human's collection of goals; a goal's name, independent of any model; the set of states in which a state-set goal is reached (2, 5).
- **individual power** $I$: equation (2), a human's capabilities combined (2).
- **information state**: what a mover can observe at a state (4).
- **law; landing law; law of the next draw**: a probability distribution; the law of the next state after a draw and an action; the law of the draw that comes next at a state (4).
- **library**: the project's Lean code (1).
- **long-term power** $L$: equation (4), aggregate power added up along the trajectories (2).
- **menu; move type; mover; pre-move state**: the actions available; the kind of a move, naming its mover; a player, chance or the ambiguity agent; the state in which a mover acts (4).
- **metric**: a rule that assigns numbers to states; given its arguments, a function of the state (1, 7).
- **model**: a world model together with its modeller's record (7).
- **modeller**: the analyst or a robot, whoever holds a model (3).
- **named property**: a hypothesis with a name, assumed only by the statements that need it (3).
- **one-target-at-a-time assumption**: behaviour while aiming at a cell does not depend on later cells (6).
- **open policy** $\pi_r$: the policy of the modeller's own movers, an argument of every metric (6).
- **others of** $h$: all movers except $h$ (6).
- **own movers**: the movers whose behaviour a modeller is deciding (6).
- **own quantities**: all the numbers a metric computes at a state (7).
- **paper's setting**: uncorrelated believed behaviour in which the others ignore each human's aim (6).
- **paper, the**: Heitzig and Potham (2026) (1).
- **part; boundary; response**: a set of states; where play enters or leaves it; the map from data where play leaves to quantities where it enters (10).
- **plan**: the project's written plan of work, approved by the project lead (1).
- **play**: a sequence of moves from a state to a terminal state (4).
- **policy**: a rule giving, for each state, or in general for each move type and information state, a law of the action (2, 6).
- **present state**: the state the world is in at the moment of evaluation (4).
- **project lead**: the person who directs the project (1).
- **rank**: a natural number on states that every move lowers (4).
- **real time**: time, one real variable on a single scale common to the whole project and all models; no model has a time unit of its own (4).
- **record**: the modeller's beliefs beside one world model (6).
- **refinement axiom; truncation axiom**: requirements about replacing a part of a model and about cutting a model short (10).
- **relevant humans** $\mathcal{H}(x)$: those whose power counts at a state (6).
- **replacement; rescaling; moments**: three proposed forms of the numbers at a blind spot (10).
- **repugnant conclusion**: the judgement, which the motive of "alive now" avoids, that a huge population with lives barely worth living could be better than a smaller one living well (11).
- **robot; human**: an AI system, whatever its body; a person (1).
- **specification**: the full technical statement of the design (1).
- **splicing; splice convention**: putting a finer model in place of a coarse step; the rule that moves leaving the finer model carry the coarse step's waypoint flag (9, 10).
- **state**: a situation that a model distinguishes (2, 4).
- **status words**: decided, set in the plan, proposed, interpretation awaiting confirmation, open; proved on paper, derived once, checked by computation, computed for this document (1).
- **step; move**: a state with a draw and an action, $(x; e, y, a)$; a step with its next state, $m = (x; e, y, a, x')$ (4).
- **steerability; responsibility**: how well an overseer can prevent unwanted actions of robots; degrees of responsibility for outcomes (1).
- **summary**: what a finer model says in a coarser model's terms (9).
- **trace**: the note of a player's own sub-move in its information state (6).
- **trajectory**: the sequence of waypoints passed in turn, random when everyone follows given policies; in the paper's setting, the sequence of round states (2, 4).
- **trajectory goal set; yardstick** $p_0$: all lists of given cells of positive weight; the weight of a cell of volume one (5).
- **trajectory-specific power**: $-\log_2$ of the sum in (4) along one trajectory (2).
- **uncorrelated; the others ignore the aim**: named properties of believed behaviour (6).
- **value below the target** $B$: the value of a goal at a state as if arriving there did not count (8).
- **volume** $\mu$: how much a goal counts; not a probability (5).
- **weight on states** $\Psi$: a finite measure on the states of a model (4).
- **world model**: the description of how the world can evolve (4).

## Appendix C. Decisions of the project lead

The project lead's decisions are recorded as numbered rulings and as answers to four questions in the project's notes, and as numbered decisions in the plan (Appendix D); the last row lists what is set in the plan. Section numbers in the last column are those of this document.

| Decision | Date | In one sentence | Sections |
|---|---|---|---|
| Rulings 1, 2, 7 | 3 Dec 2026 | No discount factor in a world model; discounting belongs to metrics; in assistance games a human's own discounting belongs to the human's preferences | 4, 5, 7 |
| Ruling 3 | 3 Dec 2026 | Goals are integrated with volumes, which are not probabilities | 5 |
| Ruling 4 | 3 Dec 2026 | Two kinds of believed behaviour: given a human's goal, and without a goal | 6 |
| Rulings 5, 6 | 3 Dec 2026 | Rules for an operation on models and for wording that this document does not use | not used |
| Ruling 8 | 4 Dec 2026 | Goals and behaviour given a goal are shared by all strands; four kinds of goal | 5 |
| Ruling 9 | 4 Dec 2026 | Everything beside the dynamics is per modeller; no model is common to all modellers | 3, 6, 9 |
| Ruling 10 | 4 Dec 2026 | Each robot has its own decision rule; a metric may read several models of one modeller | 7, 9 |
| Ruling 11 | 4 Dec 2026 | Models that overlap only in part must be possible from the start | 9 |
| Ruling 12 | 4 Dec 2026 | The weight on states is a finite measure; the joint behaviour reads the information states; the relevant humans depend on the state and are an argument of metrics; the paper's axioms first without exits; volume 1 in the Round domain | 4, 6, 7, 8, 10 |
| Ruling 13 | 4 Dec 2026 | A model is a summary of a part of reality at some coarseness | 9 |
| Ruling 14 | 4 Dec 2026 | Nothing is built before the basis is right | 3, 14 |
| Ruling 15 | 4 Dec 2026 | No constraint between two models; consistent and contained are named special cases | 5, 9 |
| Ruling 16 | 4 Dec 2026 | Numbers at blind spots are not in a model; they come from a finer model or an estimate | 4, 9 |
| Ruling 17 | 4 Dec 2026 | A robot models other robots as it models humans and may be unsure who is human | 4, 6 |
| Ruling 18 | 4 Dec 2026 | A coarse model folds assumed behaviour into chance, durations or ambiguity; a coarse action stands for a sequence of finer actions | 4 |
| Ruling 19 | 4 Dec 2026 | Behaviour is believed per target: the one-target-at-a-time assumption | 6 |
| Ruling 20 | 4 Dec 2026 | Durations belong to whole moves; real time is common to all models; one discount rule for all models of a modeller | 4, 7 |
| Ruling 21 | 4 Dec 2026 | One definition for all kinds of goal; volumes only for state-set and sequence goals | 5 |
| Ruling 22 | 4 Dec 2026 | The candidates are equations (1) to (5) with believed behaviours; (C1) without its averaging clause; no policy for a profile of goals; the paper's setting is a special case | 6, 8, 10, 12 |
| Ruling 23 | 4 Dec 2026 | The belief about the present state is held apart from the models; a metric is a function of the state | 7 |
| Ruling 24 | 4 Dec 2026 | The entry law belongs to the link; no rule for ambiguity is fixed | 7, 9 |
| Ruling 25 | 4 Dec 2026 | Each modeller holds its own models; the analyst's finest is reality; every model has its own weight on states; the yardstick belongs to the goal set | 4, 5, 9 |
| Ruling 26 | 5 Dec 2026 | No required relation between behaviour given a goal and behaviour without one | 6 |
| Ruling 27 | 5 Dec 2026 | Discount rates are only in metrics and may depend on the human and the state | 7 |
| Ruling 28 | 5 Dec 2026 | The paper's candidate has a constant population; who is counted otherwise differs between candidates and is to be governed by axioms | 8, 11 |
| Ruling 29 | 5 Dec 2026 | Truncation is to be an axiom; whether it forces $\rho = 1$ is to be shown | 10 |
| Ruling 30 | 5 Dec 2026 | How numbers at blind spots are used is a choice of each candidate; only candidates and axioms are proposed | 7, 10 |
| Ruling 31 (a) | 5 Dec 2026 | What crosses a boundary is the metric's own quantities there | 10 |
| Ruling 31 (b) | 5 Dec 2026, revised 6 Dec 2026 | The project lead reviews a short summary of the specification; since 6 December, an introduction for newcomers without a page limit | this document |
| Ruling 32 | 6 Dec 2026 | The principles of the project: four decided, six proposed (confirmed by ruling 45) | 3 |
| Ruling 33 | 6 Dec 2026 | The abstract and the introduction say what this document is about and does, naming all strands; results are stated only where they are developed | 1 |
| Ruling 34 | 7 Dec 2026 | Continuous models enter only through two laws, the next event and the time spent before it; ordinary differential equations with events are the one kind built; stochastic differential equations are posited without construction; partial differential equations by discretising space | 4, 12 |
| Ruling 35 | 7 Dec 2026 | Active inference and aspiration-based rules, the plan's two test cases, are placed in this document and the specification | 1, 7 |
| Ruling 36 | 9 Dec 2026 | The orders of aggregation in which each human's power is first aggregated over time and trajectories are typed and examined, with their motivation in welfare theory | 8 |
| Ruling 37 | 9 Dec 2026 | The design is applied to the library and the plan now, in parallel, with what is open kept open | 14 |
| Ruling 38 | 10 Dec 2026 | Time is measured on one scale for the whole project; durations are non-negative real numbers; no model has a time unit, and no duration is a whole number of units | 4, 7 |
| Ruling 39 | 10 Dec 2026 | The product of two models is formed along a matching of the players: the robot with the robot, the humans in their listed order | 14 |
| Ruling 40 | 10 Dec 2026 | The goal types of the first version of the library stay in it, unused, until the trial layer is moved into the library | none |
| Ruling 41 | 10 Dec 2026 | The candidates that are to satisfy the truncation axiom have $\rho = 1$; other values stay as candidates known to fail it | 10, 13 |
| Ruling 42 | 10 Dec 2026 | Which axioms on who is counted are required is decided once their table is complete (withdrawn by ruling 46: no axiom is required); the numbers given at a cut are continuation values for the set of humans of the evaluation; the unborn can count indirectly, through the goals and choices of those alive | 10, 11, 13 |
| Ruling 43 | 10 Dec 2026 | Within a round, a player's information state keeps a trace of its own action, which only the joint law of the later draws reads | 6, 13 |
| Ruling 44 | 10 Dec 2026 | For the paper's axioms that fail as printed, weaker forms are sought now, and the full forms are to be proved later as limits under special conditions (done for now: a private report, checked; plan task 3.11) | none |
| Ruling 45 | 10 Dec 2026 | The six proposed principles are confirmed for now | 3, 13 |
| Ruling 46 | 10 Dec 2026 | Goals do not end at death, and a dead human has no decisions; no axiom is required: the work proves which candidates satisfy which axioms, which axioms force which forms, and which are incompatible | 11, 13 |
| Answer 1 | 4 Dec 2026 | The volumes of a human's goals are given with the goal set | 5 |
| Answer 2 | 4 Dec 2026 | The weight on states belongs to the world model, the yardstick to the goal set; the volume of a list of cells; a goal's contribution to (2); capability at most volume | 4, 5, 8 |
| Answer 3 | 4 Dec 2026 | Joint behaviour may be correlated, except in the analyst's finest model | 6 |
| Answer 4 | 4 Dec 2026 | The believed players include those whose power no metric counts; the motive of "alive now" | 6, 11 |
| Unnumbered | 3 Dec 2026 | $\rho = 1$ is the default, and other values are expected to be rare | 13 |
| Unnumbered | 4 Dec 2026 | The family of duration laws | 4 |
| Plan decisions 1, 2, 5, 11, 16 | by 3 Dec 2026; decision 16 on 3 Dec 2026 | Waypoints (1); $\rho = 1$ for long-term power added up over real time (2); the ambiguity agent (5); the rank, so that every play ends (11); the Round domain, with one robot, a round state observed by all, and coverage (16) | 4, 8, 13 |
| Set in the plan | by 3 Dec 2026 | One mover per move; simultaneity as unseen sub-moves; event-driven time; states need not be finitely many; menus may depend on the information state; the paper's axioms other than (C1) formalised as printed; one coordinated revision of the library and the plan | 4, 10, 14 |

## Appendix D. For readers with the repository

- **The specification** is `notes/model-design.md`, Version 2.3 with its later corrections, Sections 0 to 15. Its Sections 1 and 2 hold Section 4 of this document (world models and time; its Section 2.13 the continuous models); its Section 6.7 the orders of aggregation; its Section 7.5 the aspiration-based rules; its Section 3 the joint behaviour and the trace (Section 6 here); its Section 4 the weight on states; its Section 5 the goals (Section 5 here); its Section 6 the record, the named properties and the candidate metrics (Sections 6 and 8 here); its Section 7 the arguments of an evaluation, the numbers at blind spots, the belief and ambiguity (Sections 7 and 10.5 here); its Section 8.7 the axioms and the theorem (Section 10 here); its Section 8.8 the table of places where it fixes how a metric behaves; its Section 9 several models (Section 9 here); its Section 11 what is open.
- **Rulings and answers** are in `notes/what-belongs-where.md`, Section 1 (rulings 1 to 43) and Section 7 (answers 1 to 4); Section 9 there lists corrections.
- **Several models** are worked out in `notes/model-families.md`.
- **The plan** is `plan.md`. Its Section 2.1 names the five strands and its Section 5.1 holds the plan's own design principles; its decision 16 defines the Round domain, and its decision 2 sets $\rho = 1$ for long-term power added up over real time (the plan says "in continuous time"); tasks 2.1 (e) and 3.8 (c) of its workplan formalise the paper's axioms as printed; the project lead's statement that $\rho = 1$ is the default is recorded in its Section 5.4.
- **Lean and scripts.** Since the revision of 9 and 10 December 2026 (Section 14) the library follows the specification: the game forms of its core carry durations, and the types above the core (world models with their weight on states, goal sets, the record of beliefs, the inputs at blind spots, the metric's weights) are trial files in `Trial/Models/` and `Trial/Power/`. Which statements about them are proved in the library, and which are stated without proof, is listed in the specification, Sections 8.5 and 10.4. The earlier scratch files in Lean, and the scripts that recompute the numbers of the specification and of this document, are kept with the project's private review material and are not public.
- **Terms that differ from the specification.** This document says *move type* and *pre-move state* where the specification says event type and pre-event state; *believed behaviour* for its joint policy; *trace* for a mover's own sub-move kept in its information state; *discount factor of a move* for its weight of a move; *discounted landing measure* for its discounted landing kernel; *replacement* for the pair of its `StepInput`; *rescaling* for its factor form.
