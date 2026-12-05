# Models and metrics: a short summary of the specification, Version 2.2

This is a summary of `model-design.md`, Version 2.2, for reading first (ruling 31 (b)). It
states what the specification says in plain words, without Lean code and without the record
of checks. It agrees with the long note; where it simplifies, it says so. Each item ends with
the section of the long note where the details stand. Nothing here, and nothing in the long
note, is applied to the code yet (ruling 14).

Notation: $h$ a human, $g$ or $g_h$ a goal of $h$, $s$ a state, $u$ the time unit of a model in
real time, $\omega$ a discount rate per unit of real time, $\gamma = e^{-\omega u}$ the factor
per time unit.

## 1. Who holds what

- **A modeller** is the analyst or a robot. Each holds a hierarchy of models of its own; no
  model is shared between agents. The analyst's finest model is taken as reality, and a
  robot's models are part of that robot's state in it. *(Section 0)*
- **What a modeller holds**: models, each a world model with a record of the other players;
  links between its models; numbers at the blind spots of its models, kept beside the metric
  that uses them; and for each model a belief about the present state, as a separate item.
  *(Sections 0, 1.2)*
- **Whose behaviour is open.** Only the modeller's own movers have an open policy, written
  $\pi_r$; it is the argument of the metrics. Everybody else, humans and other robots alike, is
  a *believed player*, whose behaviour the modeller believes and records. *(Sections 0, 3.4)*
- **A metric** is a function of one modeller's models and of the metric's own parameters. Each
  robot has its own decision procedure, which may combine several metrics. *(Section 0)*

## 2. What a world model contains

- The *game*: the movers (players, chance, and an ambiguity agent for what the modeller holds
  no probabilities about), the states, the events and menus, what each mover observes (its
  information state), the law of the next event, where a move lands, which events end a step
  (waypoints), and a rank that every move lowers, so that play ends. *(Sections 1.2, 2.5)*
- *Time*: for every whole move (start state, event, action, end state) a law of how long it
  takes, and the length of the model's time unit in real time. Real time is common to all
  models. *(Section 2)*
- *A weight on the states*: the importance measure $\Psi$; in a discrete model a weight vector,
  by default one per state. Every model of every modeller has its own. *(Sections 4, 8.2)*
- *Not in a world model*: the present state, the behaviour of the other players (that is in
  the record), and any number of a metric, such as a discount rate. *(Sections 1.2, 2.1)*

## 3. Goals

- **Kinds** (ruling 21): reaching a set of states; passing a sequence of cells, one at each
  waypoint; utility goals, whose meaning a later task designs. Only the "lumpy" kinds,
  state-set goals and trajectory goals, carry a *volume* $\mu(g)$, which is not a probability.
  *(Section 5.1)*
- **Goal sets.** For each human, a collection of goals with what each means, its aims, and its
  volume. The trajectory goal set of a model has as goals the finite sequences of cells, with
  the volume
  $$\mu(c_1,\dots,c_k) = \prod_{i=1}^k \frac{\Psi(c_i)}{p_0},$$
  where $p_0$, the yardstick, is stored with the goal set. *(Section 5.2)*
- **Aims and legs.** Believed behaviour is given per *target*. A sequence goal is pursued leg
  by leg: while cell $c_i$ is the next target, the believed behaviour is that for $c_i$. That it
  does not depend on the later targets is a named assumption ("one target at a time").
  *(Section 5.3)*
- **Capability at most volume**, and a *landing bound* that implies it at the finest
  resolution, are named properties, not laws. *(Section 5.6)*

## 4. Believed behaviour

- **The record** of a modeller holds: which movers are its own; which humans are relevant at
  each state; each human's goal set; and two believed joint behaviours of the believed players:
  $\pi_H(g_h)$ while human $h$ pursues $g_h$, and $\pi^0_H$ with no goal singled out.
  *(Section 6.1)*
- **Joint, possibly correlated.** A believed behaviour is one law for the joint action, read
  from the tuple of the players' information states; it may correlate their choices.
  *(Sections 3.1, 3.2)*
- **No law relates $\pi_H(g_h)$ to $\pi^0_H$** (ruling 26). Statements that need a relation
  name it as an assumption:
  - *the others ignore the aim of $h$*: what the players other than $h$ do in an event has the
    same law for every aim of $h$;
  - *the others act as without a goal*: that law is the one under $\pi^0_H$;
  - *uncorrelated*: each player's law depends on its own information only.
- **The paper's setting** is "uncorrelated" together with "the others ignore the aim", for
  every relevant human, at every state that is not terminal. The second alone is not enough:
  if under one aim of $h$ two humans choose alike, (L, L) or (R, R), and under another unlike,
  each human still chooses L half of the time, but a goal "both choose alike" has capability 1
  under the first law and $1/2$ under the product of the marginals. *(Section 6.3)*
- **Writing simultaneous choices one after another.** A round in which several people choose at
  once is written as hidden sub-moves. After a person has chosen, their information records
  their own action for the rest of the round; only the later draws of the joint law read it,
  never the person's own choice. This is bookkeeping, not a ruling; the alternative, one joint
  draw per round, is open. *(Section 3.3; Section 11.1, item 16)*

## 5. Links between models

- **A link** from one model to another says which states can describe the same situation (the
  correspondence), where the description passes to the other model (at an exit, with the exit
  map), and with which law a finer model starts beneath a coarse state or action (the entry
  law). It belongs to neither model. *(Section 9.1)*
- **What was examined** on paper: a fine model beneath one coarse step; two levels of the
  user's example; two models neither of which contains the other. For the last, a linear
  quantity solves one joined system $v = d + Wv$ over the hand-overs, which is well posed if
  the powers $W^n$ tend to 0. No constraint between two models is a law (ruling 15).
  *(Section 9.2; `model-families.md`, Sections 3, 6, 7)*

## 6. What an evaluation takes

- the model (world model and record), the own policy $\pi_r$, the metric's parameters with its
  discount rule, and the numbers at the blind spots in the form that the metric fixes.
  *(Section 7.1)*
- **Not the belief.** A metric stays a function of the state (ruling 23). What is done when the
  state is not known is the rule of the decision procedure. For quantities that are linear in
  the starting law the value at a belief $b$ is the mean; for $L$ below it follows that
  $$L(b) = -\log_2 \mathbb{E}_{s\sim b}\, 2^{-L(s)}.$$
  For the others ($I_h$, $P$) nothing follows. *(Section 7.3)*
- **Not a rule for ambiguity**: each metric states its own (ruling 24). *(Section 7.4)*

## 7. Metrics

- **Abstract objects.** Goal-attainment capability, individual power, the count, present,
  trajectory and long-term aggregate power, each in a general form and in a form for the first
  domain (synchronous rounds, one time unit per step). They take the model, the record, the
  discount rule and the own policy; none takes a list of humans, since whom to count is the
  candidate's rule. They are stated for models without blind spots; a candidate for models
  with blind spots takes a type of data that the candidate fixes. *(Section 8.1)*
- **The candidate metrics** are equations (1) to (5) of the paper, written with the two
  believed behaviours. In the first domain, with $\mathcal S^\top$ the terminal states
  *(Section 6.6)*:

$$C_h^{g_h}(s) = 1(s\in g_h) + 1(s\notin g_h\cup\mathcal S^\top)\,\gamma_h\,
\mathbb{E}_{s'\sim s,\,\pi_H(g_h),\,\pi_r}\, C_h^{g_h}(s') \qquad (1)$$

$$I_h(s) = \log_2 \sum_{g_h\in\mathcal G_h} C_h^{g_h}(s)^\zeta \qquad (2)$$

$$P(s) = -\log_2 \sum_{h\in\mathcal H} 2^{-\xi I_h(s)} \qquad (3)$$

$$L(s_t) = -\log_2 \mathbb{E}_{s_{\ge t}\sim s_t,\,\pi^0_H,\,\pi_r}
\Big(\sum_{t'\ge t}\gamma_r^{\,t'-t}\, 2^{-\eta P(s_{t'})}\Big)^{\rho} \qquad (4)$$

$$\pi_r(s)(a_r) \propto
\Big(\mathbb{E}_{s'\sim s,\,a_r,\,\pi^0_H}\, 2^{-L(s')}\Big)^{-\beta_r} \qquad (5)$$

- **Discounting** is the metric's (ruling 27). This candidate has a rate $\omega_r$ for the
  robot and one, $\omega_h$, for all humans, so $\gamma_h = e^{-\omega_h u}$ and
  $\gamma_r = e^{-\omega_r u}$. Other candidates may give each human, or each state, its own
  rate; the general objects take a rule from which the discount of every move follows, given
  the duration law of the move and the time unit. *(Sections 2.7, 6.6, 8.1)*
- **Who is counted** is part of each candidate (ruling 28). The paper's candidate is defined
  for a constant population. For a changing one three candidates are named: (A) all humans,
  dead ones with the single action "pass"; (B) the humans alive where the sum (3) is taken;
  (C) the humans alive at the state where $L$ is evaluated. *(Section 6.6)*
- **Beyond the first domain** only (1) and (2) have general forms: (1) with a discount per
  move, (2) as an integral over the goal set, in which a goal contributes
  $\mu(g)^{1-\zeta}\, C(g)^\zeta$. The general forms of (3) to (5) are not written.
  *(Sections 5.4, 6.6)*
- **Numbers at blind spots.** Where a model stops (an exit), skips a step, lumps people into
  one player, or leaves people to chance, a metric needs numbers that the model does not
  contain. Their form is the candidate's (ruling 30). Three candidates are on the table:
  - *the replacement*: for a skipped step, what is collected inside it, $c^{\ast}$, and a
    discounted landing measure $K^{\ast}$ of total mass at most 1. For a goal of reaching the
    set $g$, with $B$ the value below the target and $\mathrm{hit}=1$ when a waypoint lands in
    $g$, the value is $C(x) = 1$ in $g$ and $C(x) = B(x)$ elsewhere, where

    $$B(x) = 1(x\in\mathcal S^\top)\,\mathrm{boundary}(x) + \mathbb{E}\Big(c^{\ast} + \sum_{x'}
    K^{\ast}(x')\big(\mathrm{hit} + (1-\mathrm{hit})\,B(x')\big)\Big).$$

    When the numbers come from a finer model, the move out of it carries the coarse step's
    waypoint flag;
  - *the factor*: a weight on the coarse model's own landing law; it can express only those
    $K^{\ast}$ that land where the coarse model lands;
  - *moments*: for $\rho\ne 1$, several numbers per exit (below).

  *(Section 7.2; simplified here: the formula is shown for a goal of reaching a set only)*

## 8. Axioms

- **Truncation** (proposed, ruling 29). If a model is cut off at some states, and one is told
  the metric's own values there as computed in the full model (ruling 31), the values before
  the cut follow from the cut-off model and those values.
- **Refinement** (proposed). If a part of a model is replaced by another description, the values
  outside it depend on the part only through its *response*: the map from the values where play
  leaves the part to the values where it enters. Truncation is the case in which play never
  comes back.
- **Theorem** (proved on paper and checked with exact arithmetic). Let $\gamma_r > 0$. The
  candidate metric satisfies truncation, and refinement, if $\rho = 1$ or $\rho = 0$. If
  $\rho\notin\{0,1\}$, truncation fails as soon as the models allowed include a few very simple
  ones: one human whose only goal contains every state, one action each, a chance move with a
  suitable probability, and paths of 2, 3 and 4 states. If $\gamma_r = 0$ it holds for every
  $\rho$. The reason: with $\rho = 1$, $V = 2^{-L}$ satisfies
  $V(s) = 2^{-\eta P(s)} + \gamma_r\,\mathbb{E}\,V(s')$, a recursion in values at the next
  states; with $\rho \ne 1$ the value before a cut depends on more of the law of the future
  sum than the metric's own value at the cut reports. Smallest example ($\rho = 2$,
  $\gamma_r = 1$): two models agree up to the cut and have the value $V = 9$ there, but
  $V = 16$ and $V = 47/3$ one step earlier.
  *(Section 8.7)*
- **What the axioms force at blind spots.** Equations (1) to (3) and (5) satisfy both axioms;
  so does (4) with $\rho = 1$. For a metric that is linear in the values at the boundary, the
  response of a part is exactly a pair $(c^{\ast}, K^{\ast})$, so refinement asks for the
  data of the replacement candidate; the factor candidate is enough only where the two models
  land on the same states. For whole numbers $\rho\ge 2$ the moments of the future sum up to
  $\rho$ would restore truncation; for other $\rho$ no finite datum is known. *(Section 8.7)*
- **Who is counted.** Four axioms are proposed to tell (A), (B) and (C) apart: a human who is
  never alive changes nothing (A fails); a death never raises long-term power (B fails); humans
  not yet born do not count (A and B fail); truncation (C fails where someone is born or dies).
  *(Section 6.6)*
- **Everything else** that the long note fixes about a metric is listed in one table, each
  place marked as a candidate's choice, a proposed axiom, a named assumption, or a ruling.
  *(Section 8.8)*

## 9. Open choices, with recommendations

- The own action in the information state within a round: keep it as bookkeeping (recommended)
  or draw each round jointly. *(Section 11.1, item 16)*
- Numbers at blind spots: carry the replacement candidate for the linear part, the factor as its
  special case, and moments only if $\rho\ne 1$ stays. *(Section 11.1, item 17)*
- Who is counted: the paper's candidate on a constant population only; (A), (B), (C) as
  candidates for other domains. *(Section 11.1, item 18)*
- The duration of an event sits on the move that ends it; legality and "uncorrelated" are asked
  only at the draws that a model actually makes. *(Section 11.1, items 1, 3, 19)*
- The rest are technical choices of names and representations. *(Section 11.1)*

## 10. What is not settled

- **Three questions for the user** (Section 11.3): should a metric be computable from a cut-off
  model, which fixes $\rho = 1$; which of the axioms on who is counted are wanted; and a
  confirmation of the bookkeeping of the own action within a round.
- How the sum in (4) reads the durations of steps, and the general forms of (3) to (5).
  *(Section 6.6)*
- Families of more than two models, sequence goals across models, and how a robot stores and
  updates its models; its decision procedure. *(Sections 9.2, 11.2)*
- A few statements are not yet proved in Lean, among them that every joint law gives laws of
  the record that are probabilities, and the landing bound with numbers at blind spots.
  *(Section 11.2, item 14)*
- Version 2.2 has not been checked independently, and the batch that applies it is not
  started. *(Header; Section 10)*
