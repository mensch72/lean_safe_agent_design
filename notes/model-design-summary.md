# Models and metrics: a short summary of the specification, Version 2.3

A summary of `model-design.md`, Version 2.3, for reading first (ruling 31 (b)), without Lean
code and without the record of checks. Each item names the section of the long note. Nothing is
applied to the code yet (ruling 14).

Notation: $h$ a human, $g$ a goal, $s$ or $x$ a state, $u$ a model's time unit in real time,
$\omega$ a discount rate per unit of real time, $\gamma = e^{-\omega u}$ the factor per time unit.
In plain words:

- a **draw** is what a model picks next: an event type and the state before the event; the
  event's mover then acts, and the move lands in a new state;
- a **waypoint** is a draw that ends an event; a goal counts as reached only when a waypoint
  lands in it;
- $B$, the **value below the target**, is the capability of a goal at a state when arriving
  there does not count as reaching the goal.

## 1. Who holds what

- **A modeller**, the analyst or a robot, holds its own hierarchy of models; none is shared.
  The analyst's finest model is taken as reality. *(Section 0)*
- **It holds** models, each a world model with a record of the other players (one record per
  model is a reading of rulings 9 and 25); links between them; numbers at their blind spots,
  beside the metric that uses them; and for each model a belief about the present state, as a
  separate item (ruling 23). *(Sections 0, 1.2)*
- **Only its own movers** have an open policy, $\pi_r$, the argument of the metrics; everybody
  else, humans and other robots, is a *believed player* (ruling 17). A metric is a function of
  the modeller's models and of its own parameters; a robot's decision procedure may combine
  several. *(Sections 0, 3.4)*

## 2. What a world model contains

- *The game*: movers (players, chance, an ambiguity agent), states, events and menus,
  information states, the law of the next draw, where a move lands, which draws end an event
  (waypoints), and a rank that every move lowers. *(Sections 1.2, 2.5)*
- *Time* (ruling 20): a law of the duration of every whole move, and the length of the model's
  own time unit in real time; real time is common to all models. *(Section 2)*
- *A weight on the states*, $\Psi$: in a discrete model by default the weight 1 on every state
  (counting measure); every model has its own (ruling 25). *(Sections 4, 8.2)*
- *Not in it*: the present state; the behaviour of the other players at the model's own
  decision points (it is in the record); any number of a metric, such as a discount rate. What a
  coarse model does not resolve is folded into its chance laws, durations or ambiguity
  (ruling 18). *(Sections 1.2, 1.3)*

## 3. Goals

- **Kinds** (ruling 21): reaching a set of states; passing a sequence of cells, one per
  waypoint; utility goals, designed later. The first two carry a *volume* $\mu(g)$, not a
  probability. A trajectory goal set stores its yardstick $p_0$, and a goal made of the cells
  $c_1, \dots, c_k$ has the volume below. *(Sections 5.1, 5.2)*

$$
\mu(c_1,\dots,c_k) = \prod_{i=1}^k \frac{\Psi(c_i)}{p_0}.
$$

- **Aims** (ruling 19): believed behaviour is given per target; a sequence goal is pursued leg
  by leg, and that a leg ignores later targets is a named assumption. *(Section 5.3)*
- **Capability at most volume** and a *landing bound* are named properties, not laws.
  *(Section 5.6)*

## 4. Believed behaviour

- **The record** holds the modeller's own movers; the humans relevant at each state; each
  human's goal set; and two believed joint behaviours of the believed players: $\pi_H(g_h)$
  while $h$ pursues $g_h$, and $\pi^0_H$ with no goal singled out (ruling 22). Each is one law
  of the joint action, read from the tuple of information states, possibly correlated
  (ruling 12). *(Sections 3.2, 6.1)*
- **No law relates $\pi_H(g_h)$ to $\pi^0_H$** (ruling 26). Statements name what they assume:
  the others *ignore the aim* of $h$; they *act as without a goal*; *uncorrelated*.
  *(Section 6.3)*
- **The paper's setting** is "uncorrelated" (for the joint law and the laws under the aims of
  relevant humans' goals) and "the others ignore the aim", for every relevant human, at states
  that are not terminal. The second alone is not enough: if under one aim two humans choose
  alike, (L, L) or (R, R), and under another unlike, each still chooses L half of the time, but
  "both choose alike" has capability 1, against $1/2$ under the product of the marginals.
  *(Section 6.3)*
- **The paper's policy for a profile of goals** is not a datum; averaging it is one named way
  of obtaining $\pi_H(g_h)$ and $\pi^0_H$ (ruling 22 (ii)). *(Section 8.6)*
- **Simultaneous choices** are hidden sub-moves; a person's own action is recorded for the rest
  of the round and read only by later draws. This is bookkeeping; one joint draw per round is
  the alternative. *(Sections 3.3; 11.1, item 16)*

## 5. Links between models

A link says which states of two models describe the same situation, where one model hands over
to the other (at an exit), and with which law a finer model starts beneath a coarse step; it
belongs to neither model. Two models that hand over to each other give a linear quantity as the
solution of one joined system $v = d + Wv$, well posed if $W^n \to 0$. No constraint between two
models is a law (ruling 15). *(Section 9; `model-families.md`)*

## 6. What an evaluation takes

- The model, the own policy $\pi_r$, the metric's parameters with its discount rule, the numbers
  at blind spots in the form that the metric fixes, and, for metrics that aggregate over humans,
  the humans whose power counts, by default the relevant humans (ruling 12). *(Section 7.1)*
- **Not the belief** (ruling 23): a metric is a function of the state. For quantities linear in
  the start law, such as a capability and $2^{-L}$, the value at a belief $b$ is the mean, so
  *(Section 7.3)*

$$
L(b) = -\log_2 \mathbb{E}_{s\sim b} 2^{-L(s)}.
$$

- **Not a rule for ambiguity**: each metric states its own (ruling 24). *(Section 7.4)*

## 7. Metrics

- **Abstract objects** for capability, individual power, the count, and present, trajectory and
  long-term aggregate power. The general ones take what an evaluation takes (Section 6 above),
  except numbers at blind spots: they are objects of models without exits or blind spots; the
  first-domain ones (synchronous rounds, time unit 1) fix their factors. An object for
  models with blind spots takes data of a type that its candidate fixes, for each human and goal
  (ruling 30). *(Section 8.1)*
- **The candidate metrics** (ruling 22) are equations (1) to (5) of the paper with the two
  believed behaviours; in the first domain, with $\mathcal S^\top$ the terminal states:

$$
C_h^{g_h}(s) = 1(s\in g_h) + 1(s\notin g_h\cup\mathcal S^\top) \gamma_h
\mathbb{E}_{s'\sim s, \pi_H(g_h), \pi_r} C_h^{g_h}(s') \qquad (1)
$$

$$
I_h(s) = \log_2 \sum_{g_h\in\mathcal G_h} C_h^{g_h}(s)^\zeta \qquad (2)
$$

$$
P(s) = -\log_2 \sum_{h\in\mathcal H} 2^{-\xi I_h(s)} \qquad (3)
$$

$$
L(s_t) = -\log_2 \mathbb{E}_{s_{\ge t}\sim s_t, \pi^0_H, \pi_r}
\Big(\sum_{t'\ge t}\gamma_r^{t'-t} 2^{-\eta P(s_{t'})}\Big)^{\rho} \qquad (4)
$$

$$
\pi_r(s)(a_r) \propto \Big(\mathbb{E}_{s'\sim s, a_r, \pi^0_H} 2^{-L(s')}\Big)^{-\beta_r}
\qquad (5)
$$

- **The paper's axioms**: (C1) without its clause that the others' policy is averaged over all
  goals; the others as printed (ruling 22 (i)). *(Section 8.6)*
- **Discounting** is the metric's (ruling 27). A rate is per unit of real time, and the rate
  rule is the same in all models of one modeller (ruling 20 (ii)). Here: $\omega_r$ for the
  robot, $\omega_h$ for all humans. Other candidates may let the rate depend on the human and
  the state; how such a rate at a coarse state relates to the finer states it summarises is a
  later consistency requirement (a reading recorded with ruling 27). *(Sections 2.1, 2.7)*
- **Who is counted.** Whose power counts is an argument (ruling 12); who is summed where is each
  candidate's rule, within it (ruling 28; a reading). The paper's candidate needs a constant
  population. Otherwise: (A) all humans, the dead with the single action "pass"; (B) those alive
  where (3) is summed; (C) those alive where $L$ is evaluated. *(Section 6.6)*
- **Beyond the first domain** only (1), with a weight per move, and (2), an integral over the
  goal set with contributions $\mu(g)^{1-\zeta} C(g)^\zeta$ (goal integration: ruling 3; this
  form, for $\zeta > 0$, is the note's), have general forms.
  *(Sections 5.4, 6.6)*

**Numbers at blind spots** (rulings 16, 30), where a model stops (an exit), skips a step, lumps
people into one player, or leaves people to chance, are not part of a model: they come from a
finer model, or are the robot's estimate, possibly a bracket (a lower and an upper number, used
where the formula is monotone). Their form is the candidate's *(Section 7.2)*:

- *the replacement*: for a skipped step, what is collected inside it, $c^{\ast}$, and a discounted
  landing measure $K^{\ast}$ of mass at most 1. For reaching $g$, with $\mathrm{boundary}(x)$ the
  value below the target given at an exit $x$ and $\mathrm{hit} = 1$ when a waypoint lands in $g$:
  $C = 1$ in $g$, else $C = B$ with $B$ below. The move into a finer model is no waypoint, and its
  exit moves carry the coarse step's waypoint flag;
- *the factor*: a weight on the coarse landing law, enough only where the finer model lands
  only where the coarse one lands;
- *moments*: for $\rho\ne 1$, several numbers per exit.

$$
B(x) = 1(x\in\mathcal S^\top) \mathrm{boundary}(x) + 1(x\notin\mathcal S^\top)
\mathbb{E}_{(e,y),a}\Big(c^{\ast} + \sum_{x'} K^{\ast}(x')\big(\mathrm{hit}
+ (1-\mathrm{hit}) B(x')\big)\Big)
$$

## 8. Axioms

- **Truncation** (asked for by ruling 29; its datum fixed by ruling 31 (a)): cut a model at some
  states and give it the metric's own quantities there, as in the full model (ruling 31 (a)); the
  values before the cut must follow. **Refinement** (proposed): values outside a part depend on it
  only through its *response*, from the values where play leaves it to those where play enters.
  *(Section 8.7)*
- **What is handed across.** For (1) beyond the first domain it must include $B$: where the move
  into a target state $t$ is no waypoint, (1) reads $B(t)$, which $C(t) = 1$ does not report.
  Reading, to be confirmed: $B$ counts as one of the metric's own quantities (ruling 31 (a) names
  $C$ and $2^{-L}$ for the paper's candidate). In the first domain every move into a round state
  ends a round, and targets are sets of round states, so $C$ suffices. *(Sections 7.2, 8.7)*
- **Theorem** (proved on paper, checked exactly). On models of the first domain: if
  $\rho\in\lbrace 0,1\rbrace$ or $\gamma_r = 0$, truncation and refinement hold; if
  $\gamma_r > 0$ and $\rho\notin\lbrace 0,1\rbrace$, truncation fails as soon as the domain has
  a few simple models (one human whose one goal contains every state, one action each, a chance
  move, paths of 2, 3 and 4 states). For $\rho = 1$, $V = 2^{-L}$ satisfies
  $V(s) = 2^{-\eta P(s)} + \gamma_r \mathbb{E} V(s')$; otherwise the value before a cut needs
  more of the law of the future sum. Smallest example: $\rho = 2$, $\gamma_r = 1$,
  $p = 7/12$; $V = 9$ at the cut in both models, $16$ and $47/3$ one step earlier.
  *(Section 8.7)*
- **What the axioms force.** With $\pi_r$ given, (1) to (3) satisfy both axioms; (4), and with
  it (5) and everything that reads $\pi_r$ from (5), satisfy them exactly when
  $\rho\in\lbrace 0,1\rbrace$ or $\gamma_r = 0$ (for (5) the converse needs $\beta_r \ne 0$
  and a model in which the robot has a choice). For a metric linear in the boundary values the
  response of a part is exactly a pair $(c^{\ast}, K^{\ast})$: refinement asks for the
  replacement. For whole $\rho\ge 2$ the moments of the future sum up to $\rho$ would restore
  truncation with a wider datum than the metric's own values; for other $\rho$ no finite datum
  is known. *(Section 8.7)*
- **Who is counted.** Proposed: a human never alive changes nothing (A fails); a death never
  raises long-term power (B fails for $\eta\rho > 0$; A and C not examined); the unborn do not
  count (A and B fail); truncation for $\rho = 1$ (C fails where someone is born or dies).
  *(Section 6.6)*
- One table lists every place where the note fixes how a metric behaves, and of which kind.
  *(Section 8.8)*

## 9. Open choices and questions

- Recommended: the own action within a round as bookkeeping; the replacement for the linear
  part, the factor as its special case, moments only if $\rho\ne 1$ stays; the paper's
  candidate on a constant population, (A), (B), (C) elsewhere; the duration of an event on the
  move that ends it; legality and "uncorrelated" only at the draws a model makes.
  *(Section 11.1)*
- **Three questions** (Section 11.3): whether to accept $\rho = 1$ (ruling 29 already asks for
  truncation; accepting it fixes $\rho = 1$, or $\rho = 0$, or $\gamma_r = 0$); which axioms on
  who is counted are wanted; and whether the bookkeeping of the own action stands.
- Not settled: the general forms of (3) to (5); families of more than two models; storing and
  updating models; some Lean proofs. Version 2.3 has not been checked independently, and the
  batch that applies it is not started. *(Sections 6.6, 9.2, 11.2)*
