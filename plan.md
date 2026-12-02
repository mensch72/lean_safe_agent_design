# Plan: a common Lean 4 framework for human power (EMPO), steerability, responsibility, assistance games and world-model updating

Version 1, 1 December 2026. Written for a coding session by Jobst Heitzig with Claude.

Design source: the living design document "A common Lean framework for EMPO, steerability,
responsibility, assistance games and world-model updating"
(<https://claude.ai/artifact/C7iHJoc52KPWApn75Pjgdp>). This plan is meant to be self-contained;
the design document has more background and the reasoning behind each choice. Where the two
disagree, this plan is the newer one.

---

## 1. About this plan

### 1.1 Who this plan is for

This plan is written for a coding session, an AI coding agent or a person, that will build a new
Lean 4 library on top of Mathlib. It assumes working knowledge of Lean 4 and Mathlib, and of at
least one of the following fields: game theory, probability theory, decision theory, or
reinforcement learning. It does not assume that the reader knows the user's papers. Section 3
summarises them, and Section 4 defines every technical term that this plan uses, in words that
should make sense to readers from each of these fields.

### 1.2 How to read it

Read Sections 1 to 4 once from start to finish. Then read Section 5 (the mathematical design) and
Section 6 (the register of decisions) before writing any code. Section 7 (the workplan) says what
to do and in which order; please follow its stages and their dependencies (Section 7.2), and do not
start a stage before its prerequisites have passed their checkpoints. Sections 8 and 9 contain rules that
apply throughout the project. Section 10 lists questions that only the user can answer. Ask each
of them when the stage that needs the answer begins, not earlier, and not by guessing.

### 1.3 Status words used in this plan

- **Decided**: agreed with the user. Do not change it without asking the user first.
- **Provisional**: the current best proposal. Build on it, but expect that it may change at a
  checkpoint.
- **Open**: not decided yet. The plan says when and how it should be decided.

Every decision stays revisable until the first stage that depends on it has passed its checkpoint
(Section 7). From then on it is *frozen*. Section 9.3 describes how a frozen decision can still be
changed when there is a good reason.

### 1.4 What to do when something does not fit

If a definition or a proof does not fit the design described here, do not work around the problem
quietly. Stop, write down what does not fit and why (in the checkpoint note of the current stage,
Section 9.2), list the options you see, and ask the user. Small and obvious design choices you may
make yourself, as long as you record them in the decisions register (Section 6). The general rule
is: make obvious decisions without asking, and ask only for genuine choices.

---

## 2. Purpose and scope

### 2.1 Purpose

The user and collaborators work on several formal theories about AI systems that act among people.
Each theory currently has its own formal setting (Section 3.1):

1. **EMPO (empowerment-preserving AI).** Metrics of human power, defined as the capability of
   humans to attain a wide range of possible goals, aggregated across goals, people, time and
   uncertainty, and used to steer an AI system's behaviour (Heitzig and Potham 2026).
2. **Steerability.** How well an overseer can prevent unwanted actions of one robot or a fleet of
   robots, with axioms that mirror those of human power (Heitzig 2026a).
3. **Responsibility.** Degrees of moral responsibility of individuals and groups for undesired
   outcomes in multi-agent decision situations with risk and ambiguity (Heitzig and Hiller 2020),
   already formalised in Lean in the user's library `responsibility_theory`.
4. **Assistance games.** An AI system that helps a human whose preferences it does not know and
   learns them from behaviour (Hadfield-Menell et al. 2016; Laidlaw et al. 2025).
5. **World-model updating and hierarchies of models.** How a model of the world is refined or
   coarsened, and which statements survive such changes.

The aim is one mathematical framework, formalised in Lean, in which all of these can be stated.
Results that are proved once, for example about backward induction, about reducing a model to a
coarser one, or about updating beliefs, should then serve every strand. The strands should also
become combinable, for example to compute power metrics for humans who hold beliefs about a robot
that is itself learning what the humans want.

### 2.2 Extensibility

Theories that are not formalised yet must be addable later without rewriting the core of the
library. Two concrete test cases are part of this plan:

- **active inference**, a theory of perception and action in which agents choose actions that
  minimise an "expected free energy" (Da Costa et al. 2020; Friston et al. 2021), first as a model
  of human behaviour and possibly later as a decision rule for AI systems;
- **aspiration-based decision rules**, under which an agent does not maximise anything but keeps
  the expected values of several quantities inside a prescribed set (Dima et al. 2025).

### 2.3 The trade-off this plan manages

The framework has to be specific enough that the results we care about now can be proved without
excessive effort, and general enough that later theories fit without changing its core. This plan
manages that trade-off with four devices, explained in Section 7.1: a deliberately small core;
named extension points; trial definitions of every intended use before the core is frozen; and
end-to-end work packages that test the core one application at a time.

### 2.4 Out of scope, at least for now

- No simulation, no learning algorithms, and no numerical solvers beyond small exact examples.
- No cyclic models and no models that run for infinite time. Every model terminates (Section 5.3).
- Stochastic differential equations (diffusions) only at the very end, and only if the available
  Lean libraries make them practical.
- **EMPO is not the information-theoretic "empowerment" of the reinforcement-learning
  literature.** That measure is a channel capacity (a maximal mutual information) between an
  agent's actions and later states. EMPO's power metrics instead measure the capability to attain
  goals, take bounded rationality into account, and aggregate across people; the EMPO paper
  discusses the difference and proves a relation between the two in a special case. Never import
  definitions from the channel-capacity literature into this library.

---

## 3. What exists today

### 3.1 The strands and their current formal settings

All strands are discrete in time and state today. EMPO, steerability and assistance games use
stochastic games with simultaneous moves; responsibility uses finite game trees.

| Strand | Current formal setting | Main objects | What the framework must carry |
|---|---|---|---|
| EMPO (Heitzig and Potham 2026) | Finite, acyclic stochastic game form with simultaneous moves; a goal-conditioned policy of the humans π_H(s, g); a robot policy π_r(s) | Goal-attainment capability → individual power → present aggregate power → long-term aggregate power; a "power-law" robot policy; long-term power used mainly as a constraint; ρ = 1 suggested by the dynamic-consistency note (Heitzig 2026b) | Goals as sets of states; discounting inside the goal-attainment capability; aggregation of power over time |
| Trajectory-power note (Heitzig, in preparation) | General (measurable) state space; events in continuous time; humans act only at events; an information state b(x); goal-conditioned policies; an importance measure Ψ and a precision p₀ | A count kernel K with V = 1 + KV; a weight (Ψ(A)/p₀)^(1−ζ) that is forced by invariance; exact elimination of states; exact aggregation where the human cannot tell states apart; flows and threshold events | Coarse models need more data than transition probabilities; goals are sequences of event outcomes |
| Steerability (Heitzig 2026a) | Finite stochastic game; actions of an overseer; fixed robot policies; prevention goals | Prevention capability q(s, a_r); robot steerability S_r = −ζ′ log₂(1 + Σ_c (q(c)^(−1/ζ′) − 1)); an aggregate over a fleet; a recursion R_e over trajectories | The same linear structure as the counts above; how robots are individuated is a modelling choice |
| Responsibility (Heitzig and Hiller 2020; `responsibility_theory`) | Finite trees with decision, chance and ambiguity nodes; information sets given by labels; pure strategy profiles; a generic ordered field of scalars | Backward- and forward-looking, individual and group degrees of responsibility; resolutions of ambiguity; information models for groups | Ordered moves, information sets, ambiguity, coalitions; finite only so far |
| Assistance games (Hadfield-Menell et al. 2016; Laidlaw et al. 2025) | A two-player game in which the human's utility function u_h is hidden from the robot; for a fixed human policy, a partially observed Markov decision process (POMDP) for the robot | The robot's posterior belief about u_h; a human model π_h(s, u_h); learning guarantees | u_h as part of the human's state; robot beliefs; classes of world models |
| World-model updating | Nested models with ambiguity, in which each state–action pair carries either a provisional ("prior") distribution, a finer model to which it is delegated, or a "final" distribution (details in an unpublished draft; ask the user) | Guarantee and ceiling brackets (lower and upper bounds) that only tighten when a model is refined | Refinement as a map between models; brackets; consistency under updates |

The trajectory-power note already contains a template for the whole framework: a continuous
micro-model, exact reductions to coarser models, and a list of what a coarse model must record.

### 3.2 Starting material

- **The EMPO paper**: Heitzig and Potham (2026). Its main equations are restated in Section 3.3.
- **The trajectory-power note** (Heitzig, in preparation). It is not public; ask the user for the
  current version before starting work that needs its definitions (Stage 3 and Stage 6).
- **The steerability note** (Heitzig 2026a) and **the dynamic-consistency note** (Heitzig 2026b),
  both public working notes.
- **The responsibility paper** (Heitzig and Hiller 2020) and the Lean library
  `responsibility_theory` (private repository of the user). Its tree type `GTree` is defined in
  `Responsibility/Tree.lean`; well-formedness is a separate Boolean predicate (`GTree.wfB`). At the
  time of writing it is pinned to Lean `v4.35.0-rc3` and a fixed Mathlib revision (see its
  `lean-toolchain` and `lake-manifest.json`). Its file `LESSONS_LEAN.md` collects lessons from that
  project; the ones that matter here are restated in Section 8. The framework should reuse as much
  of this code as possible, ideally changing only import lines and adding aliases (Section 8.6).
- **elazarg/GameTheory**, a Lean 4 and Mathlib library for finite game theory (elazarg n.d.).
  According to the design document, its discrete semantics uses Mathlib's `PMF` with values in
  the extended non-negative reals ℝ≥0∞. Its exact contents, Lean version and Mathlib version must be
  checked in Stage 0; this plan was written without access to its repository page.
- **Mathlib** (mathlib Community 2020) on Lean 4 (de Moura and Ullrich 2021), in particular: Markov
  kernels (Degenne 2025); the Ionescu-Tulcea theorem and finite compositions of kernels such as
  `partialTraj` (Marion 2025); Brownian motion (Degenne et al. 2025); probability mass functions
  `PMF`; entropy and Kullback–Leibler divergence (the design document names `negMulLog` and
  `klDiv`); and Carathéodory's theorem from convex geometry, which Mathlib states over linearly
  ordered fields. Check the current names of all of these in the pinned Mathlib version.

### 3.3 The EMPO equations, as in the paper

The paper works with a robot r, humans h ∈ ℋ, states s ∈ 𝒮 of a finite acyclic stochastic game form
with terminal states 𝒮^⊤, possible goals g_h ∈ 𝒢_h of each human (a goal is a set of states,
g_h ⊆ 𝒮), a goal-conditioned human policy π_H(s, g) for goal profiles g, and a robot policy π_r(s).
The robot neither knows nor forms beliefs about the humans' actual goals. The paper derives the
following quantities from axioms; the notation below is the paper's and must be kept:

- goal-attainment capability (abbreviated GAC) of human h for goal g_h:
  C_h^{g_h}(s) = 1[s ∈ g_h] + 1[s ∉ g_h ∪ 𝒮^⊤] · γ_h · E_{s′ ∼ s, π_h(g_h), π_{−h}, π_r} C_h^{g_h}(s′),
  where π_{−h} is the other humans' policy averaged over their possible goals (axiom C1);
- individual power (IP): I_h(s) = log₂ Σ_{g_h ∈ 𝒢_h} C_h^{g_h}(s)^ζ;
- present aggregate power (PP): P(s) = −log₂ Σ_{h ∈ ℋ} 2^(−ξ I_h(s));
- trajectory-specific aggregate power (TP): T(s_{≥t}) = −log₂ Σ_{u ≥ t} γ_r^(u−t) 2^(−η P(s_u));
- long-term aggregate power (LP):
  L(s_t) = −log₂ E_{s_{≥t} ∼ s_t, π} ( Σ_{u ≥ t} γ_r^(u−t) 2^(−η P(s_u)) )^ρ;
- the "power-law" robot policy: π_r(s)(a_r) ∝ ( E_{s′ ∼ s, a_r, π_H} 2^(−L(s′)) )^(−β_r).

For ρ = 1, and only then, LP satisfies a Bellman equation:
−2^(−L(s)) = −2^(−η P(s)) + 1[s ∉ 𝒮^⊤] · γ_r · E_{s′ ∼ s, π} ( −2^(−L(s′)) ).

The normative parameters are: γ_h ∈ (0, 1), the discount factor in the goal-attainment capability;
γ_r ∈ (0, 1), the robot's discount factor; ζ > 1, the preference for reliable goal attainment
(ζ = 2 is argued to be natural); ξ > 0, aversion to power inequality between humans; η > 0, aversion
to power inequality over time; ρ > 0, aversion to uncertainty (ρ = 1 makes LP recursive); and
β_r > 0, the robot's degree of maximisation. The paper also requires of the goal sets that they
cover all states (G1) and are closed under intersection (G2). It derives the functional forms
above from axioms labelled C1–C6, I1–I7, P0–P8, T1–T8 and L1–L5 (the paper's propositions on GAC,
IP, PP, TP and LP).

When computing over the rational numbers, use natural-number values of ζ, ξ and η and the
exponentiated quantities 2^(I_h) = Σ C^ζ, 2^(−P) = Σ_h (2^(I_h))^(−ξ), and 2^(−L) for ρ = 1, which
need no logarithms; state the logarithmic versions over ℝ.

---

## 4. Glossary

The definitions below are informal. Section 5 makes them precise. Where a term from one field has a
common synonym in another field, both are given.

### 4.1 Agents and roles

- **Analyst.** "Us": the people, and their tools, who build and study the models. The analyst's
  model is the reference model in which theorems are stated (Section 5.10).
- **AI player** (in the papers: *robot*). An artificial agent whose decision procedure is a
  program. The program is known to its designer, but may be uncertain to the analyst.
- **Non-AI player** (in the papers: *human*). A human, or possibly an animal, whose behaviour is
  described by a behaviour model rather than by a program. Whose power counts in the EMPO metrics
  is a normative choice, made outside the formal model.
- **Players need not be individuals.** In a single-level model, especially a discrete one that
  serves as a coarse level, a player may stand for a larger entity, such as a household, a firm, an
  agency, a fleet of robots, or an AI system made of several components, whose internal cognition
  and decision-making is not resolved at that level. Such an entity may even combine humans and AI
  systems; the distinction between AI and non-AI players then applies to its members at a finer
  level (Section 5.1).
- **Chance.** A pseudo-agent that selects random outcomes according to given probabilities.
- **Ambiguity agent** (in the design document: *amb*). A pseudo-agent that selects among several
  possible probability distributions without any probabilities over them. This represents
  non-probabilistic ("Knightian") uncertainty. Depending on the quantity being computed, its
  choice is resolved pessimistically (giving guarantees, i.e. lower bounds) or optimistically
  (giving ceilings, i.e. upper bounds).
- **Mover.** The agent who acts in a given move; the **owner** of an event type is the agent who
  acts when an event of that type occurs.
- **Principal.** In assistance games, the human whose utility function an assisting AI player
  serves.
- **Overseer.** In the steerability strand, the human who tries to prevent unwanted robot actions.

### 4.2 States, events and time

- **State** x ∈ X. A complete description of the world at one instant, including whatever the
  agents remember, believe and have observed, and optionally their actual goals and the
  descriptions of their models. The design document calls these *micro-states*.
- **Event.** A point in time at which something discrete happens: one agent acts, or chance or the
  ambiguity agent resolves something. Events occur at random times. Between events the state may
  change continuously (for example along a flow), but nobody acts.
- **Event type** e ∈ E, with an **owner** o(e) (see 4.1).
- **Holding time** τ. The waiting time from one event to the next.
- **Pre-event kernel** κ(x; dτ, de, dy). The joint probability law of the holding time, the type of
  the next event, and the state y just before that event, given the current state x. In the
  literature on piecewise-deterministic Markov processes (Davis 1984) this combines the survival
  function and the jump kernel.
- **Pre-event state** y. The state just before an event, after the continuous evolution.
- **Available actions** A_e(y). What the owner of event e may do in pre-event state y.
- **Post-event transition kernel** L_e(y, a, dx′). The probability law of the next state when the
  owner takes action a. The design document calls it the *landing kernel*. It also updates
  everybody's memories and observations, since these are parts of the state.
- **Move** (the design document says *micro-step*). One step of the chain: one mover acts. Several
  moves can happen at the same instant and then form a single event; the moves after the first one
  in an event are called **sub-moves**. Simultaneous decisions are modelled as sub-moves in which
  later movers cannot see the earlier movers' choices.
- **Waypoint.** A state at which progress towards goals is counted. In this framework the waypoints
  are exactly the states after events, never after sub-moves (decision 1). Each move carries a
  **waypoint flag** saying whether it ends an event.
- **Rank** r : X → ℕ. A natural number attached to each state that every move strictly decreases.
  It guarantees that every play ends after finitely many moves and allows definitions by backward
  induction (recursion on the rank).
- **Terminal state.** A state from which no further move is possible.
- **Continuation value.** A number (or vector, or set) attached to a terminal state that stands for
  the value of the part of the world that the model leaves out, for example what happens after a
  cut-off. There is one continuation value per metric and per discount rate.
- **Discount rate** ω. Continuous-time discounting multiplies a value that arrives after time t by
  e^(−ωt). In discrete time this corresponds to a discount factor γ = e^(−ω Δt).
- **Per-rate kernels** R^ω and O^ω. The pre-event kernel discounted at rate ω, and the discounted
  occupation kernel (how long, discounted, the state spends in each region between two events).
  The framework stores one of each for every discount rate that a metric uses.
- **Terminal hazard.** A special "the model ends" event that occurs at a constant rate λ_∂. It is
  used to end models without fixing a time horizon (decision 11).
- **Path law.** The probability distribution of the whole sequence of moves, given the agents'
  policies and a resolution of ambiguity.

### 4.3 Behaviour and information

- **Information map** b_i : X → B_i. What agent i can condition its behaviour on in state x: its
  observations and memory. In extensive-form game theory, the value b_i(x) labels i's information
  set; in the theory of partially observed Markov decision processes it plays the role of the
  agent's information state.
- **Policy** (game theorists: **behavioural strategy**). A rule π_i(da | b) that gives, for each
  information state b of agent i, a probability distribution over i's actions. A **pure strategy**
  is the special case without randomisation. A **policy profile** gives a policy to every agent.
- **Closing a model.** Plugging a policy profile (and a resolution of ambiguity) into a game form,
  which turns it into a Markov chain. Opening it again, i.e. letting one agent's choice vary while
  the rest stays fixed, gives counterfactuals, which responsibility and steerability need.
- **Resolution of ambiguity.** A rule for the ambiguity agent that picks one distribution at each
  ambiguity move.
- **Rectangular ambiguity.** Ambiguity that can be resolved separately at each state, as in robust
  Markov decision processes (Iyengar 2005; Nilim and El Ghaoui 2005), as opposed to a joint choice
  over whole trajectories.
- **Perfect recall.** An agent never forgets what it knew or did. Without it (imperfect recall),
  mixed and behavioural strategies need not be equivalent (Piccione and Rubinstein 1997).
- **Belief.** An agent's probability distribution over states it cannot observe, given its
  information. In the finite part of this framework beliefs are exact conditional probabilities
  (decision 4).
- **Filter.** The rule by which a belief is updated after new information (the Bayes filter for
  probabilistic beliefs; a credal filter for sets of probabilities).
- **Message action.** An action whose effect is to change other agents' memories, for example to
  share information. Information sharing is always modelled by such actions (decision 9).
- **Goal-conditioned policy** π_h(b_h(x), g_h). How human h would act if their goal were g_h. In
  assistance games, the corresponding object is conditioned on a utility function u_h instead.

### 4.4 Values and metrics

- **Metric.** A function of states (or of histories) that the framework computes, such as a
  probability of reaching a goal, a count of attainable goals, an expected discounted sum, or a
  degree of responsibility.
- **Linear metric.** A metric V that solves a linear system V = c + KV, where c is a vector of
  immediate contributions and K a non-negative kernel (a matrix in the finite case). Because every
  move lowers the rank, K is nilpotent and the system has exactly one solution, computed by backward
  induction (Section 5.4).
- **Elimination.** Removing a set of states from a linear system while keeping the values on the
  remaining states. In matrix terms this is a Schur complement. Truncating a model is a special case
  of elimination.
- **Aggregation** (Markov-chain theory: **lumping**). Merging states into cells. It is exact when the
  kernel is *lumpable*, i.e. when all states of a cell behave alike with respect to the other cells,
  with weights that depend on the metric.
- **Exactness theorem.** A theorem saying that a reduction of a model (elimination, aggregation,
  grouping of agents) leaves a metric unchanged.
- **Bracket.** A pair of a guarantee (lower bound) and a ceiling (upper bound) for a metric whose
  value depends on choices the model leaves unresolved.
- **Goal-attainment capability, individual power, present, trajectory-specific and long-term
  aggregate power** (GAC, IP, PP, TP, LP). The EMPO metrics of Section 3.3.
- **Importance measure** Ψ and **precision** p₀. Normative inputs of the trajectory-power note. Ψ
  measures how much "goal volume" a coarse goal occupies in the space of fine-grained goals; it is
  *not* a prior or a belief about anyone's actual goal. p₀ is a reference precision. Together they
  define the weight (Ψ(A)/p₀)^(1−ζ) with which a target set A enters a count.
- **Prevention capability** q(s, a_r). In the steerability strand, how well the overseer can
  prevent robot action a_r from state s.
- **Expected free energy** (EFE). In active inference, a score for a policy that adds a *risk* term
  (how far predicted outcomes are from preferred outcomes, measured by a Kullback–Leibler divergence)
  and an *ambiguity* term (the expected entropy of observations given hidden states).
- **Sophisticated inference.** A recursive version of expected free energy evaluated on sequences
  of beliefs rather than states (Friston et al. 2021).
- **Aspiration set.** A convex set of target values for the expected totals of several metrics.
  An aspiration-based policy keeps the expected totals inside this set without maximising anything.
- **Feasibility set** 𝒱(x). The set of expected-total vectors that some policy can achieve from x.

### 4.5 Goals

- **Goal label.** A name for a goal. The set of labels 𝒢_h of human h is fixed before the state
  space is defined (decision 10).
- **Meaning map.** A map that gives each goal label its meaning: a set of states, a set of
  histories, or a finite sequence of waypoints.
- **Trajectory goal.** A goal whose meaning is a finite sequence of waypoints to be visited in
  order.
- **Prevention goal.** A finite sequence of robot-action cells that the overseer wants to prevent.
- **Reach set.** A goal "reach some state in the set A". Not used at first; can be added later.
- **Cylinder set.** The set of all histories that begin with (or contain at given positions) a given
  finite pattern. Trajectory and prevention goals are cylinder sets of event histories.
- **Actual goal** g_h(x). The goal that human h really has in state x, stored as an optional part of
  the state (decision 6). EMPO does not need it; assistance games and goals about goals do.
- **Goal about goals.** A goal whose meaning refers to someone's actual goal, for example "reach a
  state in which person h′ has adopted goal g′".

### 4.6 Models and hierarchies

- **Single-level model.** One event game form (Section 5.1). There are two kinds: **finite**
  models (finitely many states, computations over a generic ordered field) and **measurable**
  models (general state spaces, real numbers, Mathlib's Markov kernels).
- **Hierarchical model.** Several single-level models of the same world at different levels of
  detail, connected by maps between them (Section 5.9).
- **Coarse-graining map** (state map). A map from the states of a finer level to the states of a
  coarser level.
- **Option** (from hierarchical reinforcement learning). A temporally extended action: a policy on
  a finer level that runs until it ends, for example until the coarse state changes. A coarse action
  is refined into an option.
- **Macro model.** A coarse model whose steps are options; formally a semi-Markov game form, i.e.
  one in which the time between steps is random.
- **Interpretation map.** A map from the analyst's states to the states of an agent's model. It
  says what the agent's model is about, and it is the yardstick for that model's errors
  (Section 5.10).
- **Model code.** A finite or parametric description of a model, stored in an agent's state, with a
  separate meaning map that turns the code into a model. Codes avoid circular definitions and
  universe problems in Lean (Section 5.11).
- **Misspecification.** The degree to which an agent's model fails to agree with the analyst's
  model under the interpretation map.

### 4.7 Project terms

- **Generic ordered field** K. Statements are made for every ordered field
  (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`), not just for ℚ or ℝ.
- **Transfer lemma** (in `responsibility_theory`: cast lemma). A lemma saying that a value commutes
  with field embeddings, so that a result computed over ℚ holds over every ordered field.
- **Core.** The few modules that every other module imports (Section 5.1 to 5.4). Changes to the
  core are expensive, because everything downstream must be rebuilt and possibly rewritten.
- **Extension point.** A place in the design where new theories attach without changing the core
  (Section 5.11).
- **Trial definition.** A definition written early only to test whether the core can express an
  intended use. Trial definitions live in a separate folder that the main build does not import; in
  that folder, unfinished proofs (`sorry`) are allowed.
- **Checkpoint** (or gate). The end of a stage, with written criteria that must hold before the next
  stage starts (Section 7), and a short checkpoint note (Section 9.2).
- **Freeze.** After a checkpoint, the decisions it covers are not changed any more without the
  procedure of Section 9.3.
- **Encoding overhead.** Code that exists only to translate a mathematical idea into the library's
  representation. A lot of it is a sign that the representation is wrong.
- **Bridge theorem.** A theorem that connects this library to another formalisation whose code
  cannot be reused directly (for example elazarg/GameTheory, whose scalars differ from ours),
  instead of re-implementing it. Code that can be reused directly, such as that of
  `responsibility_theory`, is reused rather than bridged (Section 8.6).

---

## 5. The mathematical design

This section describes what is to be formalised. Sections 5.1 to 5.4 form the *core*: the
single-level model, behaviour, time, and the linear machinery that every metric uses. Sections 5.5
to 5.8 describe how the strands sit on top of the core. Sections 5.9 to 5.11 describe hierarchies of
models, the separation between the analyst's model and the agents' models, and the extension
points. Sections 5.9 and 5.10 are provisional (decision 14).

### 5.1 The single-level model: the event game form

A single-level model is an *event-driven stochastic game form*, called an **event game form** for
short:

𝔊 = (N, X, E, o, κ, (A_e)_{e∈E}, (L_e)_{e∈E}, (b_i)_{i∈N}, wp, r).

Its components are:

- **N = H ∪ R ∪ {chance, amb}**: the non-AI players H (humans), the AI players R (robots), chance,
  and the ambiguity agent. There may be several AI players.
- **X**: the states. In the finite layer X is a finite type; in the measurable layer it is a
  measurable space. A state may contain, among other things: clocks or ages where they are needed;
  continuously evolving variables Z; the mental states m_h of non-AI players (beliefs, memory,
  observations, and optionally the actual goal g_h(x) ∈ 𝒢_h or, in assistance games, the actual
  utility function u_h(x)); the memories m_r of AI players (and in Section 5.10 also their sensors,
  actuators and model codes); actions chosen at an event and held until the next event ("held
  controls"); and static model parameters ϑ about which some agent is uncertain. In the Lean
  core these components are *not* fixed fields of a record. X is an opaque type, and each component
  is read through a function out of X (decision L2 in Section 6.2). This is what allows optional
  components without changing the core.
- **E and o : E → N**: the event types and their owners.
- **κ(x; dτ, de, dy)**: the pre-event kernel (Section 4.2). Examples: hazard and threshold events
  along a deterministic flow (piecewise-deterministic Markov processes, Davis 1984); diffusions
  dZ = b(Z) dt + Σ(Z) dW with state-dependent event intensities λ_e(Z) and forced events when Z
  leaves a domain D; Cox processes, in which an event intensity is itself a component of Z.
- **A_e(y)**: the actions available to the owner of e in pre-event state y. Chance has a single
  action. The actions of the ambiguity agent are selections from a set of distributions.
- **L_e(y, a, dx′)**: the post-event transition kernel. Nobody acts between events. A control that is
  chosen at an event and held until the next one is a component of the state.
- **b_i : X → B_i**: the information maps. Policies are kernels π_i(da | b) on B_i, so behaviour
  depends on the state only through information. History dependence comes from memory stored in X.
  Agents who do not observe Z carry a filter of it (for example a belief) in their mental state.
- **wp(e, y) ∈ {0, 1}**: the waypoint flag. Moves with holding time zero and wp = 0 are the
  sub-moves of one event.
- **r : X → ℕ**: the rank, strictly lowered by every move. States without further moves are
  terminal and carry continuation values, one per metric and discount rate.

**Players need not be individuals.** In a single-level model, and especially in a discrete one that
serves as a coarse level of a hierarchy, a player in H or R may stand for a larger entity (a
household, a firm, an agency, a fleet of robots, an AI system made of several components) whose
internal cognition and decision-making is not resolved at that level. Its information map, memory
and behaviour model then describe the entity as a whole; they are modelling choices for that level.
This has several consequences:

- In a hierarchy, the actor maps (Section 5.9) say which finer players make up the entity. The
  entity's behaviour at the coarse level should be realisable by its members at the finer level,
  with their own information and the message actions available to them. Otherwise the coarse model
  can overstate what the entity can do, and only one-sided bounds hold.
- An entity may combine humans and AI systems. The distinction between AI and non-AI players
  (Section 5.10) then applies to its members at a finer level; at the coarse level, the entity's
  behaviour is described by a behaviour model.
- The EMPO metrics aggregate the power of individuals (the paper's axiom P0, individualism; the paper
  mentions collective power of groups only as an alternative). A coarse player that stands for
  several humans must therefore carry its members' additive power quantities as annotations, for
  example the "powerlessness mass" Σ_{h∈G} 2^(−ξ I_h) for present aggregate power, never a pooled
  capability of the group (Section 5.4). Without a finer level, these annotations are estimates.
- If an entity's behaviour is modelled as goal-conditioned, its goal labels are the entity's goals,
  not its members' goals.
- Responsibility at that level is the responsibility of the entity as one player. How it relates to
  its members' responsibility is a question for a finer level, where the group degrees, coalition
  strategies and group information models of `responsibility_theory` apply.
- For steerability, whether a fleet of robots is one player or several is likewise a modelling
  choice (Section 5.7).

Because the rank bounds the number of moves, the path law under a policy profile and a resolution
of ambiguity is a *finite* composition of kernels, and every metric is a backward induction on r.
Continuous time enters only through κ. The core therefore needs no theory of continuous-time
stochastic processes; only the construction of κ from a stochastic differential equation would.

**Design principles** (from the design document; keep them in mind for every definition):

1. One mover per move. Simultaneity is hidden information inside one event.
2. Events are waypoints and sub-moves are not. Sub-moves are composed before any ζ-th power is
   taken.
3. Discounting lives inside the capabilities, through the per-rate kernels R^ω (Section 5.3).
4. The epistemic states of non-AI players act inside their capabilities. The memory of an AI player
   enters them only through that AI player's future actions; the AI player's credence (its
   uncertainty about the model) is aggregated outside them, in LP and in the assistance-game value.
5. Every reduction of a model comes with an exactness theorem or a bracket, for every metric.
6. The linear metrics share one algebraic core (Section 5.4).
7. Every model terminates. Continuation values at terminal states are annotations like any other.
8. Decision rules are plug-ins. The power-law policy, constrained assistance-game policies,
   aspiration propagation and rules based on expected free energy are entries in a module of rules,
   not parts of the core.

### 5.2 Behaviour, information and path laws

- **Policies.** Behavioural strategies are the primitive notion; pure strategies are the
  deterministic case (decision 3). Equivalence of mixed and behavioural strategies is proved only
  where perfect recall holds.
- **Observations are state.** What an agent has observed is part of the state: the post-event
  kernel writes it and the agent's information map reads it (decision 12). There are no separate
  observation-likelihood objects in the core. Where a theorem needs a likelihood, as the Bayes
  filter and the ambiguity term of expected free energy do, it is defined as a conditional
  probability derived from the post-event kernel.
- **Ambiguity.** Only rectangular ambiguity is used (decision 5). Ambiguity about whole
  trajectories, i.e. a set {P_ϑ : ϑ ∈ Θ} of path laws, is reduced to it by a modified model in which
  an ambiguity move at the very start chooses ϑ and stores it, hidden from all agents, in the
  state. For finite Θ (and, for metrics that are linear in the path law, the extreme points of a
  polytope suffice), metrics under given policies then cost |Θ| backward inductions and one minimum
  or maximum. What does not decompose this way is the choice of a *robust policy*, a maximum over
  policies of a minimum over ϑ, because no agent can condition on the hidden ϑ; for general
  non-rectangular sets such robust problems are NP-hard (Wiesemann et al. 2013). Decision rules that
  choose robust policies therefore use rectangular ambiguity directly.
- **Groups of agents.** Information maps are given per agent (a group's information is the product
  of its members' information maps). Sharing information is an explicit message action that
  updates other members' memories, never an assumption (decision 9).
- **Path laws.** In the finite layer, path laws are finite compositions of finite kernels. In the
  measurable layer, they are finite compositions of Mathlib kernels, for example via `partialTraj`
  (Marion 2025). No infinite path spaces and no coinduction are needed.

### 5.3 Time, discounting and termination

**Per-rate kernels.** With exponential discounting, e^(−ω T_n) = Π_k e^(−ω τ_k), and by the Markov
property each factor depends only on the current state. Each distinct discount rate ω therefore
needs one discounted pre-event kernel and, for quantities accumulated between events, one
discounted occupation kernel:

- R^ω(x; de, dy) = E_x[ e^(−ωτ) ; e_τ ∈ de, Y_τ ∈ dy ],
- O^ω(x; dz) = E_x[ ∫_0^τ e^(−ωt) 1{Z_t ∈ dz} dt ].

Decision and landing happen at the event, without discounting, so the per-rate event kernel is
Q^ω = R^ω ∘ π ∘ L. Policies plug in without recomputing R^ω.

**Rates in use.** ω_h per human for goal-attainment capabilities and counts (the ζ-th power is
taken after the transform, so the rate stays ω_h); ω_r for long-term power; rate 0 for
responsibility and for steerability, which is currently undiscounted. Elimination works per rate,
so coarse models store one kernel per distinct rate.

**Where per-rate summaries need care:** non-exponential discounting (a mixture of exponentials
needs one rate per component, hyperbolic discounting a continuum of rates); fixed time horizons
(the clock must then be in the state, and moving it needs the law of τ); decisions that depend on
elapsed time (put the age into the pre-event state y; then per-rate kernels suffice again).

**In the finite layer** holding times enter only through the per-rate kernels, and decisions may
depend on elapsed time only through a discretised age in the pre-event state.

**Finite time.** No model is cyclic or runs for infinite time (requirement R11 of the design
document). The rank bounds the depth, so every recursion is a backward induction and every path law
a finite composition of kernels. Truncated models stop at terminal states that carry continuation
values, one per metric and discount rate: continuation capabilities for GAC, continuation counts per
human, continuation values of the LP sum and of assistance-game rewards, and, for responsibility, a
chance or ambiguity node over outcomes. Truncation is a special case of elimination: the
continuation values are the constant c̃ of the eliminated future (Section 5.4).

**Terminal hazards** (decision 11). Models end by a termination event at a constant rate λ_∂. It
needs only per-rate kernels, and for metrics that vanish at the end it acts as extra discounting.
A hazard bounds the number of events only in probability, so the rank comes from cutting the model
after n events. For bounded metrics whose continuation values lie in their range, this changes a
value by at most the range times the probability of more than n events before the end. With event
intensities at most Λ and no forced events, that probability is at most (Λ/(Λ + λ_∂))^(n+1). With a
fixed time horizon T instead, it is at most P(Poisson(ΛT) > n). A discretised clock is used only
where a deadline matters.

**Diffusions** (late, optional). For a diffusion with generator 𝓛, event intensities λ_e and exit
domain D, both per-rate kernels are Feynman–Kac resolvents of the diffusion killed at rate
ω + λ, with λ = Σ_e λ_e. The function u(z) = E_z[ e^(−ωτ) g(e_τ, Y_τ) ] solves
(𝓛 − ω − λ) u + Σ_e λ_e g(e, ·) = 0 in D, with u = g(∂, ·) on the boundary ∂D; integrals against O^ω
solve the same equation with a source term and zero boundary values.

### 5.4 The linear core

Reach probabilities, trajectory counts, the prevention recursion of the steerability strand, and
expected discounted sums all solve a linear system over events,

V = c + K V,

one system per discount rate. Since every move lowers the rank, K is nilpotent, so
V = Σ_{n<N} K^n c is the unique solution, computed by backward induction. Continuation values at
terminal states enter through c. Values may be vectors (several metrics at once), so the solution
operator should be stated for values in a module over the scalar field (decision L5).

**Elimination.** Removing the states Z = X \ Y keeps the same form on the retained states Y:

- c̃ = c_Y + K_YZ (I − K_ZZ)^(−1) c_Z,
- K̃ = K_YY + K_YZ (I − K_ZZ)^(−1) K_ZY,

where (I − K_ZZ)^(−1) = Σ_n K_ZZ^n is a finite sum because K_ZZ is nilpotent. In matrix language
this is a Schur complement. Elimination is transitive (eliminating in two steps gives the same result
as eliminating at once), so a local refinement leaves the rest of a coarse model unchanged.
Truncation is the special case that eliminates everything beyond a cut.

**Instances.** The instances differ only in c and K:

| Metric | c | K |
|---|---|---|
| GAC for a fixed goal g | indicator of the goal | discounted kernel, killed on the goal and on terminal states |
| Trajectory count 2^(I_h) (trajectory-power note) | 1 | count kernel K_h with weights (Ψ(A)/p₀)^(1−ζ) |
| Prevention recursion R_e (steerability) | 1 | Σ_{a_r} q(s, a_r)^e σ̃(s, a_r)(s′), with e = −1/ζ′ |
| Expected discounted sum (assistance-game value; LP with ρ = 1) | reward accumulated per event | discounted transition kernel |

(The symbols in the steerability row are those of the steerability note: q is the prevention
capability and σ̃ a transition kernel of that note. Check the current version of the note before
formalising it.)

**Aggregation.** Merging states into cells is described by a lumping lemma with weights that depend
on the metric (trajectory-power note). It is exact when the human cannot steer within cells;
otherwise there are one-sided bounds, and lumping can *overstate* power. Without a fine model, the
annotations of a coarse model must be estimated or corrected (the trajectory-power note proposes an
uninformed correction F(w) = (w^ζ − 1)/(ζ ln w)).

**What a coarse step must record.** Each metric family has its own sufficient statistics for a
coarse step: linear metrics need a constant and a kernel per metric and per discount rate; minimum
and maximum metrics (responsibility, robust values) need guarantee and ceiling brackets; LP with
ρ = 1 is linear, while ρ ≠ 1 would need joint laws of step duration and of what accumulates within a
step. Transition probabilities alone are *not* enough: two options with identical laws of duration
and next state can have different counts c and K̃ (the counterexample "options do not determine
counts" of Stage 2). Abstractions that preserve the values of reward processes, such as
bisimulation (Givan et al. 2003), therefore do not preserve power. In games, abstraction also changes
what agents can distinguish, and refining an abstraction can even make the resulting strategy worse
(Waugh et al. 2009).

**Non-linear metrics.** Responsibility and other metrics defined by minima and maxima are not
linear. For them, elimination holds at the level of monotone operators, and coarse models store
brackets instead of exact values.

**Groups of actors.** Grouping must use the additive quantity of each metric, for example the
"powerlessness mass" Σ_{h∈G} 2^(−ξ I_h) for present aggregate power and its analogue for fleet
steerability, never a pooled capability. Responsibility groups use coalition strategy spaces and
group information models.

### 5.5 Goals

**Goals are labels with a meaning** (decision 10). For each human h, 𝒢_h is a type of goal labels
that is fixed *before* the state space X. A separate meaning map, defined *after* X, assigns each
label its meaning: a finite waypoint sequence or, more generally, a cylinder set of event histories.
The same convention applies to utility functions in assistance games: a type of labels with a
meaning map into functions.

**Goal types used now.**

- *Trajectory goals*: finite waypoint sequences, counted in the simplified form
  X_h(s) = 1 + γ_h Σ_{s′} q_h(s, s′ | π_{−h}) X_h(s′) of the trajectory-power note. (Here X_h is the
  note's count, not the state space; q_h is defined in the note, which must be consulted.)
- *Prevention goals*: the corresponding finite sequences of robot-action cells to be prevented,
  counted by the prevention recursion R_e.
- Both are cylinder sets of event histories, so general measurable goals, such as reach sets, can be
  added later without changing these definitions.
- *Undesired outcomes* in the responsibility strand are not human goals. They remain sets of event
  histories.
- *Assistance games* use utility functions u_h, of which a goal is the special case in which the
  utility is the goal reward U_h(·, g_h), the indicator of the goal.

**Actual goals are optional** (decision 6). A model *may* contain the actual goal g_h(x) ∈ 𝒢_h (or,
in assistance games, the actual utility label u_h(x)) as a component of h's mental state. Goal
changes, such as persuasion, are then part of the post-event kernels, and the information maps
decide who can see the component (b_h may read it; the information maps of others need not).
Models without the component, such as the EMPO paper's, model behaviour by the goal average
E_{g_h} π_h(b_h(x), g_h) instead. Because labels are fixed before X, a state component holding a
label is not circular.

**Goals about goals.** A meaning may constrain any state component, including the actual goals of
others or of h itself. Goals about goals therefore need nothing new. Example: the goal "reach a
state x with g_{h′}(x) = g′".

**Special goal types for later study.** With x ∈ g meaning that x is a waypoint (or, once reach sets
exist, a target state) of goal g, one may study goals g with g_h(x) = g for all (or for some) x ∈ g,
and goals with x ∈ g_h(x) for all (or for some) x ∈ g. Such properties are always well defined,
because they are evaluated after the meaning map has been fixed.

**Where circularity can arise.** Only once reach sets or similar goals are added, and only for a
meaning that reads other *meanings*, for example "the paths on which h′ gets what h′ wants". Such
goals need a well-founded order on labels (levels) or a fixed-point definition, and a fixed point
need not exist: no meaning fits the "liar" goal {x : x ∉ g_h(x)} if some state has it as h's actual
goal, while the goal "be content", {x : x ∈ g_h(x)}, has several fixed points. In Lean the meaning
map is ordinary data, so such a circular definition cannot be written down directly; it has to be
resolved first, by levels or by a chosen fixed point.

**Goal volume: Ψ, p₀ and the weight.** In a continuous state space, the probability of reaching a
small target set vanishes as the set shrinks once landings have densities. The trajectory-power note
resolves this with the importance measure Ψ, the precision p₀ and a weight that is forced by
invariance under refinements the human cannot resolve:

- q^ω(A | x) = E_x[ e^(−ω_h τ) μ_{σ(A | b(x), τ)}(A | x, τ) ],
- k(A | x) = (Ψ(A)/p₀)^(1−ζ) · q^ω(A | x)^ζ.

Roughly, q^ω(A | x) is the discounted probability that the next event lands in A when the human
uses the policy σ aimed at A; see the note for the exact definitions. Without the weight, splitting
a target into n parts changes its contribution by a factor between n^(1−ζ) and n. Counts must be
measures relative to Ψ, because coordinate densities are not invariant (a count of the form
g_Ψ g^ζ dy acquires a factor |J|^ζ under a change of coordinates with Jacobian J).

Ψ and p₀ are normative inputs, like ζ. They must be fixed independently of the system whose
behaviour they constrain. Ψ measures a coarse goal's volume in the space of fine-grained goals; it is
*not* a prior or a belief about anyone's actual goal. Wherever EMPO aggregates or averages over
possible goals (in the sum over goals in individual power, and in the paper's averages E_g), it uses
the measure on goal labels induced by Ψ, which is uniform in the flat case. Ψ must also give weights
to goals about goals.

### 5.6 EMPO inside the framework

- **The paper's setting is a special case.** In the *synchronous* special case each round has
  holding time Δt on its first move and 0 on the others; the robot and then each human move with
  hidden information, chance lands, and wp = 1 only for the landing. The resulting chain of
  waypoints is the paper's stochastic game form. GAC, IP and PP coincide with the paper's; LP
  coincides exactly when time is aggregated per event, and up to an additive constant under the
  time integral of decision 2. Proving this is the "embedding theorem" of Stage 3.
- **Human model.** π_h(b_h(x), g_h), as in Section 5.5 and decision 6.
- **GAC** is a linear metric per goal (Section 5.4). **Trajectory counts** 2^(I_h) are linear
  metrics with the weights of Section 5.5. **PP** is computed pointwise from the IP values.
  **LP with ρ = 1** is the expected discounted sum of 2^(−η P); in continuous time it aggregates
  over time as ∫ e^(−ω_r t) 2^(−η P(x_t)) dt (decision 2), with the paper's axioms for aggregation
  over time restated for continuous time.
- **The weight theorem.** Calibration (W1) and invariance under unresolvable refinement (W2) force
  the weight W(p) = (p/p₀)^(1−ζ). This is stated over ℝ (it needs real powers).
- **Power under a policy model of the AI players** (decision 13). Present aggregate power depends on
  what the AI players will do in the future. Power is therefore evaluated under a *policy model* of
  the AI players that is a function of the power metrics: either their actual policy (power-law,
  aspiration-based, assistance-game or other) or a hypothetical one (passive, adversarial, or one
  that might turn harmful). Since the policy model at a state may depend on the power metrics of
  later states, one backward induction computes both.
- **A caution for aspiration-driven AI players.** If the AI player follows an aspiration-based rule,
  the per-step term 2^(−η P(x_u)) of LP depends on its memory and is non-linear in its
  randomisation. Convexity of feasibility sets and the guarantee of Dima et al. (2025) are then no
  longer automatic. If the policy model does not depend on the AI player's aspiration, as for a
  passive or adversarial model, the per-step term is a fixed function of the state, and with ρ = 1
  the constraint LP ≥ ℓ becomes the one-sided aspiration
  E Σ_u γ_r^(u−t) 2^(−η P(x_u)) ≤ 2^(−ℓ), which can be combined with task metrics into one
  aspiration in several dimensions.

### 5.7 The other strands inside the framework

- **Steerability.** The overseer is a non-AI player and the robots' policies are fixed. Prevention
  goals and the prevention recursion R_e are a linear instance (Section 5.4), currently with
  discount rate 0. The steerability of a robot is S_r = −ζ′ log₂(1 + Σ_c (q(c)^(−1/ζ′) − 1)), a sum
  over the cells c of its actions, and the fleet aggregate uses the additive quantity of this metric
  (Section 5.4, groups of actors). How robots are individuated is a modelling choice. Take all
  formulas from the current version of the steerability note (Heitzig 2026a).
- **Responsibility.** A finite extensive form is a special case of the event game form: X is the
  set of histories, ambiguity nodes are owned by the ambiguity agent, b_i is the information-set
  label, and wp = 1 at outcome nodes. Conversely, the *extensive-form view* unfolds the chain of
  moves; a finite truncation maps into `GTree` with labels (i, b_i(x)), and perfect recall becomes a
  checkable property of the information maps. Since the unfolding produces `responsibility_theory`'s
  own tree type, its responsibility measures and theorems apply to unfolded models directly
  (Section 8.6). They are defined by minima and maxima, so coarse models carry brackets
  (Section 5.4).
- **Assistance games.** The principal's actual utility label u_h(x) is an optional hidden component
  of the state (decision 6). The AI player's belief about it is the conditional probability given
  the AI player's information (decision 4). Once the human model is fixed, the AI player faces a
  partially observed Markov decision process inside the framework, and its value is an expected
  discounted sum (Section 5.4).
- **World-model updating (the AI player's view).** The memory or belief m_r of an AI player is a
  component of x, updated by a filter (Bayes, or credal for sets of probabilities) from its
  observations, and its policy is π_r(· | m_r). Human capabilities are computed on this augmented
  state, separately for each model hypothesis ϑ. The AI player's credence over (ϑ, x) enters only the
  outer expectation in LP and the assistance-game value (design principle 4). In the finite layer,
  beliefs are exact: a finite set of priors (or hypotheses ϑ) is chosen by an initial chance or
  ambiguity move, and the memory is represented either by the observation history or by the finite
  set of reachable beliefs (decision 4). Since finitely many events give finitely many observation
  histories, each prior yields finitely many exact beliefs, and Bayes' rule needs only field
  operations, so beliefs live over the generic field. The number of reachable beliefs can grow
  exponentially with depth; finite-state controllers remain an approximation for large models.

### 5.8 Special cases and derived views

Special cases are theorems about the core; views are constructions on it.

- **Special case: synchronous stochastic game** (the EMPO paper's setting; Section 5.6).
- **Special case: finite extensive form** (the responsibility setting; Section 5.7).
- **Special case: the trajectory-power micro-model.** Exponential, flow-driven or diffusion-driven
  clocks, threshold events, one decision per event, wp ≡ 1, cut by an event budget, a terminal
  hazard or a time horizon.
- **View: extensive form.** The unfolding into `GTree` (Section 5.7).
- **View: macro model.** Choose retained states Y ⊆ X, a partition of Y into cells, groups of
  actors, and sets of options (partial policies that run until the chain returns to Y). The result is
  a semi-Markov game form on the cells, whose actions are profiles of options chosen
  simultaneously, plus annotations per metric:
  - EMPO: per human, the constant c_h and kernel K̃_h, with weights w(s′)^(1−ζ) and ζ-power means
    over source cells;
  - steerability: the same data for the prevention recursion;
  - responsibility: guarantee and ceiling brackets of the undesired event per option profile;
  - assistance games and LP (with ρ = 1): per-rate discounted transition kernels and discounted
    accumulations.

  The macro model is exact for policies restricted to the chosen options. It approximates the
  fine model only in that it forbids reacting inside a coarse step, which is what "approximately
  simultaneous" means formally.
- **View: the AI player's view** (Section 5.7, world-model updating).

### 5.9 Hierarchies of models (provisional, decision 14)

A **hierarchical model** consists of:

1. A finite *partially ordered* set of levels. It need not be a chain: two different coarse-grainings
   of the same fine level (say, one in space and one in time) are allowed.
2. For each level, a single-level model, finite or measurable.
3. Maps between levels:
   - *state maps* from finer to coarser levels (coarse-graining);
   - *action refinements* in the opposite direction: each coarse action is refined into an option
     on the finer level, i.e. a finer policy that runs until it ends;
   - *actor maps*: a coarse player is a group of finer players, i.e. an entity whose members are
     resolved only at the finer level (Section 5.1);
   - coarse events are the fine events at which the coarse state changes or an option ends.

   Whenever there are two paths between two levels in the partial order, the composed maps must
   agree (the diagram must commute).
4. For each level, a prior on what the current state at that level is. Priors at different levels
   may disagree. *Consistency*, meaning that each coarse prior is the image of the finer prior under
   the state map, is an optional property that theorems may assume.

A coarse level is *exact* for a metric when its dynamics are the image of the finer dynamics under
the maps (lumpability, with the weights of that metric); otherwise there are error bounds or
brackets. This generalises the macro view of Section 5.8 and is the precise form of requirement R2
("hierarchy with weights").

### 5.10 The analyst, AI players and non-AI players (provisional, decision 14)

We distinguish three roles: the analyst (us), AI players and non-AI players (Section 4.1).

- **The analyst's hierarchy.** The analyst also has a hierarchical model. Its finest level is a
  measurable, continuous-time single-level model that is regarded as *reality* for the purpose of
  the analysis. Most computations and most proofs happen on coarser, finite levels; the maps of
  Section 5.9 connect them to reality. At coarser levels, players may stand for larger entities
  (Section 5.1).
- **AI players inside reality.** In reality, each AI player is a physical subsystem. Its sensors,
  actuators, memory and model code are components of the state. Its perception (sensor readings
  becoming memory), its model updating, and its decision procedure are part of the dynamics:
  perception and updating happen in the post-event kernels, and the decision procedure is the AI
  player's policy π_r, a fixed function of its memory and code. Plugging these policies in is
  "closing" the model (Section 4.3). The AI players' events keep their action sets, so the model can
  be "opened" again: responsibility and steerability need the alternative actions, and decision 13
  needs hypothetical policies of the AI players.
- **The AI players' own models.** Each AI player has its own hierarchical model, with its own
  levels, maps and priors, stored in its state as a model code with a meaning map (Section 5.11). It
  computes its estimates (of power, of its principal's utility) and its policy in its own model,
  not in the analyst's.
- **Non-AI players.** Their decision processes are *modelled*, not given as code: they keep the
  behaviour model π_h, with beliefs and optional goals in m_h. This is the essential difference
  between the two kinds of players: for an AI player the decision process is a program (possibly
  uncertain to the analyst), for a non-AI player it is a behaviour model.
- **A shared vocabulary.** Agents, goals, message alphabets and normative inputs (Ψ, ζ, …) are labels
  from one common vocabulary. Each model gives these labels its own meanings and dynamics. This is
  what makes a shared objective, such as "no disempowerment", and messages between AI players mean
  the same thing in every model.
- **Interpretation maps.** For each AI player and each of its levels, a map from reality's states to
  that level's states says what the AI player's model is about. A model is exact where its
  interpretation map commutes with the dynamics; how far it fails to commute measures
  misspecification. The analyst's own coarse levels get no exemption: results proved on a finite
  coarse level, for example on finite trees over a generic field, hold in reality only up to that
  error, unless the maps are exact.

**Consequences.**

- The analyst needs no solution concept (such as an equilibrium) for AI players, because their
  behaviour is given by their code. Equilibrium is at most an assumption *inside* some AI player's
  model. Strategic interaction moves to whoever chooses the codes, for example deployers who serve
  different principals.
- Several AI players may have different knowledge, different models and different principals, and
  still share an objective such as "no disempowerment". Each evaluates the shared objective in its
  own model, so they agree on the objective as a function but not on its estimated values. That gap
  is what makes sharing information valuable to them. If their objectives were fully shared, the AI
  players would form a team, and sharing could never hurt the team, since a message can always be
  ignored. With different principals their interests partly conflict and communication becomes
  strategic: in the standard model of strategic information transmission, the better-informed side
  reveals only which cell of a partition its information lies in, and the partition is coarser the
  more the interests differ (Crawford and Sobel 1982).
- Without a common model, AI players can share all their data and still disagree about estimated
  power: Aumann's agreement theorem, which rules out such persistent disagreement, assumes a common
  prior (Aumann 1976). AI players may therefore also want to share parts of their models, such as
  parameters or counts; this is world-model updating by message.
- How AI players model each other becomes a modelling choice. Finite nesting with fixed behaviour
  models at the bottom gives level-k reasoning, in which players differ by their models of other
  players (Stahl and Wilson 1995). A common model that contains itself (possible with codes) gives
  equilibrium.

### 5.11 Extension points

The core does not change when new theories are added. New theories attach in three ways: as state
components read through functions (goals, models, codes); as new value types (vectors are covered by
the module-valued linear core; sets of values use extension point B); and as new modules of metrics
or decision rules. Two extension points are named:

**Extension point A: models inside mental states, via model codes.** A mental state may hold a
model code (a finite label, or a parameter vector such as Dirichlet counts), with a meaning map that
turns the code into a single-level or hierarchical model. Active-inference learning and world-model
updating then use the same state component. Variational belief updates are allowed, but the
theorems specific to Bayesian updating do not cover them. (The design document formulates this
extension point with subjective models stored directly in the state and a finite nesting depth.
Codes make that restriction unnecessary, allow self-reference, and avoid moving the state type into
a higher universe in Lean.)

**Extension point B: set-valued values.** Feasibility sets solve a set-valued version of the linear
core, with the policies of non-AI players and of chance folded into c and K at their events:

- 𝒱(x) = conv ⋃_a [ c(x, a) + Σ_{x′} K(x, a, x′) 𝒱(x′) ] at events of the AI player,
- 𝒱(x) = c(x) + Σ_{x′} K(x, x′) 𝒱(x′) at the events of non-AI players and chance.

Sums of sets are Minkowski sums, and truncated models carry continuation sets. Eliminating the AI
player's choice nodes gives conv ⋃_{π′} (c̃_{π′} + K̃_{π′} 𝒱), with one Schur complement for each
sub-policy π′ on the eliminated states. For one metric (d = 1) the sets are intervals
[V^(π_min), V^(π_max)], of the same type as the brackets of Section 5.4, which are taken over
unresolved choices rather than over the AI player's own. Inner approximations, such as the simplices
of Dima et al. (2025), are guarantees; outer approximations are ceilings. This is the "angelic"
reading of Marthi et al. (2007) in the space of expected values. By Carathéodory's theorem, d + 1
policy values suffice to reach any feasible point; Mathlib states the theorem over linearly ordered
fields, so this layer stays over the generic field. Sets under Minkowski sums do not form a module,
so they get their own backward operator rather than reusing the linear one. Further notes: aspirations
handed down from a higher level to a lower one correspond to refining a macro model, with the
soundness condition 𝒱^in_macro ⊆ 𝒱_micro; different discount rates per coordinate turn the scalar
weights K(x, a, x′) into diagonal matrices, which keeps the recursion linear and convexity intact;
under partial observability, 𝒱 lives on the AI player's information states, exactly for a finite
horizon, at a worst-case cost exponential in the horizon.

**Test case 1: active inference.** Versions with discrete decisions fit natively: expected free
energy over policies and its recursive form, sophisticated inference (Da Costa et al. 2020; Friston
et al. 2021).

- *Role.* First as a model of human behaviour: the goal-conditioned policy becomes
  π_h(b_h(x), g_h)(a) ∝ exp(−β_h G_{g_h}(a | b_h(x))), where a preference prior p̃_{g_h} encodes the
  goal g_h, G_{g_h} is computed in the human's own model (extension point A), and β_h is the EMPO
  paper's rationality parameter. A version for AI players would be one more decision rule.
- *Observations.* Nothing extra is needed (decision 12). The likelihood Ω(o | s) of an observation
  given the hidden state, which the ambiguity term needs, is a conditional probability derived from
  the post-event kernel.
- *Computation.* Sophisticated inference evaluates expected free energy recursively on beliefs q,
  with the agent's belief update U:
  G(a | q) = c(q, a) + E_{o′} E_{a′ ∼ π(· | q′)} G(a′ | q′), with q′ = U(q, a, o′) and
  c(q, a) = KL[ q(o′ | a) ‖ p̃ ] + E_{q(s′ | a)} H[ Ω(· | s′) ].
  With a finite horizon only finitely many beliefs are reachable. For a fixed policy the recursion is
  V = c + K_π V on the graph of reachable beliefs; with π ∝ exp(−βG) it is a backward induction, as
  for the power-law policy. Entropy and KL divergence live in the layer over ℝ.
- *Limits.* Continuous-time active inference with continuous actions conflicts with "control only
  at events" and would need sample-and-hold. Mixed generative models, which combine discrete and
  continuous parts, resemble the split into coarse and fine levels used here.

**Test case 2: aspiration-based decision rules.** Dima et al. (2025) keep the vector of expected
totals of d evaluation metrics inside a convex aspiration set. They approximate feasibility sets by
simplices and propagate aspirations so that they stay feasible, at a cost linear in the number of
state–action–successor triples and polynomial in d. This fits as it is: vector-valued metrics are
V = c + KV with vector-valued c; the current aspiration E_t is a component of the AI player's
memory; aspiration propagation, with the paper's safety criteria, is an entry in the module of
decision rules; and since the paper treats the aspiration set as an instruction to the agent, it can
arrive through an instruction event of a non-AI player.

**A bridge between the two: satisficing active inference.** Classical expected free energy is a
convex function of expected totals. Take the metrics f_{τ,o}(x) = Ω(o | x) at step τ and
h(x) = H[Ω(· | x)]. Then E_π f_τ is the predicted distribution of outcomes at step τ, and
G(π) = Σ_τ KL[ E_π f_τ ‖ p̃ ] + E_π Σ_τ h(x_τ). The KL divergence is convex in its first argument, so
{G ≤ G₀} is, for any threshold G₀, a convex aspiration set in d = T·|O| + 1 dimensions (T steps, |O|
outcomes). Aspiration propagation then gives a *satisficing* active inference: whenever G ≤ G₀ is
feasible, it guarantees G ≤ G₀ by mixing actions instead of moving towards the minimiser of G. The
argument covers classical expected free energy only, not the sophisticated version.

**Cautions.**

- Ambiguity moves: aspiration propagation works with expectations under one model, so a robust
  version against the ambiguity agent is new theory.
- Expected free energy as a decision rule for AI players acts like an optimiser at high precision.
  Per step, G = −E ln p̃(o) − I(S; O), so it rewards the AI player for information about hidden
  states, including the hidden states of humans. This is one reason why active inference enters
  first as a human model.
- The caution about aspiration-driven AI players and present power (Section 5.6) applies here too.

---

## 6. Decisions register

### 6.1 Design decisions

Each entry states the decision, its status, and the checkpoint at which it freezes (Section 7).

1. **Waypoints** (decided). Events are waypoints; sub-moves never are; other agents' events count as
   waypoints for every human, as in the trajectory-power note. *Freezes at Stage 1.*
2. **Long-term power in continuous time** (decided). With ρ = 1, as the dynamic-consistency note
   suggests, LP is linear and aggregates over time as ∫ e^(−ω_r t) 2^(−η P(x_t)) dt, with the
   paper's axioms restated for continuous time. *Freezes at Stage 7.*
3. **Strategies** (decided). Behavioural strategies are primitive; pure strategies are the
   deterministic case. Still to check: which responsibility measures change when agents other than
   the assessed one may randomise. *Freezes at Stage 1.*
4. **Beliefs of AI players in the finite layer** (decided). Exact beliefs; a finite set of priors
   chosen by an initial chance or ambiguity move; memory represented by the observation history or
   by the finite set of reachable beliefs; finite-state controllers only as approximations; under
   terminal hazards, the finitely many events come from the event cut. *Freezes at Stage 5.*
5. **Ambiguity** (decided). Rectangular ambiguity only; ambiguity over trajectories is encoded by a
   hidden initial ambiguity move; decision rules that choose robust policies use rectangular
   ambiguity directly (Section 5.2). *Freezes at Stage 4.*
6. **Human models** (decided). One model, as in the EMPO paper: the goal-conditioned policy
   π_h(b_h(x), g_h), extended to utility functions u_h for assistance games (a goal is the special
   case u_h = U_h(·, g_h)). Actual behaviour is π_h at the actual goal or utility function; there is
   no separate behaviour map. The actual goal is an optional state component; models without it use
   the goal average. Visibility of the component is set by the information maps. EMPO needs no
   belief about actual goals and averages with the goal-volume measure induced by Ψ, which is not a
   prior; only in assistance games does an AI player hold a belief about u_h. *Freezes at Stage 3.*
7. **Scalars** (decided). A generic ordered field in the core; ℝ for metrics that need logarithms
   and real powers; ℚ with natural-number exponents (such as ζ = 2) for computed examples, lifted to
   every ordered field by transfer lemmas. *Freezes at Stage 0.*
8. **Code base** (decided). Build on elazarg/GameTheory wherever it fits, as an emerging standard,
   to stay compatible with other people's work. For responsibility (refined on 1 December 2026),
   reuse as much of the existing code of `responsibility_theory` as possible: ideally only import
   lines change and aliases are added, and a few things are renamed only if necessary (Section 8.6).
   If the two libraries need different Mathlib versions, compatibility with GameTheory takes
   precedence over avoiding a few internal changes to the responsibility code (the user's tentative
   preference, 1 December 2026; Section 8.6). Since GameTheory uses Mathlib's `PMF`
   with values in ℝ≥0∞ while the core is over a generic field, bridges into GameTheory's types are
   stated for real scalars. *Freezes at Stage 0.*
9. **Groups of agents** (decided). Information maps per agent (product information); sharing
   information only through explicit message actions. *Freezes at Stage 4.*
10. **Goal types** (decided). Trajectory goals and prevention goals as cylinder sets of event
    histories; reach sets later; undesired outcomes of responsibility are sets of histories, not
    goals; assistance games use utility functions. Goals are labels with a meaning map; goals about
    goals are allowed; the special goal types and the circularity caveat of Section 5.5 apply; Ψ must
    also weigh goals about goals. *Freezes at Stage 3.*
11. **Horizons** (decided). Terminal hazards; the rank comes from an event cut with the error bound
    of Section 5.3; a discretised clock only where a deadline matters. *Freezes at Stage 7.*
12. **Post-event kernels** (decided). The general post-event kernel only. What an agent has observed
    is part of the state and is read by its information map; likelihoods are derived conditional
    probabilities where a theorem needs them. *Freezes at Stage 1.*
13. **Power under a policy model of the AI players** (decided). General: power is evaluated under a
    policy model of the AI players that is a function of the power metrics, actual or hypothetical
    (Section 5.6). The guarantee of Dima et al. (2025) needs a policy model that does not depend on
    the AI player's aspiration. *Freezes at Stage 3, revisited at Stage 8.*
14. **Analyst, AI players and non-AI players; hierarchical models** (provisional, 1 December 2026).
    Sections 5.9 and 5.10. *Levels and maps freeze at Stage 6; codes and interpretation maps at
    Stage 8.*

### 6.2 Lean representation choices (to be fixed in Stage 0)

These are the choices that, like ℚ versus a generic field in `responsibility_theory`, would touch
every file if they were changed later. Each has a proposal; Stage 0 confirms or replaces it, with
reasons, and records the result here.

- **L1. Finite distributions.** A type of finitely supported distributions over the generic field
  K, with the monad operations (return and bind), expectation as a K-linear functional, and support.
  The laws (non-negativity, total mass one) are separate predicates, as `GTree.wfB` is in
  `responsibility_theory`. A bridge to Mathlib's `PMF` is stated for real scalars.
- **L2. States.** An opaque type (a `Fintype` in the finite layer) whose components are read
  through functions, not a record with fixed fields. Optional components (actual goals, codes,
  sensors) are then just more functions.
- **L3. Actions.** Global action types with an availability set per state, not dependent action
  types (the design document already decided this; it avoids dependent-type difficulties).
- **L4. Rates.** A finite type of discount rates in use; one discounted pre-event kernel and one
  occupation kernel per rate; rate-free post-event kernels.
- **L5. Values.** The linear solution operator for values in a module over K, so that vectors of
  metrics need no second implementation. Sets of values get their own operator (extension point B).
- **L6. Labels and meaning maps.** Goals, utility functions and models are referred to by labels
  (or codes) with separate meaning maps; models are never stored directly inside states.
- **L7. Laws as predicates.** Non-negativity, normalisation and rank decrease are separate
  predicates on the data, not built into the types.
- **L8. Versions and dependencies.** One Lean and Mathlib version for the whole project; a plan for
  `responsibility_theory` (a dependency at a fixed commit, or its code moved into the new repository
  with only import changes; Section 8.6) and for elazarg/GameTheory (dependency or bridge), based on
  the Stage 0 check of their versions. If the two do not build with the same Mathlib version, the
  user's tentative preference is to follow GameTheory: outside compatibility matters more than
  avoiding a few internal changes. The responsibility code is then adapted to GameTheory's Mathlib
  version (Section 8.6). Confirm this with the user once the versions are known.
- **L9. Beliefs after events of probability zero.** A convention for what an exact belief is after
  an observation history that had probability zero (for example: beliefs are defined only on
  histories of positive probability, or a default belief is used). This is needed in Stage 5;
  propose options in Stage 2 and ask the user.

---

## 7. Workplan: stages and checkpoints

### 7.1 Principles behind the order of work

1. **Keep the core small.** The core knows only states, movers, event types and their owners,
   actions, kernels, information maps, rank, waypoint flags and values. Goals, power, AI players,
   beliefs and hierarchies live in modules above it. Every addition to the core needs a reason that
   is written down.
2. **Attach new theories at extension points, not by editing the core** (Section 5.11).
3. **Decisions stay provisional until they are used.** A decision freezes when the first stage that
   relies on it passes its checkpoint. Until then, changing it is cheap.
4. **Test the core with trial definitions before freezing it.** Changing the core is cheap only
   while no proofs depend on it. Stage 2 therefore writes the key definitions of every intended use,
   without proofs, against the unchanged core. This is how this project avoids the kind of late,
   project-wide refactoring that the switch from ℚ to a generic field caused in
   `responsibility_theory` (about 300 files and several days of work).
5. **Reuse, do not re-implement.** Existing Lean code is reused directly wherever possible:
   `responsibility_theory` by import with aliases, changing as little as possible (Section 8.6).
   Where direct reuse is impossible (elazarg/GameTheory with its different scalars, the EMPO paper's
   equations), the connection is a bridge theorem.
6. **One owner for the core until the freeze.** Afterwards, Stages 3, 4 and 5 can run in parallel
   (by different people or agents), each owning its own files. Changes to shared upstream files are
   serialised and batched.
7. **Prove in the finite layer.** The measurable layer mainly carries agreement theorems (the finite
   layer is its discrete instance) and approximation bounds.
8. **Every stage ends with a checkpoint.** The checkpoint has written criteria, a short note
   (Section 9.2) and the user's approval. Each stage also gets a time box, set by the user; a stage
   that takes twice its time box stops for a review even if it is not finished.

### 7.2 Overview

| Stage | Purpose | Main results | Freezes | Checkpoint (in short) |
|---|---|---|---|---|
| 0 Set-up | Make the choices that every file depends on | Repository builds with the chosen versions; notes on the two libraries | Decisions 7, 8; L1–L8 recorded | Builds; single-file checks work; user approves the version plan |
| 1 Finite core | Single-level finite model and linear machinery | Unique solution of V = c + KV; elimination and its transitivity; aggregation lemma; transfer lemmas | Decisions 1, 3, 12 | No `sorry`; generic field; examples over ℚ checked |
| 2 Trial definitions | Test the core against every intended use | All trial files typecheck; three design counterexamples proved | Core interface v0.1 | No core change needed, or one batched change; user approves freeze |
| 3 EMPO | Power metrics end to end | Embedding of the paper's setting; LP recursion; weight theorem; invariance under relabelling | Decisions 6, 10, 13 | Proved without core change |
| 4 Responsibility, steerability | Reuse the responsibility library; add steerability | Unfolding into its tree type; its theorems applied directly; sub-move reordering invariance; prevention recursion | Decisions 5, 9 | Existing theorems applied, not re-proved or copied |
| 5 Beliefs, assistance games | Exact beliefs, learning, several AI players | Bayes filter = posterior; assistance game as a POMDP; model codes; sharing examples | Decision 4; L9; codes | Filter theorem over the generic field |
| 6 Hierarchies | Levels and maps between models | Exactness of macro models; aggregation; error bounds; responsibility brackets | Decision 14 (levels, maps) | Exactness theorem and one bound |
| 7 Measurable layer | Continuous time and "reality" | Path law; agreement with the finite layer; flows; truncation bounds; LP in continuous time | Decisions 2, 11 | Agreement theorem |
| 8 Analyst and embedded AI players | Reality with AI players inside | Interpretation maps; misspecification bound; several AI players | Decision 14 (codes, interpretation) | One misspecification bound |
| 9 Extensions | Active inference and aspiration-based rules | EFE results; feasibility sets; aspiration propagation; satisficing active inference | — | Proved through extension points, no core change |

**Dependencies between stages.** Stage 1 needs Stage 0; Stage 2 needs Stage 1; Stages 3, 4 and 5 need
Stage 2 and can run in parallel; Stage 6 needs Stages 3 and 4; Stage 7 needs Stages 1 and 2 and
profits from Stage 6; Stage 8 needs Stages 5, 6 and 7; Stage 9 needs Stage 2 (and Stage 5 for active
inference with learning).

### 7.3 Suggested module layout

Names are suggestions; the root namespace is to be chosen with the user. The layout follows the
design document's module table.

| Module | Content | Depends on |
|---|---|---|
| `Core/Dist` | Finite distributions over a generic field (L1) | Mathlib |
| `Core/Linear` | Systems V = c + KV over a rank, solved by backward induction; elimination; lumping | `Core/Dist`, Mathlib |
| `Core/Fin` | Finite event game form; policies; closing a model; path laws; continuation values | `Core/Linear` |
| `Core/Sets` | Extension point B: convex sets of value vectors, the Minkowski recursion, set-valued elimination, inner and outer approximations | `Core/Linear`, Mathlib convexity |
| `Core/Meas` | Measurable event game form; pre-event kernels into ℝ≥0 × E × X; post-event kernels; rank-bounded termination; path law by finite kernel composition | Mathlib probability |
| `Core/Agree` | The finite layer as the discrete instance of the measurable one, via R^ω and O^ω | `Core/Fin`, `Core/Meas` |
| `Instances/` | Flows with hazard and threshold events; later diffusions via Feynman–Kac | `Core/Meas` |
| `Views/EFG` | Unfolding; truncation into `GTree`; labels from information maps; recall predicates | `Core/Fin`, `responsibility_theory` |
| `responsibility_theory` (reused) | Its code, used unchanged via import, or moved with only import changes; aliases connect its names to the framework's (Section 8.6) | its pinned commit |
| `Views/SG` | Synchronous rounds; embedding of the EMPO paper's game form | `Core/Fin` |
| `Views/Macro` | Options; elimination; aggregation; groups of actors; annotations; reduction structures with proof obligations | `Core/Linear`, `Core/Fin` |
| `Hierarchy/` | Levels, maps, priors (decision 14) | `Views/Macro` |
| `Agents/` | Memories and filters of AI players; model codes (extension point A); interpretation maps | `Core/Fin`, `Core/Meas` |
| `Metrics/` | EMPO (ρ = 1 first), steerability, responsibility, assistance games, LP, expected free energy: definitions plus exactness or soundness per reduction | views |
| `Rules/` | Power-law policy; constrained assistance-game policy; aspiration propagation; softmax of expected free energy | `Metrics/`, `Core/Sets` |
| `Examples/` | Exact examples: the EMPO paper's situations, small economies on finite grids, the Heitzig–Hiller figures | all |
| `Trial/` | Trial definitions (Stage 2); not imported by the root file | all |

### 7.4 The stages in detail

#### Stage 0: set-up and representation choices

*Purpose.* Make the choices that every later file depends on, before writing any mathematics.

*Tasks.*

- 0.1 Ask the user for the repository name, its location (GitHub account), its visibility and its
  licence (Section 10).
- 0.2 Inspect elazarg/GameTheory: what it formalises; how it represents games, probabilities,
  information, strategies and policies; its Lean and Mathlib versions; its licence; how actively it
  is maintained. Write `notes/gametheory.md`: what to reuse, what to bridge to, what to leave alone.
  What was known on 1 December 2026: a fresh rewrite ("GameTheory2") begun on 27 February 2026,
  with 1,506 commits up to 17 November 2026 (15 to 363 a month), all by one author, Elazar Gershuni;
  about 1,250 Lean files; Apache 2.0 licence; on Lean `v4.36.0` and Mathlib tag `v4.36.0`, with a
  lessons note for each recent Lean upgrade in `docs/`; 81 closed pull requests, 3 closed issues and
  none open. It is developed with AI agents under an `AGENTS.md` whose method resembles this plan
  (architecture document, provisional decisions that must survive end-to-end tests, a delivery
  ledger; see `docs/GameTheory2Design.md`). Normal-form, extensive-form and other encodings compile
  into one core; probability is finitely supported. Risks: a single maintainer, a young and still
  moving design, no contribution guide. `responsibility_theory` (Lean `v4.35.0-rc3`) is one version
  behind, so adapting it should be small. Since the user is considering contributing to GameTheory,
  note where its design and ours meet, and propose an interface to discuss with its maintainer
  before writing code that depends on it.
- 0.3 Inspect `responsibility_theory` and make the inventory of Section 8.6: for each module (for
  example `Tree`, `InfoModel`, `Values`, `Likelihood`, `ListMinMax`, `Transform/`, `Axioms/`,
  `Results/`), whether it can be reused as it is, reused with aliases, needs renames, or is not
  needed; its generic-field set-up and transfer lemmas; its version pins. Write
  `notes/responsibility_theory.md` with this inventory and the proposed way of reuse (a dependency
  at a fixed commit, or the code moved with only import changes).
- 0.4 Decide the version plan (L8). Can both libraries be used with one Mathlib version? If not,
  the user's tentative preference is to use the Mathlib version that GameTheory builds with and to
  adapt the responsibility code to it (Section 8.6). Estimate the size of that adaptation (how many
  files and proofs break) and report it, together with the versions found, before starting it.
- 0.5 Fix L1 to L7 (Section 6.2), each with a short justification, and record them in the register.
- 0.6 Tooling: a lakefile with the pinned versions; a root import file; a script for checking a
  single file (`lake env lean <file>`); the `Trial/` folder outside the root import; a plan for a
  declaration browser generated from the compiled library (as in `responsibility_theory`); a
  checker for citations of Lean declarations in documents; continuous integration only if the user
  wants it.
- 0.7 Documentation skeleton: `README.md` (purpose, build instructions), `DECISIONS.md` (the register
  of Section 6, kept up to date), `NAMES.md` (a map between names from the literature and Lean
  names).

*Checkpoint 0.* The project builds with the chosen dependencies; single-file checks work; both notes
exist; L1 to L8 are recorded with reasons; the user has approved the repository details and the
version plan.

*Pitfalls.* ℚ or ℝ entering any type of the core; a dependency silently forcing an old Mathlib;
starting on mathematics before the version plan is settled.

#### Stage 1: the finite core

*Purpose.* Implement the finite single-level model and the linear backward-induction machinery that
every metric will use.

*Tasks.*

- 1.1 Finite distributions (L1), with their laws as predicates; basic lemmas (associativity of bind,
  linearity of expectation, support).
- 1.2 The finite event game form, starting from the sketch in Appendix A: states, movers, event types
  and owners, information maps, action types with availability, per-rate discounted pre-event and
  occupation kernels, rate-free post-event kernels, waypoint flags, rank. A well-formedness
  predicate: kernel laws, strict decrease of the rank, available actions where an owner must act,
  and terminal states.
- 1.3 Policies, policy profiles and resolutions of ambiguity; closing a model,
  Q^ω = R^ω ∘ π ∘ L; path laws as finite compositions.
- 1.4 The linear system V = c + KV for kernels that lower the rank: existence and uniqueness by
  backward induction, for values in a module over the field (L5); monotonicity (non-negative c and
  K give non-negative V).
- 1.5 Elimination: the definitions of c̃ and K̃; correctness (values on the retained states do not
  change); transitivity; truncation as elimination, with continuation values.
- 1.6 Aggregation (lumping): exactness under lumpability with metric-specific weights, and the
  one-sided bound when the human can steer within cells, at least in the form Stage 3 needs.
- 1.7 Transfer lemmas: every definition that produces values commutes with embeddings of ordered
  fields.
- 1.8 Exact examples over ℚ, including a tiny model with two movers, chance and an ambiguity move.

*Checkpoint 1.* No `sorry` and no added axioms in the main build; every statement is over a generic
ordered field; the examples over ℚ check; the transfer lemmas are proved; a checkpoint note.

*Pitfalls.* Dependent types creeping in; statements that hold only for a particular encoding (index
shapes, label names, branch orders) rather than invariantly; generality that no planned use needs.

#### Stage 2: trial definitions and design counterexamples

*Purpose.* Test the shape of the core against every intended use, cheaply, while changing the core
is still cheap.

*Tasks.* One file in `Trial/` per item, containing definitions and theorem statements; `sorry` is
allowed in this folder only.

- 2.1 EMPO: goal labels and meaning maps; the goal-volume measure; GAC, trajectory counts, IP, PP,
  TP, LP (ρ = 1, and general ρ as a definition); the policy model of the AI players as a parameter
  (decision 13); the power-law policy as a decision rule.
- 2.2 Steerability: prevention goals, prevention capability, R_e, S_r, the fleet aggregate.
- 2.3 Responsibility: the unfolding into the tree type of `responsibility_theory`, with labels
  (mover, b_i(x)); one of its responsibility degrees applied, unchanged, to an unfolded model; the
  aliases needed to connect its names to the framework's.
- 2.4 Assistance games: the optional utility label; the AI player's belief as a conditional
  probability; the value as an expected discounted sum.
- 2.5 World-model updating: an AI player's memory and Bayes filter; model hypotheses ϑ chosen by an
  initial chance or ambiguity move.
- 2.6 Extension point A: a model code with a meaning map into finite models, inside a mental state;
  a learning update of the code (for example Dirichlet counts).
- 2.7 Active inference: expected free energy (risk plus ambiguity) of a policy in an agent's own
  model; the sophisticated-inference recursion on reachable beliefs.
- 2.8 Extension point B: the set-valued recursion (signatures only).
- 2.9 Hierarchy: a two-level model with a state map, an action refinement into options, and the
  statement that the composed maps commute.
- 2.10 An embedded AI player: a toy reality in which an AI player's sensor reading, memory and model
  code are state components and its decision procedure is plugged in as its policy; reopening its
  choice for a counterfactual.
- 2.11 The measurable layer: type signatures of the same core objects with Mathlib's Markov kernels,
  to check early that the two layers can share their vocabulary.
- 2.12 The three design counterexamples over ℚ, *with proofs* (they are cheap, and they justify
  decision 1): (a) options do not determine counts: two options with identical laws of duration and
  next state have different counts; (b) treating sub-moves as waypoints changes counts; (c) at a
  fixed horizon, shrinking the time step without waypoint flags makes counts grow without bound.
- 2.13 An entity as a player (Section 5.1): a two-level example in which one coarse player stands for
  two finer players (two humans in a household, or a fleet of two robots); the condition that the
  coarse player's behaviour is realisable by its members; the annotation with the members'
  powerlessness mass.

*Checkpoint 2 (freeze of the core interface, version 0.1).* Every trial file typechecks against the
unchanged core, or the core was changed once, in one batch, and everything was checked again. The
checkpoint note lists every awkward spot (encoding overhead) and how it was resolved, and proposes
options for L9. The user approves the freeze.

*What to look for.* Universe levels when models are stored in states (codes avoid this); beliefs
after histories of probability zero (L9); dependent action types; information maps that cannot
express perfect recall; anything that forces ℚ or ℝ into the core.

#### Stage 3: EMPO end to end (finite layer)

*Purpose.* State the EMPO paper's quantities inside the framework and prove the main structural
results.

*Tasks.*

- 3.1 The embedding theorem: the paper's finite acyclic stochastic game form is the synchronous
  special case; GAC, IP and PP agree; LP agrees under per-event aggregation (ρ = 1).
- 3.2 GAC as a linear metric; trajectory counts via V = 1 + K_h V; the Bellman equation of LP for
  ρ = 1; IP through exponentiated counts over ℚ (natural ζ) and through logarithms over ℝ.
- 3.3 Invariance of all metrics under relabelling of states, events and goal labels.
- 3.4 The weight theorem: (W1) and (W2) force W(p) = (p/p₀)^(1−ζ), over ℝ. Get the
  trajectory-power note from the user first.
- 3.5 Goals: labels and meaning maps; an example of a goal about goals; the predicates for the
  special goal types of Section 5.5.
- 3.6 Decision 13: power under a policy model of the AI player that depends on the metrics, actual
  and hypothetical, computed by one backward induction.
- 3.7 Selected results of the paper that are within reach, for example the corollary that protects a
  person's last bit of power (if k ≤ 2^ξ − 1, reducing one person's power from 1 bit to 0 cannot be
  made up by raising k others' powers from 1 bit each to any values), and exact versions of the
  paradigmatic examples. Choose them with the user.
- 3.8 Optional and larger: the paper's axiomatic characterisations of the forms of GAC, IP, PP, TP
  and LP. They rest on representation theorems (expected utility, additive separability, the
  Pigou–Dalton principle, functional equations of Cauchy type). Check what Mathlib offers before
  committing, and treat each characterisation as a project of its own.

*Checkpoint 3.* Tasks 3.1 to 3.6 proved without changes to the core (or with one batched change,
explained in the note); one worked example over ℚ with exact numbers; a checkpoint note.

#### Stage 4: responsibility, steerability, ambiguity and groups

*Purpose.* Reuse `responsibility_theory`, add the steerability strand, and settle ambiguity and
groups.

*Tasks.*

- 4.1 The unfolding of a finite model into `responsibility_theory`'s own tree type, and its
  correctness: the unfolded tree has the same path law, outcomes and information structure as the
  model. Since the tree type is reused, its responsibility degrees apply to unfolded models without
  any further bridge.
- 4.2 Apply existing theorems of `responsibility_theory` to unfolded models directly, without
  re-proving or copying them. Where a theorem needs hypotheses (for example perfect recall), derive
  them from properties of the information maps.
- 4.3 Perfect recall characterised by the information maps.
- 4.4 Invariance of the waypoint chain, and of every metric, under reordering hidden sub-moves within
  an event.
- 4.5 Steerability: the prevention recursion as an instance of the linear core; S_r; the fleet
  aggregate; agreement with the steerability note.
- 4.6 Ambiguity: rectangular ambiguity; the reduction of ambiguity over trajectories to a hidden
  initial ambiguity move, as a theorem about metrics under fixed policies.
- 4.7 Groups: product information maps; message actions; the group information models of
  `responsibility_theory`, reused.
- 4.8 The open question of decision 3: which responsibility measures change when agents other than
  the assessed one may randomise.

*Checkpoint 4.* Tasks 4.1, 4.2, 4.4 and 4.5 done; a checkpoint note.

#### Stage 5: beliefs, assistance games and world-model updating

*Tasks.*

- 5.1 The Markov property of the state augmented with memories.
- 5.2 Exact beliefs: the Bayes filter equals the posterior, over the generic field, with the
  convention L9.
- 5.3 Assistance games as partially observed Markov decision processes of the AI player inside the
  framework; one small exact example.
- 5.4 Model codes (extension point A): a mental state with a code; a learning update; finiteness of
  the set of reachable beliefs.
- 5.5 Several AI players with different information and different principals: definitions;
  information sharing by messages; an exact example in which sharing changes estimated power, and
  one in which two AI players with different priors still disagree after sharing all data.
- 5.6 Model uncertainty at the level of LP: the credence over (ϑ, x) enters only the outer
  expectation.

*Checkpoint 5.* The filter theorem; the assistance-game example; codes work without universe
problems; a checkpoint note.

#### Stage 6: hierarchies of models (finite)

*Tasks.*

- 6.1 Hierarchical models as in Section 5.9: a partially ordered set of levels, state maps, action
  refinements, actor maps, commutation; priors per level, with consistency as a property.
- 6.2 Exactness: the macro model is exact for policies restricted to its options; exact aggregation
  under lumpability with metric-specific weights; one-sided bounds otherwise.
- 6.3 Error bounds for the synchronous discretisation of expected-value metrics, in terms of event
  rates and the step length.
- 6.4 Sound responsibility brackets on macro models, monotone under refinement.
- 6.5 Consistency under updates: a refinement reduces back to the old model, exactly or inside its
  brackets; local refinements leave the rest of a coarse model unchanged.
- 6.6 Entities as players (Section 5.1): realisability of a coarse player's behaviour by its members
  (exactness), one-sided bounds otherwise; power annotations for entities that stand for several
  humans; an entity's responsibility at the coarse level compared with its members' group
  responsibility at the finer level.

*Checkpoint 6.* An exactness theorem and at least one error bound; a checkpoint note.

#### Stage 7: the measurable layer

*Tasks.*

- 7.1 The measurable event game form with Mathlib kernels; the path law by finite composition;
  rank-bounded termination.
- 7.2 Agreement: the finite layer is the discrete instance of the measurable layer (for real
  scalars), via R^ω and O^ω.
- 7.3 Instances: flows with hazard and threshold events (piecewise-deterministic processes); the
  proposition on flows from the trajectory-power note.
- 7.4 Truncation error bounds: geometric tails under a terminal hazard, Poisson tails under a time
  horizon.
- 7.5 LP in continuous time with ρ = 1 (decision 2): restate the axioms for aggregation over time
  and derive the integral form.
- 7.6 Later and optional: diffusions with state-dependent intensities via Feynman–Kac, if the
  stochastic-calculus libraries allow it.

*Checkpoint 7.* The agreement theorem; one continuous example; the truncation bound; a checkpoint
note.

#### Stage 8: the analyst, embedded AI players and several AI players

*Tasks.*

- 8.1 Reality as the finest level of the analyst's hierarchy, with the AI players' sensors,
  actuators, memories and model codes as state components and their procedures inside the dynamics
  (Section 5.10).
- 8.2 Interpretation maps; exactness when they commute with the dynamics; a misspecification bound
  for at least one metric.
- 8.3 Several AI players with a shared no-disempowerment objective and different principals;
  information sharing; examples.
- 8.4 Decision 13 revisited in this setting.

*Checkpoint 8.* At least one misspecification bound; one example with several AI players; a
checkpoint note.

#### Stage 9: extensions through the extension points

*Tasks.*

- 9.1 Active inference: the decomposition of expected free energy into risk and ambiguity;
  sophisticated expected free energy as a backward induction on the graph of reachable beliefs;
  convexity of classical expected free energy in expected totals; active inference as a model of
  human behaviour.
- 9.2 Aspiration-based rules: every policy value lies in 𝒱(x), and every point of 𝒱(x) is the value
  of some randomised, history-dependent policy; set-valued elimination; aspiration propagation keeps
  the expected total inside an inner approximation and fulfils the aspiration in expectation (Dima
  et al. 2025, restated over the generic field); soundness of macro aspirations under refinement.
- 9.3 Satisficing active inference (Section 5.11).

*Checkpoint 9.* These results are proved through the extension points, with no change to the core.

---

## 8. Working rules for the Lean code

These rules are adapted from `LESSONS_LEAN.md` and the project rules of `responsibility_theory`,
where they were learned the hard way. They apply in every stage.

### 8.1 Mathematics

1. **Generic scalars from day one.** State definitions and theorems over an abstract ordered field
   (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`), and add `[Archimedean K]` only where a
   proof needs it. Use ℚ only to evaluate concrete examples, and ℝ only for metrics that need
   logarithms or real powers. A default argument `K := ℚ` hides the problem (statements silently
   stay over ℚ); use it at most as a temporary bridge.
2. **Separate mathematics from computation.** Propositional definitions are the reference. Boolean
   checkers used for computation get an agreement lemma.
3. **Encodings must not leak into results.** Index shapes, label names and branch orders are
   encoding choices. Every construction must be invariant under renaming and re-indexing, by
   definition or by a theorem; otherwise results become artefacts of the encoding.
4. **Transfer lemmas early.** For every building block, prove that values commute with embeddings of
   ordered fields. This lifts every concrete counterexample over ℚ to every ordered field. Statements
   of the ε–δ kind (continuity) need symbolic proofs over K instead, since non-Archimedean fields
   have infinitesimals.
5. **Names mean one thing.** A name taken from the literature keeps its literal meaning; modified
   versions get new names; keep the map in `NAMES.md`. Use the EMPO paper's names and symbols
   (C_h^{g_h}, I_h, P, T, L; γ_h, γ_r, ζ, ξ, η, ρ, β_r; π_h(·, g_h), 𝒢_h, U_h) and do not invent
   alternatives for them. Utility functions in assistance games are written u_h.
6. **Laws as separate predicates** (L7).
7. **Claims need theorems.** Everything claimed in a paper or supplement must be a Lean theorem,
   cited by its name, file and line, and checked mechanically. Results of prototypes or numerical
   experiments are evidence, never theorems; mark them separately (p✓ and p✗ for prototype
   evidence, ✓ and ✗ for Lean theorems, ? for open).
8. **Verdict marks** in generated tables: plain ✓ or ✗ when proved for every ordered field; a
   subscript a when proved for every Archimedean ordered field; a subscript ℚ when proved over ℚ
   only so far; * when proved under an extra hypothesis. A counterexample over ℚ counts as ✗ once it
   is lifted to every field.

### 8.2 Build discipline (the biggest time sink in the previous project)

9. **Edit in bulk, build once.** `lake build` recompiles a module whenever its saved content or one
   of its imports changed. Check single files with `lake env lean <file>`, which compiles nothing
   downstream, and run one full `lake build` per batch of edits. In the previous project about 40 %
   of all agent time went into repeated full builds and waiting for them.
10. **Never touch upstream files casually**, not even their documentation comments: every change
    rebuilds everything downstream. Batch changes to the core into one edit; after the freeze, use
    the procedure of Section 9.3.
11. **Memory is the binding limit.** Run one Lean process at a time; keep `LEAN_NUM_THREADS` low for
    heavy modules; avoid kernel evaluation (`decide +kernel`) of large objects and derive values from
    invariances instead.
12. **Push work in progress often.** Containers restart and usage limits interrupt sessions. Work in
    progress goes into files that the root import file does not import (for example `Trial/` or a
    `wip/` folder), so that the main build stays clean.
13. **Build environment.** If `lake` is not on the PATH, run `export PATH="$HOME/.elan/bin:$PATH"`. A
    fresh container may need elan, the pinned toolchain and `lake exe cache get` before the first
    build. Run long builds in the background and poll their log.
13a. **Version policy.** Neither Lean nor Mathlib is backwards compatible: renamed declarations keep a
    deprecation warning for about six months, then disappear, and Lake allows only one version of
    each package in a project. Therefore: update the framework (and `responsibility_theory`, in its
    own repository) every month, with each stable Lean release, to Mathlib's matching tag; upgrade one
    Lean version at a time, so that deprecation warnings point to the new names; keep a short
    lessons note per upgrade (as GameTheory does); freeze only what papers cite, through archived
    exports. Offer general-purpose results (for example finite distributions over ordered fields,
    backward-induction lemmas) to Mathlib, where they are maintained along with it.

### 8.3 Working with several agents

14. Give each agent a self-contained task: the files it owns, the files it must not touch, the build
    rules, the memory limits, and the format of its report. Concurrent agents on shared upstream
    files cause rebuild storms and merge conflicts, so serialise upstream work and parallelise
    downstream work.
15. Verify agents' claims against the repository (history, search, builds) before reporting them.
16. Make obvious design decisions without asking; ask only for genuine choices; record both in the
    decisions register.

### 8.4 Documentation

17. Keep one generated source of truth (theorem names → tables and declaration browser) and
    regenerate documents from it; hand-maintained tables drift.
18. A declaration browser generated from the compiled library (statements, sources, uses) is cheap
    and very useful for checking what was actually proved. Commit the generated page so that readers
    need no Lean installation.
19. Cite Lean declarations with file and line, and check the citations mechanically after every
    refactoring.
20. For later papers and supplements: first a purely mathematical section that defines the framework
    in standard terminology (no Lean names, file paths, encodings or casts); then a section on the
    Lean encoding with a table "mathematical notion ↔ Lean declaration (file:line)"; then axioms,
    measures and the name map; verdict tables generated from the library, never by hand.

### 8.5 Repository conventions

21. Commits: follow the commit conventions your session provides, including its attribution lines;
    no model identifiers in repository files (as in `responsibility_theory`); commit messages
    describe the mathematical change.
22. Branches, pull requests and continuous integration: as the user specifies (Section 10).
23. Style of all written text: brief and precise, mathematical where it helps; no flattery; claim
    only what is proved or tested; always ask yourself whether what you wrote is correct; British
    spelling; gender-neutral language.

### 8.6 Reusing the responsibility code

The framework should reuse as much of the existing Lean code of `responsibility_theory` as possible.
Ideally, only import lines change and aliases are added; a few things are renamed only if necessary.
In order of preference:

24. **Use it unchanged, by import.** Depend on `responsibility_theory` at a fixed commit (or tag),
    with the same Lean and Mathlib versions.
25. **Connect names by aliases on the framework side** (abbreviations, `export`, notation), so that
    the framework's vocabulary and `responsibility_theory`'s names refer to the same declarations.
    List the aliases in `NAMES.md`.
26. **If the code has to live in the new repository** (for example to place it in the framework's
    module hierarchy; decide this with the user), move or copy the files with only their import lines
    changed, and record the source commit.
27. **Rename only where unavoidable**, for example to resolve a clash with a framework name, and
    record every rename in `NAMES.md`.
28. **Re-implement only what cannot be reused**, with a reason in the decisions register.

Constraints:

- `responsibility_theory` backs submitted papers whose supplements cite its declarations by name,
  file and line, checked by its tools (`tools/check_paper_names.py`, `tools/check_cites.py`). Never
  edit that repository from the framework project. If a change there is unavoidable (for example
  adapting it to another Mathlib version), it is made in that repository under its own rules: its
  `CLAUDE.md`, its rename procedure, and its citation checks, which must pass afterwards, if
  necessary after updating the citations. The submitted versions of the papers refer to frozen
  exports of the code (see its `HANDOVER.md`); do not refresh those exports while the papers are
  under review.
- Reuse by import needs one Lean and Mathlib version. Compatibility with elazarg/GameTheory takes
  precedence (the user's tentative preference, 1 December 2026): outside compatibility matters more
  than avoiding a few internal changes. If the two libraries do not build with the same Mathlib
  version, use the version that GameTheory builds with and adapt the responsibility code to it. Make
  that adaptation in `responsibility_theory` itself, under its own rules (see the first constraint),
  so that one live copy of the code remains, and let the framework depend on the adapted commit. If
  GameTheory lags far behind current Mathlib, ask the user whether to propose an update to
  GameTheory instead of moving the responsibility code to an older Mathlib.
- Before defining anything in the framework, check whether `responsibility_theory` already defines
  it (for example its generic-field set-up and transfer lemmas, finite minima and maxima, trees,
  strategies, information models, values and likelihoods), and reuse it if so.
- The extensive-form view produces `responsibility_theory`'s own tree type. Its responsibility
  measures and theorems then apply to unfolded models directly; what remains to prove is the
  correctness of the unfolding (Stage 4).

---

## 9. Success criteria, checkpoint notes and changes of course

### 9.1 Definition of done

A definition or theorem in the main build is done when:

- it contains no `sorry` and relies on no added axioms;
- it is stated over a generic ordered field wherever the mathematics allows (ℝ only where logarithms
  or real powers are needed);
- definitions that produce values have transfer lemmas;
- it is invariant under relabelling wherever that applies;
- each new definition has at least one exact example (over ℚ);
- its documentation comment states the mathematical meaning in standard terms, and `NAMES.md` has an
  entry when the name comes from the literature;
- every document that cites it cites it correctly (checked mechanically).

### 9.2 Checkpoint notes

At the end of each stage, write `checkpoints/CHECKPOINT-<n>.md` with:

- what was done, with the names of the main theorems;
- which decisions froze;
- every change to the core, with the reason;
- every awkward spot (encoding overhead) found, and how it was resolved;
- what was harder than expected, and why;
- open questions, and what the next stage needs;
- time used compared with the time box.

Then ask the user to review the note. The next stage starts after the user's approval.

### 9.3 Changing a frozen decision

Write a short proposal: what should change and why; the alternatives considered; the affected files;
a migration plan. Ask the user. If approved, implement the change as one batch in which all
dependent files are migrated, run the full build, and record the change in the decisions register.

### 9.4 Measures of health

- **Core stability.** Count the changes to the core after the freeze. More than one batched change
  within a stage stops the stage for a review.
- **Encoding overhead.** If expressing a concept needs much more code than its mathematical
  definition, report it as a sign that the representation is wrong.
- **Reuse before bridges, bridges before re-implementation.** Existing code is reused where possible
  (Section 8.6); otherwise existing results are reached by bridge theorems.
- **Build health.** Single-file checks stay fast; full builds and memory stay within the limits of
  Section 8.2.

### 9.5 Triggers for changing course

Stop, write a note and ask the user when:

- a trial definition or a stage needs a change to the frozen core (a second one within one stage);
- two stages need incompatible versions of the same definition (then parametrise the definition or
  split the module);
- a stage takes twice its time box;
- one of the requirements of Section 9.6 turns out to be unattainable as stated.

### 9.6 Requirements for the finished framework

From the design document, in plain words:

- **R1 One semantics.** A single object from which all metric families are defined, without copies
  of states, policies or information for each strand.
- **R2 Hierarchy with weights.** Coarse models are derived from finer ones by explicit reductions in
  time, space and actors. Each reduction carries the weights and other data that a metric needs, and
  every metric commutes with every reduction, exactly or within a stated bound.
- **R3 Continuum allowed, not required.** Every definition has a finite, computable instance.
  Continuous time and state are generalisations whose finite special cases provably coincide with
  the finite layer. The EMPO paper's recursion is a special case at the level of theorems.
- **R4 Epistemic states of non-AI players in the state.** Beliefs, memory, observations and,
  optionally, actual goals are components of the state. Behaviour depends on the state only through
  the information map. Wrong beliefs and forgetting are allowed.
- **R5 Epistemic states of AI players.** An AI player's information state is explicit, updated by a
  lawful filter, and available to the quantities that concern non-AI players, which depend on what
  the AI player will do.
- **R6 No simultaneity at the bottom.** One mover per move. Simultaneity arises only from hidden
  information or from coarse-graining.
- **R7 Ambiguity.** Non-probabilistic uncertainty is a first-class part of the framework: ambiguity
  nodes in responsibility, sets of probabilities in world models, nested models with ambiguity.
- **R8 Goals as properties of histories.** Reach goals and sequences of event outcomes (EMPO),
  prevention goals (steerability), undesired outcomes (responsibility) and utility functions
  (assistance games) are measurable sets or functions of event histories.
- **R9 Non-maximising decision rules.** Policies of AI players may be prescribed functional forms,
  such as the power-law policy or constraints on LP and on aggregate steerability, not only optima.
- **R10 Lean discipline.** Generic scalars, mathematics separated from computation, encodings that
  do not leak into results, and reuse of the existing tree library.
- **R11 Finite time.** No cyclic or infinite-time models. Every model terminates, and truncated
  models carry continuation values on their terminal states.
- **R12 Extensibility.** Active inference (as a model of human behaviour, and possibly as a decision
  rule for AI players) and the aspiration-based policies of Dima et al. (2025) can be added later
  without changing the core.

---

## 10. Questions for the user

Ask each question when the stage in brackets begins, together with your proposal.

1. (Stage 0) The repository's name, the GitHub account it should live under, its visibility, and its
   licence.
2. (Stage 0) The policy for branches and pull requests, and whether continuous integration should run.
3. (Stage 0) How to reuse `responsibility_theory`: as a dependency at a fixed commit, or with its
   code moved into the new repository (only import changes). And, once the versions are known,
   confirmation of the Mathlib version: the user's tentative preference is GameTheory's, with the
   responsibility code adapted to it.
4. (Stage 2) The convention L9 for beliefs after observation histories of probability zero.
5. (Stage 3) The current versions of the trajectory-power note (definitions of q_h, Ψ, p₀, and the
   weight theorem) and of the steerability note.
6. (Stage 3) Which of the EMPO paper's results to formalise first, and whether to attempt the
   axiomatic characterisations.
7. (Stage 4) Which theorems of `responsibility_theory` to transport first.
8. (Stage 6) The draft on nested models with ambiguity, if Stage 6 should follow it; and whether
   hierarchies should be chains or general partial orders (decision 14).
9. (Stage 8) Whose power counts in the metrics: humans only, or also other non-AI players such as
   animals. This is a normative input.
10. (Any stage) The time box for each stage.

---

## 11. References

- Aumann, R.J. (1976) 'Agreeing to disagree', *The Annals of Statistics*, 4(6), pp. 1236–1239.
  <https://doi.org/10.1214/aos/1176343654>
- Crawford, V.P. and Sobel, J. (1982) 'Strategic information transmission', *Econometrica*, 50(6),
  pp. 1431–1451. <https://doi.org/10.2307/1913390>
- Da Costa, L., Parr, T., Sajid, N., Veselic, S., Neacsu, V. and Friston, K. (2020) 'Active inference
  on discrete state-spaces: a synthesis', *Journal of Mathematical Psychology*, 99, 102447.
  <https://doi.org/10.1016/j.jmp.2020.102447>
- Davis, M.H.A. (1984) 'Piecewise-deterministic Markov processes: a general class of non-diffusion
  stochastic models', *Journal of the Royal Statistical Society: Series B (Methodological)*, 46(3),
  pp. 353–388. <https://doi.org/10.1111/j.2517-6161.1984.tb01308.x>
- de Moura, L. and Ullrich, S. (2021) 'The Lean 4 theorem prover and programming language', in
  Platzer, A. and Sutcliffe, G. (eds) *Automated Deduction – CADE 28*. Lecture Notes in Computer
  Science, 12699. Cham: Springer, pp. 625–635. <https://doi.org/10.1007/978-3-030-79876-5_37>
- Degenne, R. (2025) 'Markov kernels in Mathlib's probability library', arXiv:2510.04070.
  <https://doi.org/10.48550/arXiv.2510.04070>
- Degenne, R., Ledvinka, D., Marion, E. and Pfaffelhuber, P. (2025) 'Formalization of Brownian motion
  in Lean', arXiv:2511.20118. <https://doi.org/10.48550/arXiv.2511.20118>
- Dima, S., Fischer, S., Heitzig, J. and Oliver, J. (2025) 'Non-maximizing policies that fulfill
  multi-criterion aspirations in expectation', in Freeman, R. and Mattei, N. (eds) *Algorithmic
  Decision Theory. ADT 2024*. Lecture Notes in Computer Science, 15248. Cham: Springer.
  arXiv:2408.04385. <https://doi.org/10.48550/arXiv.2408.04385>
- elazarg (n.d.) *GameTheory: a formalization of finite game theory in Lean 4 / Mathlib*
  [software]. <https://github.com/elazarg/GameTheory>
- Friston, K., Da Costa, L., Hafner, D., Hesp, C. and Parr, T. (2021) 'Sophisticated inference',
  *Neural Computation*, 33(3), pp. 713–763. <https://doi.org/10.1162/neco_a_01351>
- Givan, R., Dean, T. and Greig, M. (2003) 'Equivalence notions and model minimization in Markov
  decision processes', *Artificial Intelligence*, 147(1–2), pp. 163–223.
  <https://doi.org/10.1016/S0004-3702(02)00376-4>
- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2016) 'Cooperative inverse
  reinforcement learning', *Advances in Neural Information Processing Systems 29*.
  arXiv:1606.03137. <https://doi.org/10.48550/arXiv.1606.03137>
- Heitzig, J. (2026a) 'Steerability of a robot fleet by one overseer: mirrored axioms and their
  relation to human power', working note. <https://mensch72.github.io/posts/2026-11-fleet-steerability/>
- Heitzig, J. (2026b) 'Would a robot that manages human power keep its promises? Dynamic consistency
  of the power-law policy of Heitzig and Potham (2026), on toy trees', working note, 28 November.
  <https://mensch72.github.io/posts/2026-11-empo-dynamic-consistency/>
- Heitzig, J. (in preparation) 'Human power over trajectory goals in an event-driven continuous
  world, and its consistent coarse-graining'.
- Heitzig, J. (2026) *responsibility_theory* [Lean 4 library, private repository].
- Heitzig, J. and Hiller, S. (2020) 'Degrees of individual and groupwise backward and forward
  responsibility in extensive-form games with ambiguity, and their application to social choice
  problems', arXiv:2007.07352. <https://doi.org/10.48550/arXiv.2007.07352>
- Heitzig, J. and Potham, R. (2026) 'A fair objective for human-empowerment-preserving AI:
  desiderata, design, and likely behavioral consequences', arXiv:2608.08240.
  <https://doi.org/10.48550/arXiv.2608.08240>
- Iyengar, G.N. (2005) 'Robust dynamic programming', *Mathematics of Operations Research*, 30(2),
  pp. 257–280. <https://doi.org/10.1287/moor.1040.0129>
- Laidlaw, C., Bronstein, E., Guo, T., Feng, D., Berglund, L., Svegliato, J., Russell, S. and Dragan,
  A. (2025) 'AssistanceZero: scalably solving assistance games', *Proceedings of the 42nd
  International Conference on Machine Learning*, PMLR 267, pp. 32278–32305. arXiv:2504.07091.
  <https://doi.org/10.48550/arXiv.2504.07091>
- Marion, E. (2025) 'A formalization of the Ionescu-Tulcea theorem in Mathlib', arXiv:2506.18616.
  <https://doi.org/10.48550/arXiv.2506.18616>
- Marthi, B., Russell, S. and Wolfe, J. (2007) 'Angelic semantics for high-level actions',
  *Proceedings of ICAPS 2007*. No DOI; technical report UCB/EECS-2007-89:
  <https://www2.eecs.berkeley.edu/Pubs/TechRpts/2007/EECS-2007-89.html>
- The mathlib Community (2020) 'The Lean mathematical library', in *Proceedings of the 9th ACM
  SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*. New York: ACM,
  pp. 367–381. <https://doi.org/10.1145/3372885.3373824>
- Nilim, A. and El Ghaoui, L. (2005) 'Robust control of Markov decision processes with uncertain
  transition matrices', *Operations Research*, 53(5), pp. 780–798.
  <https://doi.org/10.1287/opre.1050.0216>
- Piccione, M. and Rubinstein, A. (1997) 'On the interpretation of decision problems with imperfect
  recall', *Games and Economic Behavior*, 20(1), pp. 3–24. <https://doi.org/10.1006/game.1997.0536>
- Stahl, D.O. and Wilson, P.W. (1995) 'On players' models of other players: theory and experimental
  evidence', *Games and Economic Behavior*, 10(1), pp. 218–254.
  <https://doi.org/10.1006/game.1995.1031>
- Waugh, K., Schnizlein, D., Bowling, M. and Szafron, D. (2009) 'Abstraction pathologies in extensive
  games', *Proceedings of the 8th International Conference on Autonomous Agents and Multiagent
  Systems (AAMAS 2009)*, pp. 781–788. <https://doi.org/10.1145/1558109.1558119>
- Wiesemann, W., Kuhn, D. and Rustem, B. (2013) 'Robust Markov decision processes', *Mathematics of
  Operations Research*, 38(1), pp. 153–183. <https://doi.org/10.1287/moor.1120.0566>

---

## Appendix A. Lean sketch of the finite single-level model

A starting point for Stage 1, taken from the design document and adjusted to Section 6.2. It is a
sketch and has not been compiled; Stage 0 revises it according to L1 to L7.

```lean
-- Sketch, not compiled. Laws (non-negativity, normalisation, strict decrease of the rank)
-- are separate predicates (L7), as `GTree.wfB` is in responsibility_theory.
structure FinEventGame (K : Type*) (Rate : Type*) where
  X : Type*                           -- states: opaque (L2); components are read through functions
  [finX : Fintype X]
  M : Type*                           -- movers: non-AI players, AI players, chance, ambiguity agent
  E : Type*                           -- event types
  owner : E → M
  B : M → Type*                       -- information states
  info : (i : M) → X → B i            -- information maps b_i
  A : M → Type*                       -- global action types (L3)
  avail : (e : E) → X → Finset (A (owner e))
  pre  : Rate → X → E → X → K         -- R^ω(x; e, y) = E[e^(−ωτ); next event e, pre-event state y]
  occ  : Rate → X → X → K             -- O^ω(x; z): discounted occupation between events
  land : (e : E) → X → A (owner e) → X → K   -- rate-free post-event kernel L_e(y, a; x′)
  waypoint : E → X → Bool
  rank : X → ℕ                        -- lowered by every move; terminal states end the chain

/-- Metric-specific continuation values, read only on terminal states. -/
structure Continuation {K Rate : Type*} (G : FinEventGame K Rate) (V : Type*) where
  value : G.X → V

-- Labels and meaning maps (L6), sketch: goal labels form a type fixed before X;
-- their meanings are defined afterwards; the actual-goal component is optional.
-- structure GoalSpec {K Rate : Type*} (G : FinEventGame K Rate) where
--   Goal    : Type*                  -- the labels 𝒢_h
--   meaning : Goal → List G.X        -- a waypoint sequence (trajectory goals), later cylinder sets
--   actual  : Option (G.X → Goal)    -- the optional actual goal g_h(x)

-- Extension point B (sketch): set-valued continuations reuse
-- `Continuation G (Set (Fin d → K))`. Sets under Minkowski sums do not form a module,
-- so they get their own backward operator instead of the one in Core/Linear.
```
