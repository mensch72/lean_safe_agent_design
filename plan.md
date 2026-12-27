# Plan: a common Lean 4 framework for human power (EMPO), steerability, responsibility, assistance games and world-model updating

Version 3, 3 December 2026; approved by the user on the same day. Written for a coding session by
Jobst Heitzig with Claude. Version 2 incorporated the Stage 0 inspection of the sources (Section
1.5). Version 3 puts axioms before formulas, fixes the layout of the libraries and adds a step
protocol (Section 1.6). The user's rulings of 3 to 10 December 2026 were applied to it in one batch
(the last entry of Section 1.6). This plan is a living document: it is kept up to date as the work
proceeds.

Design source: the living design document "A common Lean framework for EMPO, steerability,
responsibility, assistance games and world-model updating"
(<https://claude.ai/artifact/C7iHJoc52KPWApn75Pjgdp>). This plan is meant to be self-contained;
the design document has more background and the reasoning behind each choice. Where the two
disagree, this plan is the newer one.

---

## 1. About this plan

### 1.1 Who this plan is for

This plan is written for a coding session, an AI coding agent or a person, that will build a new
Lean 4 library on top of Mathlib. The library has the root namespace `SafeAgents` and lives in the
public repository `mensch72/lean_safe_agent_design` under the Apache 2.0 licence. The plan assumes
working knowledge of Lean 4 and Mathlib, and of at least one of the following fields: game theory,
probability theory, decision theory, or reinforcement learning. It does not assume that the reader
knows the user's papers. Section 3 summarises them, and Section 4 defines every technical term that
this plan uses, in words that should make sense to readers from each of these fields.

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
- **Default**: an obvious choice made by this plan; it holds unless the user objects (Section 1.5).
- **Proposed amendment**: a change to a decided text; the decided text stands until it is approved.
- **Amendment (approved …)**: an approved change to a decided text; it is part of the decision and
  takes precedence over the text before it where the two differ.
- **Fixed in Stage 0; tested by …**: a representation choice (6.2); it stands unless its test fails.

Every decision stays revisable until the first stage that depends on it has passed its checkpoint
(Section 7). From then on it is *frozen*. Section 9.3 describes how a frozen decision can still be
changed when there is a good reason.

### 1.4 What to do when something does not fit

If a definition or a proof does not fit the design described here, do not work around the problem
quietly. Stop, write down what does not fit and why (in the checkpoint note of the current stage,
Section 9.2), list the options you see, and ask the user. Small and obvious design choices you may
make yourself, as long as you record them in the decisions register (Section 6). The general rule
is: make obvious decisions without asking, and ask only for genuine choices.

### 1.5 What changed in Version 2

Stage 0 inspected the sources in sixteen reports, each checked by a second reader, and recorded 122
discrepancies between Version 1 and the sources in a register. Version 2 implements that register.
It contains: corrections where Version 1 misquoted or contradicted a source; the user's decisions of
2 December 2026, entered as decided; facts measured in Stage 0; and defaults and open points, marked
as described below. Two materials are mature and win over everything else, this plan included: the
responsibility material (the paper and the Lean library) and the EMPO paper in the version
designated by the user. No section, decision, L-item, task, rule or requirement has changed its
number; new items stand at the end of their lists (rules 29 to 34 at the end of the subsections 8.2
to 8.4 to which they belong), and a dropped task keeps its number. Section 6.2 records the
representation of the finite core that Stage 0 fixed (L1 to L7, and the new items L10 to L16) and
tested in a compiled sketch (Appendix A; since Stage 1 in `SafeAgents/`); L8 and L17 rest on the
notes on the two libraries and on measurements of Stage 0.

- "(default; question X)" or "(default, to be confirmed; register Y)" ends a sentence or an item
  that states a choice for which an obvious default exists. The default holds unless the user
  objects at Checkpoint 0.
- "Amendment (approved at Checkpoint 0, 3 December 2026; register Y): …" follows a decided text. The
  decided text stands until the user approves the amendment. A default may stand at a place of use
  while the decided text carries a proposed amendment for the same point; both then cite the same
  question. Once approved, the marker reads "Amendment (approved at Checkpoint 0, date; register
  Y): …"; the amendment is then part of the decision. All amendments proposed in Stage 0 were
  approved on 3 December 2026.
- "Open (question X; register Y): …" marks a point that only the user can decide, and names the
  alternatives and the working default, if there is one.
- "Open (Stage n)" or "Open (Stage 2, trial …)" marks a requirement that the compiled sketch of
  the core does not meet yet, and names the stage or the trial definition that settles it.

X is a question of `notes/questions.md` (classes A to E), Y an entry of the register
`notes/discrepancies.md`. `notes/materials.md` gives the overview of the materials and is the place
to start. `NAMES.md` maps terms and symbols of the sources to the framework's words and Lean names;
`DECISIONS.md` holds the long form of the representation choices of Section 6.2.

### 1.6 What changed in Version 3

Version 3 (3 December 2026, after Checkpoint 1) collects the changes made since that checkpoint and
removes the contradictions that an inventory and an independent reading found in them. As in Version
2, no section, decision, L-item, task, rule or requirement has changed its number, and new items
stand at the end of their lists.

- **Axioms first, formulas later** (decision 16). In every strand the axioms are stated before any
  formula of a metric; a formula enters as a candidate or as the form that a characterisation
  selects. Stage 3 is split into Phase A (the axioms and what they imply) and Phase B (formulas and
  their consequences). Task 2.1 defines no metric formula; it is the trial of the statements of
  Phase A.
- **Domains** (decision 16). Every axiom and every characterisation names the class of models for
  which it is stated. The EMPO paper's setting is the Round domain: a class of event game forms with
  their goal and policy data, not a model type beside the core.
  The primary domain for the framework's own results is the SemiMarkov domain (rulings 82 and
  83): event game forms with real durations of any law, duration 0 included. Its part with integer
  times and durations 0 or 1 is the Tick domain (ruling 56, which had made it primary; corrected by
  ruling 82 and generalised by ruling 83 (a)). Every member of the Round domain is in the
  SemiMarkov domain (`IsRound.toSemiMarkov`); those with a time in the state are in the Tick
  domain (`IsRound.toTick'`; ruling 62: its part with synchronous rounds, coverage and durations
  1), and the copy of any member by round count is in it (`IsRound.roundCopy_isTick`) with the
  concrete metrics unchanged; for the abstract objects that is the candidate axiom
  `AxiomRoundCopy` (ruling 84). The paper's claims are checked on the Round domain.
- **Withdrawn.** A text of 3 December 2026 said that Phase A of Stage 3 needs no core and may begin
  before Stage 2 ends. It contradicted Section 1.2 (no stage before its prerequisites) and principle
  4 of Section 7.1 (trial definitions before proofs), and it led to model types beside the core,
  against principle 5. It is withdrawn: the whole of Stage 3 starts after Checkpoint 2 (Section
  7.2).
- **Libraries** (decision 17). A library `Models` holds what is model-like above the core, and each
  strand gets a library of its own, `Power`, `Steerability` and `CIRL`, with the parts `Axioms` and
  `Metrics`. In the table of Section 7.3 the module `Views/SG` is now `Models/Round`, `Goals/` is
  `Models/Goals`, and the row `Metrics/` (metrics of strands without a library) is replaced by a
  library of the same form for the strand of Stage 9, `ActiveInference`. Files move in one batch
  (task 2.18); until then existing files are cited by their present paths.
- **The goal-revelation development** is copied into the repository as the library `RevealingGoals`
  (task 3.10). The channel-capacity measure is always called `KlyubinEmpowerment` (Section 2.4).
- **Step protocol** (Section 8.7, rules 35 to 40; rule 41, no axiom is required, added by ruling
  46): specification before code, statements before proofs, one step at a time, nothing in the
  repository that does not compile, and changes of this plan as one recorded batch.
- **Corrections.** The freeze of decision 1, postponed at Checkpoint 1, is listed with Stage 3 in
  Section 7.2 and is a conditional criterion of Checkpoint 3. The criteria of Checkpoints 2 and 3
  name the tasks and questions that the changes moved. The levels of the power metrics are treated
  in the order GAC, IP, PP, TP, LP throughout Stage 3. Task 2.1 cites L4, not L2, for the test with
  holding times. Section 10 gives question B4 its reformulated title.

- **Approved, with three answers** (the user, 3 December 2026). The user approved Version 3 and
  answered questions 11 to 13 of Section 10. The libraries are folders of the one Lake library
  `SafeAgents`. The event game form stays in the core, and every other type of model goes into
  `Models/`. The choice of the representation of domains is left to the project, which makes it at
  Checkpoint 2 by the criterion stated with question 13. Following the second answer, the planned
  modules `Views/EFG`, `Views/Macro`, `Hierarchy/`, `Agents/` and `Instances/` of Section 7.3 are
  now `Models/EFG`, `Models/Macro`, `Models/Hierarchy`, `Models/Agents` and `Models/Flows`; that
  these are the modules which define types of models is this plan's reading (default). None of them
  exists yet, so no file moves for it. The last of them was named `Models/Instances` until the
  user's ruling of 3 December 2026 that a specific model is not called an instance (Section 4.7,
  "Model, example, class of models").

A marker added in Version 3: "question n of Section 10" refers to the numbered list of Section 10,
to which Version 3 adds questions 11 to 13.

- **The rulings of 3 to 10 December 2026: plan and registers** (10 December 2026). Step 1 of the
  batch that applies the specification `notes/model-design.md` (its Section 10). The user started
  the batch with the words "start with the implementation, parallelizing effectively, but very
  carefully so that we don't lock in things we might later regret" (ruling 37 of
  `notes/what-belongs-where.md`), before the questions of Section 11.3 of the specification were
  answered; what they leave open stays open in the code. The rulings 1 to 38 of that note are
  applied to this plan and to the registers in one commit (rule 40), and the rulings after them one
  by one as they came; `DECISIONS.md`, Section 5, records the rulings from 12 on (Section 9.3). In
  short:
  - a world model holds no number of a metric. A game form stores, for every move, a law of its
    waiting time; the type parameter `Rate` and the fields `disc` and `occ` go. Time is measured on
    one scale in the whole project: no model has a time unit, and a duration is any number that is
    not negative (ruling 38, which withdraws the time unit that the specification had introduced).
    Discounting is the metric's: the metric's rate rule, per unit of time and the same in all models
    of one modeller, gives a weight for each move (rulings 1, 2, 7, 20, 27 and 38; Sections 4.2, 5.1
    and 5.3; decision 11; L2, L4, L7);
  - there is no goal averaging. The modeller's record of the other players holds the two believed
    joint behaviours π_H(g_h) and π⁰_H, which read the tuple of the information states of the
    believed players; every player that is not the modeller's own is believed, AI players included;
    the aiming map is believed behaviour for each aim, under the named Assumption T (rulings 3, 4,
    12, 17, 19, 22 and 26; Sections 3.3, 4.3, 5.5, 5.6 and 5.10; decisions 3, 6, 9 and 13; L6, L11);
  - goal sets carry volumes, a measure that is not a probability; goals of the utility kind are goal
    families without a volume; the types of goals are common to the strand libraries (rulings 3, 8
    and 21; decision 10);
  - the numbers at the blind spots of a model (values at exits, inside skipped steps, inside players
    that stand for several people) are inputs of a metric's formula, held next to the metric and not
    stored in the model; their form is each candidate's (rulings 16, 30 and 31; design principle 7;
    requirement R2);
  - the belief about the present state is a separate item of the modeller's state (ruling 23; design
    principle 4; requirement R4); no common rule for ambiguity (ruling 24);
  - models of partial scope must be natively possible: question C22 and items 1 to 3 of Section 5.9
    are overtaken and designed anew at Stage 6 (rulings 11 and 13 to 16; Sections 4.6, 5.8, 5.9;
    decision 14; tasks 2.15, 6.1; R2; question 8 of Section 10);
  - continuous laws of motion enter through the pre-event kernel and an occupation kernel without a
    rate; diffusions are admitted as assumed kernels at Stage 7; partial differential equations
    enter by spatial discretisation (ruling 34; Sections 2.4, 5.1, 5.3; tasks 7.1 to 7.3 and 7.6);
  - the levels of the power metrics follow the paper's order of aggregation: goals, the humans at
    each state, time, trajectories. The other orders, in which a human's power is first aggregated
    along time and chance and only then across humans, are named, and the abstract objects have
    levels per human for them (ruling 36; Section 5.6; task 2.1 (c)).

  What the specification proposes, reads or leaves open is marked here as a default ("default;
  `notes/model-design.md`, Section 11.1, item n"), as "default, to be confirmed" or as open, never
  as decided; the three questions of its Section 11.3 are unanswered (question 14 of Section 10).
  Ruling 35 (aspiration-based rules) changes nothing in this plan (`notes/model-design.md`, Section
  7.5). The Lean files were changed in steps 2 to 9 of the batch, on 9 and 10 December 2026, before
  this step was written; `notes/model-design.md`, Section 10.4, records what each step met. The Lean
  names that this plan gives for the design (such as `StatePolicy`, `InfoPolicy`, `GoalSet`, the
  field `hold`) are those of the library after the batch. The types of the batch above the core (the
  world model, goal families and goal sets, the modeller's record, the inputs at blind spots, the
  metric's weights) are trial files in `Trial/Models/` and `Trial/Power/`; what of them moves into
  the library is settled with task 2.18. Two points that the batch met were decided by the user on
  10 December 2026. The Round domain as a predicate is not closed under the product of models as
  the trial first defined it; the product is therefore formed along a matching of the movers, the
  robot with the robot and the humans in their listed order (ruling 39; decision 16; question 15 of
  Section 10). The specification and the trial have this product since that day, with the proof
  that the product of two members is a member (`IsRound.prod`). And `GoalSpec`, `GoalPolicy`,
  `AimPolicy` and the `capability` built on them, which nothing uses any more, stay in the main
  library until task 2.18 (ruling 40; L6).

  Ruling 46 (10 December 2026), in the user's words, "we *do not* require axioms, we prove which
  candidates fulfill which axioms, which axioms require which functional forms, and which are
  incompatible": rule 41 of Section 8.7 is added; the deferred choice of axioms on who is counted
  (ruling 42; question 14 of Section 10) is withdrawn; and goals do not end at death, a dead human
  having no decisions (Section 5.6). At the user's request (10 December 2026) the normative
  parameters and choices are tracked in `notes/normative-parameters.md` (Section 3.3).

  Ruling 44 (10 December 2026): task 3.11 is added to Phase A of Stage 3, with the statements on
  when the full composition axioms hold in the limit γ_h → 1 (persistent goals; terminal goals of
  one length; trajectory goals), from a private review whose proofs were checked independently.

  Ruling 47 (11 December 2026): the sequential composition of models is not an operation of the
  composition axioms, and the serial product is rejected; the product that the user's world model
  calls for, the independent parallel evolution, is task 2.19, with the repair of the family of
  waiting-time laws (closed under races).

  Ruling 48 (11 December 2026), in the user's words, "the framework must use a fully general type of
  duration law. the current world time can easily be assumed part of the state since models are
  acyclic anyway": task 2.19 (a) is the general type of laws, a parameter of the event game form, in
  place of the repair of the family, whose closure results stay as results about one instance; (b)
  puts the world time in the state. The core change (`notes/model-design.md`, Section 2.14) was
  checked independently and entered the library on 12 December 2026, before the trials of tasks 2.2
  to 2.17: it is the core batch that the criterion of Checkpoint 2 allows, and a further change of
  the core that those trials call for is a second batch, which the checkpoint note reports.

  Ruling 49 (12 December 2026), the user's answer "yes, add the wrapper": task 2.3 also takes the
  embedding of the library's trees into event game forms (Section 5.7), so that the worlds of the
  library are models of the framework without being rewritten. Until then the embedding was
  described in Section 5.7 but held by no task.

  Ruling 123 (26 December 2026), in the user's words, "only ask me decisions that cause lock ins.
  remember, we don't settle on any candidates, just characterize them and might recommend some in
  papers": rule 37 of Section 8.7 is amended. Definitions no longer wait for the user's review; the
  main session reviews them against their sources and moves what the main theorems need from
  `Trial/` to the library. Merge batch 75 of the same day did this for the 58 main theorems: 348
  files moved, and Section 7.3 begins with the folders and layers as they are now.

---

## 2. Purpose and scope

### 2.1 Purpose

The user and collaborators work on several formal theories about AI systems that act among people.
Each theory currently has its own formal setting (Section 3.1):

1. **EMPO (empowerment-preserving AI).** Metrics of human power, defined as the capability of
   humans to attain a wide range of possible goals, aggregated across goals, people, time and
   uncertainty, and used to steer an AI system's behaviour (Heitzig and Potham 2026).
2. **Steerability.** How well an overseer can prevent unwanted actions of one robot or a fleet of
   robots, with axioms that mirror those of human power (Heitzig 2026a). Open (question C16;
   register ST-17): whether this strand also covers the note's results that link steerability to
   human power (its Theorem 1 and Propositions 10 to 13). The working default is the narrow scope
   up to Checkpoint 4: the note's definitions, which include attainment steerability S_r⁺ and the
   fleet aggregates (tasks 2.2 and 4.5), with its Propositions 2, 3, 7 and 9(a) and its
   equation (16); only the links to human power are excluded, as a later, optional task.
3. **Responsibility.** Degrees of moral responsibility of individuals and groups for undesired
   outcomes in multi-agent decision situations with risk and ambiguity (Heitzig and Hiller 2020),
   already formalised in Lean in the user's library `responsibility_theory`.
4. **Assistance games.** An AI system that helps a human whose preferences it does not know and
   learns them from behaviour (Hadfield-Menell et al. 2016; Laidlaw et al. 2025).
5. **World-model updating and hierarchies of models.** How a model of the world is refined or
   coarsened, and which statements survive such changes (model revision); and how an agent's beliefs
   inside a fixed model are updated (belief updating). Section 5.7 keeps the two apart.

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
- **aspiration-based decision rules**, under which an agent does not maximise an objective built
  from the metrics but makes the vector of expected totals of several quantities lie in a prescribed
  set, ex ante, at the state where the set is given (Dima et al. 2025).

### 2.3 The trade-off this plan manages

The framework has to be specific enough that the results we care about now can be proved without
excessive effort, and general enough that later theories fit without changing its core. This plan
manages that trade-off with four devices, explained in Section 7.1: a deliberately small core;
named extension points; trial definitions of every intended use before the core is frozen; and
end-to-end work packages that test the core one application at a time.

### 2.4 Out of scope, at least for now

- No simulation, no learning algorithms, and no numerical solvers beyond small exact examples.
- No cyclic models and no models that run for infinite time. Every model terminates (Section 5.3).
  Open (question B3; register CO-2): the worked example of the trajectory-power note is stationary,
  and two propositions of the EMPO paper contain infinite sums. The alternatives are to state such
  examples with an event cut and an error bound (the working default; requirement R11 stands), to
  add, outside the rank-based core and for fixed policies only, a certificate of uniqueness for
  stationary examples, or to admit cyclic models in the core.
- Continuous laws of motion (ruling 34). The core reads them through the laws of the whole moves,
  from which the pre-event kernel κ and an occupation kernel without a rate are derived (Section
  5.1; ruling 87); the class that is built is that of
  piecewise-deterministic Markov processes with players (task 7.3). Stochastic differential
  equations (diffusions) are admitted at Stage 7 as assumed kernels: a model posits the two kernels
  with their named properties, without constructing them, and only their construction waits until
  the Lean libraries support it (task 7.6). Partial differential equations enter by spatial
  discretisation, as models of finite dimension. No other class is built (`notes/model-design.md`,
  Section 2.13).
- **EMPO is not the information-theoretic "empowerment" of the reinforcement-learning
  literature.** That measure is a channel capacity (a maximal mutual information) between an
  agent's actions and later states. EMPO's power metrics instead measure the capability to attain
  goals, take bounded rationality into account, and aggregate across people; the EMPO paper
  discusses the difference and proves a relation between the two in a special case. Never import
  definitions from the channel-capacity literature into this library. Where the library refers to
  that measure, it is always called `KlyubinEmpowerment` (in prose: Klyubin's empowerment), never
  just `Empowerment` (the user, 3 December 2026). Exception (the user, 3 December 2026; task 3.10):
  the goal-revelation paper's Lean development, copied into this repository as the library
  `RevealingGoals`, defines that measure under its own name `empow`, and the comparison library
  `Bridges/RevealingGoals` refers to it as `KlyubinEmpowerment`. The framework's own libraries
  define nothing of the channel-capacity literature. Second exception (ruling 121, 25 December
  2026): for the axiomatic comparison of task 3.8 (h) the trial defines the measure, under the name
  `klyubinEmpowerment`, in `Trial/GoalFree/`.

---

## 3. What exists today

### 3.1 The strands and their current formal settings

All strands are discrete in time and state today. EMPO uses a stochastic game form (terminating):
finite and acyclic, with terminal states and simultaneous moves. Assistance games use stochastic
games with simultaneous moves. Steerability uses a strategic form and, for trajectory goals, a
layered sequential model for one robot. Responsibility uses finite game trees.

| Strand | Current formal setting | Main objects | What the framework must carry |
|---|---|---|---|
| EMPO (Heitzig and Potham 2026) | Stochastic game form (terminating): finite and acyclic, with terminal states, action sets that may depend on the state, and simultaneous moves; a goal-conditioned policy of the humans π_ℋ(s, g); a robot policy π_r(s) | Goal-attainment capability → individual power → present aggregate power → long-term aggregate power (LP); the robot's action value Q_r and a Boltzmann policy in Q_r, which the dynamic-consistency note (Heitzig 2026b) calls the "power-law" policy. The paper softly maximises LP; use of LP as a constraint is one possibility that it mentions, and is the user's later intention. ρ = 1 is the only value for which LP satisfies a Bellman equation (the paper's equation (7)) | Goals as sets of states, attained at the first visit; discounting inside the goal-attainment capability; aggregation of power over time |
| Trajectory-power note (Heitzig, in preparation) | General (measurable) state space; events in continuous time; humans act only at events; an information state b(x); goal-conditioned policies; an importance measure Ψ and a precision p₀ | A count kernel K with V = 1 + KV; a weight (Ψ(A)/p₀)^(1−ζ) that is forced by invariance; exact elimination of states; exact aggregation where the human cannot steer within cells (unresolvability; Section 5.4); flows and threshold events | Coarse models need more data than transition probabilities; goals are finite sequences of landing states of consecutive events (the note says "event outcomes"; default, to be confirmed; register GL-2) |
| Steerability (Heitzig 2026a) | Two settings, both without discounting. (A) A strategic form: one overseer with finitely many pure strategies; robots with fixed policies; for each robot a partition of its behaviours into cells. (B) A finite layered sequential model (all paths from a state have the same number of remaining steps), in which an overseer acts beside one robot that follows a fixed policy, all other influences being integrated out; trajectory prevention goals | (A) Attainment and prevention capabilities p(c) and q(c) of a cell c; attainment steerability S_r⁺; robot steerability S_r = −ζ′ log₂(1 + Σ_c (q(c)^(−1/ζ′) − 1)); the fleet aggregates F and F⁰. (B) The one-step prevention capability q(s, a_r); the capabilities C^g(s) of the trajectory prevention goals g ∈ G(s), with S_r(s) = −ζ′ log₂(1 + Σ_{g ∈ G(s)} (C^g(s)^(−1/ζ′) − 1)); a linear recursion R_e over trajectories, through which S_r(s) is bounded from below; the worst-path product M(s) for ζ′ → 0 | R_e has the same linear structure as the counts above; the capabilities are maxima over the overseer's choices and M(s) is a recursion with minima, so they are not linear metrics; how robots are individuated is a modelling choice |
| Responsibility (Heitzig and Hiller 2020; `responsibility_theory`) | Finite trees with decision, chance and ambiguity nodes; information sets (in the Lean library given by labels); pure strategy profiles; real values in the paper, a generic ordered field of scalars in the Lean library | Backward- and forward-looking, individual and group degrees of responsibility; resolutions of ambiguity; information models for groups | Ordered moves, information sets, ambiguity, coalitions; finite only so far |
| Assistance games (Hadfield-Menell et al. 2016; Laidlaw et al. 2025) | A two-player game in which the human's utility function u_h is hidden from the robot; for a fixed human policy, a partially observed Markov decision process (POMDP) for the robot | The robot's posterior belief about u_h; a human model π_h(s, u_h); learning guarantees | u_h as part of the human's state; robot beliefs; classes of world models |
| World-model updating | Nested models with ambiguity, described here after the latest of three unpublished drafts (Section 3.2; default; question D16): each state–action pair carries either a refinable a-priori polytope of pairs (successor distribution, expected reward), a stored finer model of the same kind, or a final polytope of such pairs that cannot be refined; a single distribution is the case of a polytope with one point. This is model revision by refinement; belief updating is the subject of Section 5.7 | A guarantee and a ceiling (lower and upper bounds), computed from the nested model by one backward induction and not stored; the bracket tightens when a model is refined, under hypotheses (consistency, non-emptiness and, for stored summaries, accumulation) | Refinement as a map between models; brackets; consistency under updates |

The trajectory-power note already contains a template for the whole framework: a continuous
micro-model, exact reductions to coarser models, and a list of what a coarse model must record.

### 3.2 Starting material

Two of the materials below are mature (Section 1.5) and win over everything else, this plan
included: the responsibility material and the EMPO paper. The others are less mature; where they
disagree, the most coherent reading is chosen and the reason is recorded (`notes/materials.md`).
Material that is not public is not in the public repository; `literature/README.md` says what is
kept where.

- **The goal-revelation paper**: Ruiz-Serra, Gavenčiak and Heitzig (2026), arXiv:2611.07247, with
  its Lean development (`RuizSerra/revealing-goals`, MIT licence); the draft of its second version
  is in private storage. Its Lean development is copied into this repository as the library
  `RevealingGoals` (task 3.10; `notes/revealing-goals.md`).
- **The EMPO paper**: Heitzig and Potham (2026), in the version designated by the user as the mature
  one; an earlier long version serves for comparison only. Its main equations are restated in
  Section 3.3.
- **The trajectory-power note** (Heitzig, in preparation). It is not public. The project holds a
  copy, so the user need not be asked for it. Whether that copy is the current version is not
  established; it counts as current unless the user says otherwise (default; question D16).
- **The steerability note** (Heitzig 2026a) and **the dynamic-consistency note** (Heitzig 2026b),
  both public working notes. The dynamic-consistency note describes itself as a sketch in which
  nothing is proved. A short paper based on the steerability note (Heitzig 2026c) is work in
  progress and unpublished.
- **The nested-model drafts** (Heitzig et al. n.d.; unpublished): three documents on nested models
  with ambiguity (nested ambiguous Markov decision processes) and their refinement. They are the
  source of the row "World-model updating" of Section 3.1. The latest one (`paper2.tex` in the
  literature folder) is taken as the current one (default; question D16).
- **The responsibility paper** (Heitzig and Hiller 2020) and the Lean library
  `responsibility_theory` (a private repository of the user, frozen since 3 December 2026; its Lean
  sources now live unchanged in this repository as the Lake library `Responsibility`, Section 8.6;
  it backs documents that cite its declarations by name, file and line). Its tree type `GTree` is
  defined in `Responsibility/Tree.lean`; well-formedness is the separate predicate `GTree.WF`, which
  is defined through the Boolean function `GTree.wfB` and has its propositional form in the lemmas
  `GTree.wf_decision_iff`, `GTree.wf_ambiguity_iff` and `GTree.wf_chance_iff`. At the time of
  writing it is pinned to Lean `v4.35.0-rc3` and a fixed Mathlib revision (see its `lean-toolchain`
  and `lake-manifest.json`). In a trial build in Stage 0, every module that its root file imports
  compiled unchanged with Lean and Mathlib `v4.36.0`, the versions of the framework and of
  GameTheory (L8). Its file `LESSONS_LEAN.md` collects lessons from that project; the ones that
  matter here are restated in Section 8. The framework should reuse as much of this code as
  possible, ideally changing only import lines and adding aliases (Section 8.6). Answered (question
  A1, 3 December 2026; register DR-2): the library's Lean sources now live in this repository,
  unchanged, as the Lake library `Responsibility`; this copy is the live one, and the original
  repository is no longer touched (Section 8.6).
- **elazarg/GameTheory** (Gershuni n.d.), a Lean 4 and Mathlib library for finite and discrete game
  theory by one author, under the Apache 2.0 licence. Stage 0 inspected it at commit `8aab006e`. It
  is on Lean `v4.36.0` and Mathlib `v4.36.0`, as is the framework, and has a release tag of that
  name. Its probability laws are Mathlib `PMF`s, with values in the extended non-negative reals ℝ≥0∞
  and possibly with countably infinite support; utilities and values are real; exact arithmetic over
  ℚ lives in a separate executable layer. No game or probability definition in it is over a generic
  ordered field, and it has no ambiguity, no time and no discounting inside kernels. Beside a static
  game form it has a sequential core, a pair of an execution protocol and an information model
  (`ExecutionProtocol`, `InformationModel`) with arbitrary state types and well-founded rather than
  bounded play, into which its game languages compile. Its public semantics still changed in
  November 2026. All its files use Lean's module system, while the responsibility library consists
  of ordinary Lean files: a file with a `module` header cannot import an ordinary file, and an
  ordinary file can import both kinds (measured in Stage 0; L17). Details and figures are in
  `notes/gametheory.md`; how the framework connects to the library is the subject of decision 8.
- **Mathlib** (mathlib Community 2020) on Lean 4 (de Moura and Ullrich 2021), in particular: Markov
  kernels (Degenne 2025); the Ionescu-Tulcea theorem and finite compositions of kernels such as
  `partialTraj` (Marion 2025); Brownian motion (Degenne et al. 2025); probability mass functions
  `PMF`; finitely supported distributions with weights in an ordered semiring
  (`Convexity.StdSimplex`; see L1 and L16); entropy and Kullback–Leibler divergence (the design
  document names `negMulLog` and `klDiv`); and Carathéodory's theorem from convex geometry, which
  Mathlib states over linearly ordered fields, in terms of affinely independent finite subsets
  (`convexHull_eq_union`); the count of at most d + 1 points in dimension d is a separate lemma
  (`AffineIndependent.card_le_finrank_succ`). Check the current names of all of these in the pinned
  Mathlib version.

### 3.3 The EMPO equations, as in the paper

The paper works with a robot r, humans h ∈ ℋ, states s ∈ 𝒮 of a finite acyclic stochastic game form
Γ with terminal states 𝒮^⊤ and action sets 𝒜_r(s), 𝒜_h(s) that may depend on the state, possible
goals g_h ∈ 𝒢_h of each human (a goal is a set of states, g_h ⊆ 𝒮, in which it counts as attained),
a goal-conditioned human policy π_ℋ(s, g) ∈ Δ(𝒜_ℋ) for goal profiles g ∈ 𝒢 = ∏_h 𝒢_h, and a robot
policy π_r(s). The robot neither knows nor forms beliefs about the humans' actual goals. The paper's
equations use per-human policies π_h(g_h) and π_{−h}, which it does not define from π_ℋ.

In the framework π_ℋ is no datum (rulings 4 and 22 of `notes/what-belongs-where.md`). The modeller
believes two joint behaviours, given directly: π_H(g_h), the joint behaviour of the believed players
(all players except the modeller's own movers, ruling 17; the humans and the other robots) given the
goal g_h of the human h; and π⁰_H, their joint behaviour that is not conditioned on any goal. Both
may be correlated: a believed joint behaviour reads the tuple of the information states of the
believed players (ruling 12; Section 5.1, design principle 1). No law relates the two (ruling 26).
The equations below are written with them, as the user ruled: π_H(g_h) in place of the paper's pair
π_h(g_h), π_{−h}, and π⁰_H in place of π_ℋ where the paths are generated (ruling 22). Averaging π_ℋ
over goals is one named way of obtaining the two, and no part of a definition. In the paper's
equation (1) the others' policy does not depend on g_h and the behaviour is a product, so the
paper's setting is the special case in which the believed behaviour is uncorrelated at the draws and
the players other than h do not react to the aim of h (`notes/model-design.md`, Sections 6.3 and
6.6).

The paper characterises the following quantities by axioms, up to the choices named at the end of
this section. The symbols below are the paper's, apart from the two believed behaviours, and must be
kept; the equation numbers are those of
the version designated by the user (Section 3.2); 1(φ) is the indicator of a proposition φ. The
abbreviations GAC, IP, PP, TP and LP are this plan's and do not occur in the paper's text.

- goal-attainment capability (abbreviated GAC) of human h for goal g_h, equation (1):
  C_h^{g_h}(s) = 1(s ∈ g_h) + 1(s ∉ g_h ∪ 𝒮^⊤) γ_h E_{s′ ∼ s, π_H(g_h), π_r} C_h^{g_h}(s′),
  where the paper writes π_h(g_h), π_{−h} for π_H(g_h), with π_{−h} the other humans' policy
  averaged over their possible goals (paper axiom (C1); the paper says "averaged" and names no
  weights). Axiom (C1) is formalised without its clause on averaging: the capability depends only on
  the probabilities of trajectories under π_r and π_H(g_h) (ruling 22 (i)). By this equation
  C_h^{g_h}(s) is a discounted probability of attaining the goal, and the goal is attained at the
  first visit to g_h;
- individual power (IP), equation (2): I_h(s) = log₂ Σ_{g_h ∈ 𝒢_h} C_h^{g_h}(s)^ζ;
- present aggregate power (PP), equation (3): P(s) = −log₂ Σ_{h ∈ ℋ} 2^(−ξ I_h(s));
- trajectory-specific aggregate power (TP): T(s_{≥t}) = −log₂ Σ_{u ≥ t} γ_r^(u−t) 2^(−η P(s_u));
- long-term aggregate power (LP), equation (4), with the paths generated by π⁰_H and π_r (the
  paper: π = (π_ℋ, π_r)):
  L(s_t) = −log₂ E_{s_{≥t} ∼ s_t, π⁰_H, π_r} ( Σ_{u ≥ t} γ_r^(u−t) 2^(−η P(s_u)) )^ρ;
- the robot's action value Q_r(s, a_r) = −log₂ E_{s′ ∼ s, a_r, π⁰_H} 2^(−L(s′)) (the paper: π_ℋ)
  and the robot policy, which the paper calls a Boltzmann policy in Q_r:
  π_r(s)(a_r) ∝ 2^(β_r Q_r(s, a_r)), or equivalently, equation (5):
  π_r(s)(a_r) ∝ ( E_{s′ ∼ s, a_r, π⁰_H} 2^(−L(s′)) )^(−β_r).
  The dynamic-consistency note calls this the "power-law" policy, and so does this plan.

For ρ = 1, and only then, LP satisfies a Bellman equation, equation (7):
−2^(−L(s)) = −2^(−η P(s)) + 1(s ∉ 𝒮^⊤) γ_r E_{s′ ∼ s, π⁰_H, π_r} ( −2^(−L(s′)) ).
The linear core of the framework uses the positive quantity 2^(−L(s)) instead (Section 5.4), which
fits the non-negativity lemma of task 1.4; the paper's form is a corollary.

The normative parameters are: γ_h ∈ (0, 1), the discount factor in the goal-attainment capability;
γ_r ∈ (0, 1), the robot's discount factor; ζ > 1, the preference for reliable goal attainment (ζ = 2
is argued to be natural); ξ > 0, aversion to power inequality between humans; η > 0, aversion to
power inequality over time; ρ > 0, aversion to uncertainty (ρ = 1 makes LP recursive); and β_r > 0,
the robot's degree of maximisation. They are tracked, with the other normative choices and with
similar parameters of welfare economics, in `notes/normative-parameters.md`, which is updated
whenever a theorem proves a form that leaves a parameter free. The paper also uses the limit
β_r = ∞ (in Proposition 9 and in the proof of Proposition 10) and gives no rule for ties. In the framework the tie rule is a
parameter of the decision rule; unless stated otherwise it is the uniform distribution on the
actions with the largest Q_r (default; question D10).

Of the goal sets 𝒢_h the paper requires that they cover all states, (G1): every state s ∈ 𝒮 lies in
at least one goal g_h ∈ 𝒢_h. This gives I_h(s) ≥ 0. The paper requires nothing else of them; the
closure under intersection (G2) that Version 1 of this plan named is not a condition of the paper.
Some of the paper's own examples use goal sets without (G1). In the framework (G1) is therefore a
predicate on goal sets that a result assumes where it needs it (for I_h ≥ 0, and for Σ_g C^ζ > 0 in
the forms without logarithms); it is not part of the goal structure.

The functional forms above rest on axioms labelled C1–C6, I1–I7, P0–P8, T1–T8 and L1–L5 (the
paper's propositions on GAC, IP, PP, TP and LP) and on choices that the axioms leave open. In this
plan these labels are written "paper axiom (C1)", "paper axiom (L4)" and so on, to keep them apart
from the plan's L-items (Section 6.2) and from the ids of the questions (such as question C1).
For GAC the paper sets the two transforms of its proposition to f^G = id and F^G = γ_h · id and
calls this a pragmatic choice. Each of the propositions on IP, PP, TP and LP leaves a scale constant
λ free, which the paper sets to 1 to obtain bits, and the signs η > 0 and ρ > 0 are choices too. The
policy is not derived from axioms: the paper says that policies which increase in Q_r can be
motivated by similar axioms.

When computing over the rational numbers, use natural-number values of ζ, ξ and η and the
exponentiated quantities 2^(I_h) = Σ C^ζ, 2^(−P) = Σ_h (2^(I_h))^(−ξ), and 2^(−L) for ρ = 1, which
need no logarithms; state the logarithmic versions over ℝ.

Decided by ruling 70 (13 December 2026): reading A, each level built on the rescaled level below,
with the factor 1/η on T as well. Formerly open (question B1; register S3-1): the user had proposed
to put the factors 1/ζ, 1/ξ and 1/(ηρ) in front of I_h, P and L. The alternatives are to adopt this
with each level built on the normalised level below (and then with the factor 1/η on T), to adopt it
as worded, or to keep the paper's scales, which have no such factors; which robot policy goes with a
normalised L is question B2. Working default, whatever the decision: the equations above stay the
paper's and its symbols keep the paper's meaning; the exact layer is stated on the quantities
without logarithms, with natural-number exponents (Σ_g C^ζ; the sum over the humans of its (−a)-th
powers; for ρ = 1 the expected discounted sum of the b-th powers of the latter; a = ξ and b = η on
the paper's scales, a = ξ/ζ and b = η/ξ on the proposed ones); and logarithms and scale factors
appear only over ℝ (`notes/normalisation.md`).

---

## 4. Glossary

The definitions below are informal. Section 5 makes them precise. Where a term from one field has a
common synonym in another field, both are given. Where a word has another meaning in one of the
sources, the entry says so and names the word that this plan uses instead; `NAMES.md` (task 0.7)
holds the full map of terms, symbols and Lean names.

### 4.1 Agents and roles

- **Analyst.** "Us": the people, and their tools, who build and study the models. The analyst's
  model is the reference model in which theorems are stated (Section 5.10).
- **AI player** (in the papers: *robot*). An artificial agent whose decision procedure is a program.
  The program is known to its designer, but may be uncertain to the analyst.
- **Non-AI player** (in the papers: *human*). A human, or possibly an animal, whose behaviour is
  described by a behaviour model rather than by a program. Whose power counts in the EMPO metrics is
  a normative choice of the evaluation: an argument of the metrics that aggregate over humans, a
  function of the state, by default the relevant humans of the modeller's record (ruling 12 of
  `notes/what-belongs-where.md`; Sections 5.10 and 7.1 of `notes/model-design.md`). Whether a player
  is a human may depend on the state, and a robot may be unsure of it (ruling 17).
- **Modeller; own movers; believed players.** A modeller is the analyst or an AI player. Each holds
  its own models, and every model is one modeller's: its world model, goal sets for the humans, the
  relevant humans and the beliefs about behaviour (rulings 9 and 25: "per modeller"). In a
  modeller's model the *own movers* are those whose policy is open, the argument of the metrics (for
  the analyst those whose policies the analyst varies, decision 13; in the Round domain the one
  robot), and the *believed players* are all other players, humans and AI players alike: a robot
  models other robots as it models humans (ruling 17). Chance and the ambiguity agent are not
  believed players. That the line runs between the own movers and all other players is a reading of
  ruling 17 (default, to be confirmed; `notes/model-design.md`, Section 0).
- **Players need not be individuals.** In a single-level model, especially a discrete one that
  serves as a coarse level, a player may stand for a larger entity, such as a household, a firm, an
  agency, a fleet of robots, or an AI system made of several components, whose internal cognition
  and decision-making is not resolved at that level. Such an entity may even combine humans and AI
  systems; the distinction between AI and non-AI players then applies to its members at a finer
  level (Section 5.1).
- **Chance.** A pseudo-agent that selects random outcomes according to given probabilities.
- **Ambiguity agent** (in the design document: *amb*). A pseudo-agent that selects among several
  possible probability distributions without any probabilities over them. This represents
  non-probabilistic ("Knightian") uncertainty. In the finite layer it is an ordinary mover with
  finitely many actions, each of which selects one distribution. Depending on the quantity being
  computed, a minimum or a maximum is taken over its choices, which gives the guarantee (lower
  bound) or the ceiling (upper bound) of a bracket (4.4); the two are not called pessimistic and
  optimistic, because for a harmful quantity the lower bound is the best case
  (default; question D15).
- **Mover.** Whoever acts in a given move: a player (AI or non-AI), chance or the ambiguity agent.
  The **owner** of an event type is the mover who acts in a move of that type. Each mover has a
  **kind** (player, chance or ambiguity agent). The views and bridges need it, because the
  responsibility library treats chance and ambiguity as kinds of node, not as agents, and
  GameTheory has no chance player and no ambiguity (default, to be confirmed; register CO-4).
  In the core the kind is a function on the movers and the owner a function on the event types,
  both in the signature of a model; any number of movers of each kind is allowed, and chance has
  a single action (L10).
- **Principal.** In assistance games, the human whose utility function an assisting AI player
  serves.
- **Overseer.** In the steerability strand, the human who tries to prevent unwanted robot actions.

### 4.2 States, events and time

- **State** x ∈ X. A complete description of the world at one instant, including whatever the
  agents remember, believe and have observed, and optionally their actual goals and the
  descriptions of their models. The design document calls these *micro-states*.
- **Start state** x₀. The state from which a view or a bridge is taken. The event game form itself
  has no start state; the extensive-form view (4.6) and every bridge theorem (4.7) take one (or an
  initial chance or ambiguity move), and properties of histories, such as recall (4.3), are stated
  "from x₀" and, where wanted, "from every state".
- **Event.** A point in time at which something discrete happens: a mover acts, or several movers
  act one after the other at the same instant. Formally, an event is a maximal run of consecutive
  moves of which the last, and no earlier one, carries waypoint flag 1 (default; question D12).
  Events occur at random times. Between events the state may change continuously (for example
  along a flow), but nobody acts. In the responsibility material an "event" is a set of outcomes;
  this plan calls that an undesired outcome set (4.4) (default; question D14).
- **Event type** e ∈ E, with an **owner** o(e) (see 4.1). It is the type of a single move; the
  name and the letter E are kept (default; question D12).
- **Holding time** τ. The waiting time from one event to the next.
- **Pre-event kernel** κ(x; dτ, de, dy). The joint probability law of the holding time, the type of
  the next event, and the state y just before that event, given the current state x. In the
  literature on piecewise-deterministic Markov processes (Davis 1984) this combines the survival
  function and the jump kernel.
- **Pre-event state** y. The state just before an event, after the continuous evolution.
- **Available actions** (the **menu**) A_e(b). What the owner of event type e may do in a move of
  type e when its information state at the pre-event state y is b. The menu is a function of the
  event type and the owner's information state, that is of the label (4.3), and not of y as such,
  so that a policy, which reads only the label, is well defined; the responsibility library and
  GameTheory tie actions to information in the same way (GameTheory also says *menu*). All movers
  share one type of actions, and the menu is part of the signature of a model (L3). Landing data
  at actions outside the menu enter no metric (default; question D3).
- **Landing kernel** L_e(y, a, dx′) (also: *post-event transition kernel*). The probability law
  of the next state x′ after a move, given the pre-event state y and the owner's action a. It
  also updates everybody's memories and observations, since these are parts of the state.
  "Landing kernel" is the design document's name and matches the Lean field `land`; "post-event"
  does not fit a move that does not end an event (default; question D12). It holds no number of a
  metric (ruling 1).
- **Move** (the design document says *micro-step*). One step of the chain: one mover acts. A move
  has an event type and three stages: the draw of the holding time, the event type and the pre-event
  state; the owner's action; the landing in the next state. In a finite model a move is recorded
  with its source state, event type, pre-event state, action and landing state (L14), and the law of
  its waiting time is attached to the whole move (Section 5.3). Several moves can happen at the same
  instant and then form a single event. A **sub-move** is a move with holding time zero and waypoint
  flag 0, as in Section 5.1. The moves of an event before its last one are sub-moves: they select,
  and the duration of the event sits on its last move, which carries flag 1 and knows the joint
  action and the landing (default; `notes/model-design.md`, Section 11.1, item 1, which follows
  ruling 20). That sub-moves take no time is a named property of a model (`InstantSubmoves`), not a
  law (default; question D12). Simultaneous decisions are modelled as moves of one event in which
  later movers cannot see the earlier movers' choices.
- **Waypoint.** A state at which progress towards goals is counted. In this framework the waypoints
  are exactly the states after events, never after sub-moves (decision 1). Each move carries a
  **waypoint flag** saying whether it ends an event; a waypoint is the landing state of a move
  whose flag is 1. The state at which a capability is evaluated is not a visit, but a goal that
  contains it counts there as attained (4.5).
- **Rank** r : X → ℕ. A natural number attached to each state. Its only law is r(x′) < r(x) for
  the state x′ after a move from x, required on transitions of non-zero weight of the
  undiscounted kernels; pre-event states need no rank. Its purpose is finiteness: every play ends
  after finitely many moves, which allows definitions by backward induction (recursion on the
  rank).
- **Terminal state.** A state from which no further move is possible. In a finite model it is a
  state at which the undiscounted pre-event kernel has no draw (L4).
- **Continuation value** (a number at a blind spot). A number (or vector, or set) that stands, at a
  terminal state, for the value of the part of the world that the model leaves out, for example what
  happens after a cut-off. It is no datum of the model: it is an input of the metric's formula at a
  blind spot of the model, which depends on the metric's parameters, computed from a finer or wider
  model of the same modeller or estimated by the modeller, possibly as a bracket, and held by the
  modeller next to the metric (ruling 16). The other blind spots are the inside of a skipped step
  and of a player that stands for several people. Where such numbers are computed from a fuller
  model, they are the metric's own quantities at the boundary states (ruling 31). Which numbers a
  metric takes there, and how it uses them, is part of each candidate metric and is to emerge from
  axioms (ruling 30; `notes/model-design.md`, Section 7.2).
- **Discount rate** ω. Continuous-time discounting multiplies a value that arrives after time t by
  e^(−ωt). A discount rate is a parameter of a metric, per unit of time, and never a datum of a
  world model (rulings 2 and 27). A metric's rate rule is the same in all models of one modeller
  (ruling 20 (ii)), and it may give each human its own rate, or a rate that depends on the state
  (ruling 27); the paper's candidate has one rate ω_h for all humans and one rate ω_r for the robot.
  Time is measured on one scale in the whole project, and no model has a time unit (ruling 38): the
  factor of a duration d is e^(−ωd), which is no separate choice, and the paper's factor γ = e^(−ω)
  is that of a round, which has the duration 1. With random holding times the discount of one move
  is the weight E[e^(−ωD)] of the law of its waiting time D (below); the *per-event discount* γ_h(x)
  = E_x[e^(−ω_h τ)] of the trajectory-power note depends on the state, and for exponentially
  distributed holding times with rate ν it is ν/(ν + ω_h). It separates from the hitting probability
  when neither the landing distributions nor the human's aiming depend on τ.
- **Law of the waiting time; duration; weight of a move.** A world model says how long things take
  and holds no number of a metric: no discount weight and no occupation mass (rulings 1 and 7). In
  the finite layer it states, for every move m = (x; e, y, a, x′), the law of the waiting time of
  the move (the field `hold`): a finite mixture of finite sequences of pieces, each a fixed duration
  d ≥ 0, a clock of a rate Λ, or a clock of rate Λ cut off before the time d with a survival
  probability s. A duration is a number that is not negative, on the one time scale of the project:
  zero for a sub-move, any real time for an event. No model has a time unit (ruling 38). The law is
  attached to the whole move, because in a coarse model an action is a partial strategy that runs
  for a while (ruling 20 (i)); real time is common to all models (ruling 20 (ii)). A metric computes
  from the law a **weight** for each move, in mathematics E[e^(−ωD)] for D with that law, and the
  machinery takes one weight per move (default; `notes/model-design.md`, Section 11.1, item 2;
  Sections 2.3 to 2.7 there). The **undiscounted pre-event kernel** R⁰, the law of the event type
  and the pre-event state, is stored as before: it is a probability kernel at non-terminal states,
  and path laws, the normalisation law, responsibility and the truncation bound need it. "Rate 0"
  becomes "the weight 1 on every move". The discounted pre-event kernel R^ω and the discounted
  occupation kernel O^ω of the sources are a metric's derived quantities, not stored (L4).
- **Terminal hazard.** A special "the model ends" event that occurs at a constant rate λ_∂. It is
  used to end models without fixing a time horizon (decision 11).
- **Path law.** The probability distribution of the whole sequence of moves, given the agents'
  policies and a resolution of ambiguity; it uses the undiscounted pre-event kernel. A **path** is
  the sequence of moves of one play, with the actions taken, and a **history** is a finite initial
  part of a path. The responsibility library's `Path` is a position in a tree, not a path in this
  sense (default; question D14).

### 4.3 Behaviour and information

- **Information map** b_i : X → B_i. What agent i can condition its behaviour on in state x: its
  observations and memory. In extensive-form game theory, the value b_i(x) labels i's information
  set; in the theory of partially observed Markov decision processes it plays the role of the
  agent's information state. The map is total: b_i has a value at every state, also where i does
  not move (the embedding of a tree gives it a dummy value there, Section 5.7). In the core one
  type of information states serves all movers (L3).
- **Label** (of a move). The pair (e, b) of the move's event type e and its owner's information
  state b at the pre-event state. The label determines the mover and the menu (4.2); it is what
  a policy reads (default; question D3).
- **Policy** (game theorists: **behavioural strategy**). A rule π_i(da | e, b) that gives, for each
  label (e, b) of a move of agent i, a distribution over the actions. A policy can thus act
  differently at different event types that the agent owns. A weighted list of actions is a policy
  (`IsPolicy`; ruling 61) if at every label it puts weight only on actions of the menu and, where
  the menu is not empty, is a probability distribution (L11) (default; question D3). A **pure
  strategy** is the special case without randomisation. A **policy profile** gives a policy to every
  agent; the policy of one agent, or of a group, can be replaced while the others stay fixed. The
  responsibility library's `Profile` is a pure profile (one action per information label), not a
  policy profile (default; question D14). Profiles are for individual policies: the modeller's own
  policy and individuals (rulings 4 and 12). The behaviour that a modeller believes of the other
  players is a **joint policy**: at an event, a law of the action given the tuple of the information
  states of the believed players, "the product of all the information states", and nothing else of
  the state (ruling 12; `InfoPolicy`); it may be correlated. The machinery of the core reads a
  **state policy**, a law of the action for each event type and pre-event state (`StatePolicy`), to
  which a profile and a joint policy lift. A state policy or a joint policy is asked to be a policy
  at the draws of the form only: weight only on the menu, and a probability at every draw that the
  form makes (`IsPolicyAtDraws`; default; `notes/model-design.md`, Section 11.1, item 3; Sections
  3.2 and 3.4 there).
- **Decision rule.** A policy together with, where the rule needs it, an update of the agent's own
  memory, on a model augmented by a memory type; the aspiration rule, for example, draws the
  action and the next memory state jointly (default; question C26). A tie rule, for example for
  infinitely strong maximisation, is a parameter of a decision rule, not of the core
  (default; question D10).
- **Closing a model.** Plugging policies into a game form, which turns it into a Markov chain. In a
  modeller's model the modeller's own movers follow the modeller's own policy, a profile that also
  covers chance and, where a metric's rule takes one, a resolution of ambiguity, and the believed
  players follow a believed joint behaviour, π_H(g_h) or π⁰_H (`closeWith`; rulings 12, 17 and 24;
  `notes/model-design.md`, Sections 3.4 and 7.4). Opening it again, i.e. letting the choices of some
  movers vary while the rest stays fixed, gives counterfactuals, which responsibility and
  steerability need. A mover is **opened** if its moves stay decisions, and **closed** if its policy
  is plugged in, so that its moves become chance moves. Responsibility takes minima and maxima over
  pure strategies of the opened movers and over resolutions, and its degrees depend on which movers
  are opened; this set is therefore an explicit input of the extensive-form view (default; question
  C5).
- **Resolution of ambiguity.** A rule for the ambiguity agent that picks one distribution at each
  ambiguity move. In the core it is a policy of the ambiguity agent on its information states; the
  extensive-form view resolves ambiguity per history, as the responsibility library does, and the
  two differ when several histories reach one state (default; question B6).
- **Rectangular ambiguity.** Ambiguity that is resolved separately at each ambiguity move, as in
  robust Markov decision processes (Iyengar 2005; Nilim and El Ghaoui 2005), as opposed to a joint
  choice over whole trajectories. Where the ambiguity moves sit decides whether this means per
  state or per state–action pair: an ambiguity move may follow a decision within one event
  (default; question B6).
- **No absent-mindedness** (the *label condition*). On no history from the start state does a
  label occur twice among the decision moves of the opened players (moves at which the menu has at
  least two actions). Nothing is asked of chance, of the ambiguity agent, of forced moves or of
  closed movers. This is the structural part of the responsibility library's well-formedness
  (`GTree.WF`) for the players that the extensive-form view opens, and it is weaker than perfect
  recall. It is a named hypothesis of the extensive-form view and of every use of the library's
  theorems, not a part of the core's well-formedness; models in which a label recurs are outside
  that view (default; question D8).
- **Perfect recall.** An agent never forgets what it knew or did. It is defined through the agent's
  own record of (label, action) pairs along the histories from a start state, in two
  strengths: at the agent's decision points (the form of the responsibility library, and
  GameTheory's `DecisionRecall`) and at all histories (GameTheory's `PerfectRecall`). The second
  implies the first, and each statement uses the weakest that suffices. **Perfect group recall**
  is the decision-point form for a group and its own record (the library's
  `GTree.PerfectGroupRecall`); a group of one member gives individual recall
  (default; question D8). The core design states the decision-point form; the form at all
  histories is not yet stated there (Open (Stage 1)). Without recall (imperfect recall), mixed
  and behavioural strategies
  need not be equivalent (Piccione and Rubinstein 1997).
- **Complete information** (at a decision node). The node's information label occurs exactly once
  in the tree of the extensive-form view: its information set is the node alone.
- **Belief.** An agent's probability distribution over states it cannot observe, given its
  information. In the finite part of this framework beliefs are exact conditional probabilities
  (decision 4).
- **Filter.** The rule by which a belief is updated after new information (the Bayes filter for
  probabilistic beliefs; a credal filter for sets of probabilities).
- **World-model updating.** An umbrella term for two things that this plan keeps apart: *belief
  updating* inside a fixed model (a filter; Stage 5) and *model revision* (refining a model, or
  adding variables and event types to it; Stage 6 and extension point A).
- **Message action.** An action whose effect is to change other agents' memories, for example to
  share information. Information sharing is always modelled by such actions (decision 9).
  Amendment (approved at Checkpoint 0, 3 December 2026; register HX-8): decision 9 is to say what a
  message action can and cannot do, in particular whether messages are costless and whether they
  are verifiable; at present neither is fixed (question C20).
- **Goal-conditioned policy.** In the sources π_h(b_h(x), g_h): how human h would act if their goal
  were g_h. In the framework the modeller believes the joint behaviour of all believed players, h
  included, given the goal g_h of h, π_H(g_h), and their joint behaviour that is not conditioned on
  any goal, π⁰_H; both are given directly, as fields of the modeller's record of the other players,
  and no law relates them (rulings 4, 22 and 26). Individual goal-conditioned policies are the
  special case of a product. In assistance games, the corresponding object is conditioned on a
  utility function u_h instead.
- **Aiming map.** In the trajectory-power note, the model of how a human who aims the next landing
  at a target chooses an action, given the human's information at the pre-event state: for each
  target and each label (event type, information state) of the human, a policy. In the framework it
  is believed behaviour: the modeller's record holds one believed joint behaviour for each *aim*
  label, "while the next target of h is A"; a state-set goal has one aim, itself, and a sequence
  goal has its cells as aims, in order. It is a field of the record and no argument of a metric
  (ruling 19). The count recursion of the note, and the capability of a sequence goal, rest on
  **Assumption T** (*one target at a time*): while A₁ is the next target of h, the believed
  behaviour does not depend on the targets that follow A₁. In the user's words it is "a very
  convenient but not perfectly realistic assumption", "justified by the extreme simplification it
  allows"; every statement that rests on it cites it by name (`notes/model-design.md`, Section 5.3).
  It replaces the *stepwise hypothesis* of earlier versions of this plan.
- **Scenario** (responsibility material). The other agents' pure choices and the resolution of
  ambiguity, together with the true node of the information set, against which a group's strategy
  is assessed. The word is reserved for this meaning; a candidate model is called a *model
  hypothesis* ϑ (default; question D14).
- **Group-information model.** In the extensive-form view, the rule that says which positions of
  the tree a group cannot tell apart. It is a parameter of the view, separate from the members'
  information maps. The default is the information set of the member who acts (the library's
  `ownerInfo`, the model of the responsibility paper); the library's `groupRecall` is the named
  alternative (default; question C7).

### 4.4 Values and metrics

- **Metric.** A function of states (or of histories) that the framework computes, such as a
  probability of reaching a goal, a count of attainable goals, an expected discounted sum, or a
  degree of responsibility.
- **Linear metric.** A metric V that solves a linear system V = c + KV, where c is a vector of
  immediate contributions and K a non-negative kernel (a matrix in the finite case). The immediate
  contribution of a move may depend on the whole move: the event type, the action (including the
  ambiguity agent's selection) and the landing state. Because every move lowers the rank, K is
  nilpotent and the system has exactly one solution, computed by backward induction (Section 5.4).
  Here K is a kernel, not the scalar field of 4.7 (default; question D13).
- **Elimination.** Removing a set of states from a linear system while keeping the values on the
  remaining states. In matrix terms this is a Schur complement. Truncating a model is a special case
  of elimination.
- **Aggregation** (Markov-chain theory: **lumping**). Merging states into cells. Two named
  conditions of the trajectory-power note make it exact, each for its own quantity and with
  weights that depend on the metric. Under **unresolvability** (the human cannot steer within a
  target cell, and landings are spread over the cell according to the importance measure) the
  averages of the value over cells, taken with that measure, are exact. Under **strong
  lumpability** (in addition, the discounted hitting function is the same at all states of a
  source cell) the value is exact at every state. "Lumpable" without a qualifier is not used.
- **Exactness theorem.** A theorem saying that a reduction of a model (elimination, aggregation,
  grouping of agents) leaves a metric unchanged.
- **Bracket.** A pair of a **guarantee** (lower bound) and a **ceiling** (upper bound) for one
  named quantity whose value depends on choices the model leaves unresolved, computed for given
  continuation values. The two ends are the minimum and the maximum over the unresolved choices,
  and the two operations are named by what they do; for a value operator the definition lists
  which choices are resolved by a maximum and which by a minimum. No attitude is attached to the
  ends: for the likelihood of an undesired outcome the lower end is the best case
  (default; question D15).
- **Guaranteed, worst-case and minimax likelihood** (responsibility paper: γ, λ, μ; in the library
  `gamma`, `lam`, `mu`). For a group at a node: the minimum of the likelihood of the undesired
  outcome set over the group's strategies and the scenarios; its maximum over the scenarios for a
  given strategy; and the smallest worst-case likelihood over the group's strategies.
  "Guaranteed" means a minimum here too, but the guaranteed and the minimax likelihood are not
  the two ends of one bracket (default; question D15).
- **Undesired outcome set** ε. In the responsibility strand, the set of outcomes whose occurrence
  is assessed. The responsibility paper and the library call it an *event*
  (`Responsibility.Event`); this plan does not, because "event" means something else here (4.2).
  Its **likelihood** is its probability given a node, a strategy and a scenario
  (default; question D14).
- **Goal-attainment capability, individual power, present, trajectory-specific and long-term
  aggregate power** (GAC, IP, PP, TP, LP). The EMPO metrics of Section 3.3. The abbreviations are
  names of this framework; the paper's text uses the symbols C_h^{g_h}, I_h, P, T and L.
- **Power-law policy.** The robot policy of the EMPO paper, which the paper calls a Boltzmann
  policy in the robot's action value Q_r (Section 3.3); "power-law policy" is the
  dynamic-consistency note's name for it, and this plan uses that name.
- **Count-level quantity.** A quantity of the EMPO chain taken without logarithms: the sum
  Σ_{g_h} C_h^{g_h}(s)^ζ over a human's goals, and the quantities built from it by powers, sums
  over the humans and discounted sums over time. The exact layer over the generic field is stated
  on these, with natural-number exponents; logarithms and scale factors occur only in the layer
  over ℝ. Open (question B1; register S3-1): whether the logarithmic scales over ℝ stay the
  paper's or get the proposed factors 1/ζ, 1/ξ and 1/(ηρ). Working default: the count-level
  quantities do not depend on the answer, and until it is given the paper's symbols keep the
  paper's meaning.
- **Trajectory count** V_h (in the trajectory-power note: V). The number of trajectory goals that
  human h can attain, each counted with the ζ-th power of its capability and with its volume. It
  is defined by a count kernel and solves a linear system (Section 5.5). It is not the paper's
  individual power I_h, which is defined for any goal set; the two agree in a special case
  (Section 5.6). The symbol V_h replaces X_h, which clashes with the state space X
  (default; question D13).
- **Importance measure** Ψ and **precision** p₀. Inputs of the trajectory-power note. Ψ is a finite
  measure on the states of a world model and a datum of it; it need not sum to one and in general
  does not, the counting measure being an example (ruling 12). Every model of every modeller has its
  own Ψ, in a discrete model a vector of weights, and no type asks the weights of two models to
  agree (ruling 25). Ψ measures how much "goal volume" a coarse goal occupies in the space of
  fine-grained goals; it is *not* a prior or a belief about anyone's actual goal. p₀ is a reference
  precision, a parameter of a trajectory goal set, and is stored with the goal set (ruling 25). The
  relative mass w(A) = Ψ(A)/p₀ of a target set A is therefore formed where a goal set is given and
  is not stored in a world model; it is the volume of the goal "reach A", and a goal of volume μ and
  capability C enters a count or individual power as μ^(1−ζ) C^ζ, so that A enters with the weight
  (Ψ(A)/p₀)^(1−ζ) (Section 5.5). In the note p₀ is also a law on every landing distribution: the
  probability of landing in a target set A is at most w(A) (the note's Assumption A; in this
  framework a named predicate). Result (task 2.1 (a), 3 December 2026): the trial had
  `PowerData.stateWeight` and has `EventGameForm.LandingBound` (`Trial/Power/Data.lean`); the batch
  removed the first with `PowerData`, since the weight is Ψ/p₀ (`notes/model-design.md`, Section
  4.2).
- **Goal volume** (formerly *goal weight*). The weight with which a goal enters the integral over
  goals in individual power and in counts. It is a measure on the goals of a human that is not a
  probability (ruling 3); state-set goals and trajectory goals carry one, goals of the utility kind
  do not (ruling 21). In the Round domain every goal has the volume 1 (ruling 12). There is no goal
  averaging and no goal-averaging measure (rulings 3 and 4): the behaviour of the other players is
  believed directly, given a goal or not (Section 4.3, "Goal-conditioned policy").
- **Prevention capability** q(c), q(s, a_r). In the steerability strand the letter q names two
  objects. q(c) is the capability for a behaviour cell c in the strategic-form setting: the
  largest probability, over the overseer's strategies, that the robot's behaviour lies outside c.
  q(s, a_r) is the one-step capability in the sequential setting: the largest probability, over
  the overseer's actions in state s, that the robot does not take action a_r in the next step.
- **Trajectory-goal capability** C^g(s). The capability of a fully rational overseer for the
  trajectory prevention goal g (4.5) from state s. G(s) is the set of these goals at s and |G(s)|
  their number; the **goal sums** are N_e(s) = Σ_{g ∈ G(s)} C^g(s)^e for an exponent e ≠ 0 (the
  note's e, not an event type). The steerability S_r(s) is a function of N_e(s) and |G(s)|; the
  prevention recursion R_e only bounds it from below (Section 5.7).
- **Behaviour** and **behaviour cell** (steerability note). A behaviour of a robot is a single
  action, an action trajectory or a final internal state. A behaviour cell, or *action cell*, is a
  block of a partition of a robot's behaviours and stands for one robot action or one type of
  behaviour. "Cell" without a qualifier means a block of a partition of the states (see
  "Aggregation").
- **Fleet aggregate.** An aggregate of the steerabilities of several robots. The steerability note
  has more than one; this plan takes its F as the default and names F⁰ as a variant
  (default; question C14).
- **Expected free energy** (EFE). In active inference, a score for a policy that adds a *risk* term
  (how far predicted outcomes are from preferred outcomes, measured by a Kullback–Leibler
  divergence) and an *ambiguity* term (the expected entropy of observations given hidden states).
- **Sophisticated inference.** A recursive version of expected free energy evaluated on sequences
  of beliefs rather than states (Friston et al. 2021).
- **Aspiration set.** A non-empty convex set (in the aspiration paper: a convex polytope) of target
  values for the expected totals of several metrics (the paper says *evaluation metrics*). An
  aspiration-based policy makes the vector of expected totals lie in this set, at the state where
  the aspiration is given; it does not maximise an objective built from the metrics. The paper's
  rule carries aspirations for states and for state–action pairs (**state-aspirations** and
  **action-aspirations**).
- **Feasibility set** 𝒱(x). The set of expected-total vectors that some policy can achieve from x.
  The **feasible set of a state–action pair** (in the aspiration paper: 𝒬(s, a)) is the set of
  those that some policy can achieve when the action is taken first.
- **Self-supporting family.** A family of sets of expected-total vectors, one per state (and per
  state–action pair), that satisfies the two inclusions of the set-valued recursion (the
  aspiration paper's conditions (6) and (7)). Such a family lies inside the feasibility sets, and
  aspirations can be propagated inside it (Section 5.11).
- **Reference hull.** The convex hull of the values, at a state, of a finite reference family of
  Markov policies, the same at all states. The aspiration paper says *reference simplex* and
  assumes full dimension; the framework allows families of any finite size, whose hulls can be
  degenerate (Section 5.11).

### 4.5 Goals

- **Goal label.** A name for a goal. The set of labels 𝒢_h of human h is fixed before the state
  space is defined (decision 10). The rule concerns stored labels (actual goals), so no
  exemption is needed: the trajectory count is defined without labels, and the type of all
  finite sequences of states occurs only as an index type inside the agreement theorem
  (default; question B5).
- **Meaning map.** A map that gives each goal label its meaning: a set of states (a reach goal)
  or a finite sequence of cells to be passed at successive waypoints (a trajectory goal), and, in
  general, a set of finite history prefixes. Every meaning is attained at the first hit: at the
  first waypoint in the set of states, or as soon as the history has a prefix in the set. A set
  of complete histories is not a meaning, because it does not fix the time of attainment. The
  core design has the first two kinds, each with its capability (L6); meanings given by sets of
  history prefixes are not yet in it (Open (Stage 2, trial of task 2.2)).
- **Reach goal** (reach set). A goal "reach some state in the set A", attained at the first visit
  of A. At the start state the rule is the indicator 1(s ∈ g_h) of equation (1): if the start state
  lies in A, the GAC there is 1. Separately from this, only waypoints count as visits later on: a
  landing after a sub-move does not (decision 1; L6). This is the goal of the EMPO paper. Reach
  goals and trajectory goals are both supported from the start.
- **Trajectory goal** (waypoint-sequence goal). A goal whose meaning is a finite sequence of
  waypoints (in general of cells, a waypoint being the case of a one-point cell). In the
  trajectory-power note the trajectory goals at a state are all finite
  sequences of landing states of the next consecutive events, the empty sequence included;
  "visited in order" with gaps in between is not what the note means (default; question B5). The
  short steerability paper (Heitzig 2026c) says "trajectory goal" for a trajectory prevention
  goal; this plan does not.
- **Prevention goal.** In the steerability strand, a goal of the overseer that the robot avoids
  certain behaviour. For a behaviour cell c (4.4) it is the event that the robot's behaviour lies
  outside c. A **trajectory prevention goal** (the steerability note's name) is a finite sequence
  (c¹, …, cᵏ) of action cells, possibly empty; it is attained if the robot's action at step j,
  counted from the next state, lies outside cʲ for every j ≤ k. It does not mean "prevent this
  sequence from occurring". In the note every cell is a single action (default; question D18).
- **Cylinder set.** The set of all histories that begin with (or contain at given positions) a
  given finite pattern. Trajectory goals and trajectory prevention goals are cylinder sets of
  histories; a prevention goal constrains the robot's actions, so histories record the actions
  taken. A reach goal is a finite union of cylinder sets, not a cylinder set.
- **Actual goal** g_h(x). The goal that human h really has in state x, stored as an optional part of
  the state (decision 6). EMPO does not need it; assistance games and goals about goals do.
- **Goal about goals.** A goal whose meaning refers to someone's actual goal, for example "reach a
  state in which person h′ has adopted goal g′".

### 4.6 Models and hierarchies

- **Single-level model.** One event game form (Section 5.1). There are two kinds: **finite**
  models (kernels with finite support and a rank, so that every play is finite, while the state
  type need not be finite; computations over a generic ordered field) and **measurable** models
  (general state spaces, real numbers, Mathlib's Markov kernels).
- **View.** A construction inside the library that maps a model to another representation
  (Section 5.8): the extensive-form view, the macro view and the AI player's view. Views lie above
  the core and are rooted (L16). A view is not
  a bridge theorem (4.7).
- **Extensive-form view** (tree view; the construction is the **unfolding**). The view that maps a
  finite model to a tree of the responsibility library. It takes a start state and the set of
  opened movers (4.3), assumes the label condition (4.3), and follows the library's recorded
  conventions: it lists successors of positive weight only and creates no node with a single
  successor (default; question D7).
- **Layered model.** A model in which all paths from a state have the same number of remaining
  steps: the rank falls by one per round, and a state is terminal exactly when its rank is 0. The
  sequential model of the steerability note is layered, and its robot still acts in terminal
  states. Layering is therefore a hypothesis of the statements on trajectory prevention goals,
  and the embedding shifts the horizon by one (default; question C13).
- **Hierarchical model** (a modeller's family of models). The models that one modeller holds
  (Section 4.1, "Modeller"): models of partial scope, each a summary of a part of reality, described
  by the part that it covers and by how coarsely it describes that part (ruling 13). Two models may
  overlap only in parts, and neither need contain the other; an almost global but coarse model
  beside ever finer and narrower ones is the main case (ruling 11). The types put no constraint
  between two models of one modeller; *consistent* and *contained* are named special cases (ruling
  15). Models are connected by links (the correspondence of states, the hand-overs at exits, the
  entry laws; ruling 24), which are designed at Stage 6. The global levels with total maps of
  Section 5.9 do not meet rulings 11 and 16 and are designed anew at Stage 6.
- **Coarse-graining map** (state map). A map from the states of a finer model to the states of a
  coarser one. Between models of partial scope it is partial: it is defined on the part of reality
  that both describe (rulings 11, 13 and 15).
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
  (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`), not just for ℚ or ℝ. In Lean, `K` always
  names this field, as in the responsibility library, and kernels get descriptive names. In text
  the letter K also names the kernel of a linear system (4.4); where both occur, the field is
  written 𝕂 (default; question D13).
- **Transfer lemma** (in `responsibility_theory`: cast lemma). A lemma saying that a value commutes
  with field embeddings, so that a result computed over ℚ holds over every ordered field. The
  framework proves its own transfer lemmas in `Core/`, after the library's scheme (a strictly
  monotone ring homomorphism between ordered fields; the cast from ℚ). The library's cast lemmas
  concern its trees and responsibility functions and are imported only by the responsibility
  part; `Core/` does not import the library (default; question D5).
- **Core.** The few modules that every other module imports (Section 5.1 to 5.4). Changes to the
  core are expensive, because everything downstream must be rebuilt and possibly rewritten.
- **Extension point.** A place in the design where new theories attach without changing the core
  (Section 5.11).
- **Trial definition.** A definition written early only to test whether the core can express an
  intended use. Trial definitions live in a separate folder, a Lake library of its own (`Trial`),
  which the default build does not compile and the main library must not import; a source check
  enforces the latter (task 0.6). In that folder, unfinished proofs (`sorry`) are allowed. A file
  moves from there to the library when a main theorem needs it (ruling 123); what stays there is
  other versions, links, verdicts, counterexamples and examples.
- **Checkpoint** (or gate). The end of a stage, with written criteria that must hold before the next
  stage starts (Section 7), and a short checkpoint note (Section 9.2).
- **Freeze.** After a checkpoint, the decisions it covers are not changed any more without the
  procedure of Section 9.3.
- **Encoding overhead.** Code that exists only to translate a mathematical idea into the library's
  representation. A lot of it is a sign that the representation is wrong.
- **Bridge theorem.** A theorem that connects this library to another formalisation whose code
  cannot be reused directly (for example elazarg/GameTheory, whose scalars differ from ours),
  instead of re-implementing it. Code that can be reused directly, such as that of
  `responsibility_theory`, is reused rather than bridged (Section 8.6). Bridge theorems to
  GameTheory live in a separate bridge library outside the default build, and the main library
  does not import GameTheory; such a bridge holds for real scalars, the weight 1 on every move
  (formerly "discount rate 0"), a fixed start state, resolved ambiguity and a profile of individual
  policies, so that a model closed with a correlated joint policy has no image there (decision 8;
  L16), and its target is GameTheory's `FOSG.Game`
  (question A2, answered). The design document says "view" where this plan says "bridge"; in this
  plan a view is a construction inside the library (4.6).
- **Ordinary file** and **module file.** A Lean file with a `module` header (a module file) cannot
  import an ordinary file, while an ordinary file can import both kinds. The responsibility
  library consists of ordinary files and GameTheory of module files. All framework files are
  ordinary files (default; question D4).
- **Abstract object** (decision 16). A level of a metric as a function of models, without a formula.
  Axioms are predicates on abstract objects.
- **Candidate** (decision 16). A formula for a metric that no characterisation has selected. It is a
  row of a *verdict matrix*, which records for each candidate and each axiom whether the candidate
  satisfies the axiom, with the Lean statement that shows it.
- **Domain** (decision 16). A class of models, each taken with the data that the metric reads (for
  the power metrics: pairs of a world model and a modeller's record of the other players, with the
  goal sets and the believed behaviour; `notes/model-design.md`, Section 4.2), for which axioms and
  theorems are stated. The term is that of social choice theory, where an axiom may be stated, for
  example, for profiles of linear orders only. An axiom that applies an operation to a model
  presupposes that the operation does not lead out of the domain; whether it does is a statement to
  be proved. The Round domain is the EMPO paper's setting under its coverage condition (G1): finite
  acyclic event game forms with synchronous rounds of equal length, one robot and a state that
  everyone observes at the start of each round, with goal sets that cover the states. No discount
  factor belongs to a domain of the power strand (the user's ruling, 3 December 2026): a discount
  factor is a parameter that may or may not occur in a power metric, and it is neither a datum of a
  model nor a parameter of the domain. "Of equal length" says that every round takes the same time
  and counts alike. The models carry durations, as every world model does (rulings 1 and 20): the
  move that ends a round has the duration 1, and the moves before it take no time (ruling 38;
  `notes/model-design.md`, Section 2.11). Found in step 8 of the batch: the product of two models of
  the Round domain, as first defined, need not satisfy the predicate that describes the domain. The
  user's repair (ruling 39, 10 December 2026): the product is formed along a matching of the movers,
  the robot with the robot and the humans in their listed order (decision 16;
  `notes/model-design.md`, Section 11.1, item 21). For this product the trial proves that the
  product of two members is a member (`IsRound.prod`). The set on
  which a function is defined is not called its domain in this plan.
- **Strand library** (decision 17). The library of one strand, with its parts `Axioms` and
  `Metrics`: `Power`, `Steerability` and `CIRL` now, and one for the strand of a later stage when
  that stage begins (Section 7.3 names `ActiveInference` for Stage 9). `Responsibility` is the
  reused library of the responsibility strand (Section 8.6).
- **Model library** (decision 17). The library `Models`: every type of model other than the event
  game form, with the constructions that relate it to the event game form (special cases, classes of
  models and views), hierarchies of models, and the model-like data that metrics read (goal families
  and goal sets, the modeller's record of the other players with its believed behaviour, the
  memories and model codes of AI players, domains, operations on models).
  The event game form itself belongs to the core.
- **Model, example, class of models** (the user's ruling, 3 December 2026). A specific model is
  called a model, or an example where it serves as one; a set of models is called a class of models,
  or a domain (above) where axioms are stated for it. The word "instance" is used for neither. It is
  kept for a case of a general scheme (an instance of the recursion on the rank, of the linear
  system or of a lemma) and for the instances of Lean's type classes. The planned module of the
  flows with hazard and threshold events is accordingly `Models/Flows`, not `Models/Instances`
  (Section 7.3).

---

## 5. The mathematical design

This section describes what is to be formalised. Sections 5.1 to 5.4 form the *core*: the
single-level model, behaviour, time, and the recursion on the rank with the linear machinery that
every linear metric uses. Sections 5.5 to 5.8 describe how the strands sit on top of the core.
Sections 5.9 to 5.11 describe hierarchies of models, the separation between the analyst's model and
the agents' models, and the extension points. Sections 5.9 and 5.10 are provisional (decision 14).

### 5.1 The single-level model: the event game form

A single-level model is an *event-driven stochastic game form*, called an **event game form** for
short:

𝔊 = (N, X, E, o, κ, (A_e)_{e∈E}, (L_e)_{e∈E}, (b_i)_{i∈N}, wp, r).

Its components are:

- **N = H ∪ R ∪ {chance, ambiguity agent}**: the *movers*: the non-AI players H (humans), the AI
  players R (robots), chance, and the ambiguity agent. There may be several AI players, and the
  core also allows several chance movers and several ambiguity agents (L10). Each mover has a
  *kind*: player, chance or ambiguity agent. The views and bridges need the kind, because
  the responsibility library treats chance and ambiguity as kinds of node, not as agents, and
  GameTheory has no chance player and no ambiguity (default, to be confirmed; register CO-4).
  Which movers are the modeller's own, and which players are humans whose power counts, is said by
  the modeller's record of the other players and by the arguments of the metrics, not by the laws of
  the model (rulings 12 and 17; Section 4.1, "Modeller").
- **X**: the states. In the finite layer X may be any type: finiteness lies in the kernels, which
  have finite support, and in the rank. No definition or theorem needs an enumeration of X; only
  the checkers that test a law at every state do, while evaluation and the views run through the
  states reachable from a start state (choices L2, L13 and L15 in Section 6.2)
  (default; question D6). In the measurable
  layer X is a measurable space. A state may contain, among other things: clocks or ages where
  they are needed; continuously evolving variables Z; the mental states m_h of non-AI players
  (beliefs, memory, observations, and optionally the actual goal g_h(x) ∈ 𝒢_h or, in assistance
  games, the actual utility function u_h(x)); the memories m_r of AI players (and in Section 5.10
  also their sensors, actuators and model codes); actions chosen at an event and held until the
  next event ("held controls"); and static model parameters ϑ about which some agent is
  uncertain. In the Lean core these components are *not* fixed fields of a record. X is an opaque
  type, and each component is read through a function out of X (decision L2 in Section 6.2). This
  is what allows optional components without changing the core.
- **E and o : E → N**: the event types and their owners. An event type is the type of one *move*
  (defined below), and its owner is the one mover who acts in a move of that type.
- **κ(x; dτ, de, dy)**: the pre-event kernel (Section 4.2). Examples: hazard and threshold events
  along a deterministic flow (piecewise-deterministic Markov processes, Davis 1984); diffusions dZ =
  b(Z) dt + Σ(Z) dW with state-dependent event intensities λ_e(Z) and forced events when Z leaves a
  domain D; Cox processes, in which an event intensity is itself a component of Z. In the measurable
  layer the core reads the laws of motion through κ and the *occupation kernel* O(x; ds, dz), the
  expected time that the state spends in each region at each time after x before the next event, and
  through nothing else (ruling 34 (1)). *Read with ruling 87 (14 December 2026): as on the finite
  layer, the law of a wait belongs to the whole move (ruling 20), and may depend on the action and
  the landing; κ and O are derived from the move laws, and describe the motion fully only for the
  finest models, where the wait is fixed before the action.* O holds no rate: a metric with the
  rate ω reads O_ω(x; dz) =
  ∫ e^(−ωs) O(x; ds, dz), and only quantities that accumulate between events need it. The state
  spaces are standard Borel, because conditional laws are needed, and the two kernels satisfy named
  properties: measurability, agreement of the two, time consistency, no accumulation of events
  (their form is proposed; `notes/model-design.md`, Section 2.13). The class that is built is that
  of the piecewise-deterministic Markov processes with players (ruling 34 (2); task 7.3). Diffusions
  are admitted as assumed kernels, which posit κ and O with the named properties without
  constructing them (ruling 34 (3); task 7.6), and partial differential equations enter by spatial
  discretisation (ruling 34 (4)). The finite layer does not store κ. It stores the undiscounted law
  of (e, y) and, for every move, the law of its waiting time (Section 5.3); no discount weight and
  no occupation kernel (rulings 1 and 7).
- **A_e(b)**: the *menu*, that is the actions available to the owner of e in a move of type e
  when the owner's information state is b = b_{o(e)}(y), where y is the pre-event state.
  Availability is thus a function of the event type and of the owner's information, not of the
  pre-event state as such. The responsibility library and GameTheory tie actions to information
  in the same way, and a policy, which reads only information, would not be well defined
  otherwise (default; question D3). A state component can therefore restrict the menu only
  through the owner's information state; commitments (Section 5.6) are such components. Chance
  has a single action. The ambiguity agent is an ordinary mover with finitely many actions, each
  of which selects one distribution: its action a selects the landing distribution L_e(y, a, ·).
  The immediate contribution of a move to a metric may depend on this selection, as on the whole
  move (Section 5.4).
- **L_e(y, a, dx′)**: the *landing kernel*: the law of the next state x′ after a move of type e,
  given the pre-event state y and the owner's action a (default; question D12). Only its values
  at actions of the menu are used: landing data at other actions enter no metric
  (default; question D3). Nobody acts between events. A control that is chosen at an event and
  held until the next one is a component of the state.
- **b_i : X → B_i**: the information maps, one per mover, each defined at every state (also where
  the mover does not act). In Lean one type of information states serves all movers (L3). Policies
  are kernels π_i(da | e, b): a policy reads the *label* of a move, that is its event type e and the
  owner's information state b = b_i(y) at the pre-event state y, and it is supported on the menu
  A_e(b) (default; question D3). So behaviour depends on the state only through information, and a
  mover can act differently at different event types that it owns. History dependence comes from
  memory stored in X. Agents who do not observe Z carry a filter of it (for example a belief) in
  their mental state.
- **wp(e, y) ∈ {0, 1}**: the waypoint flag of a move of type e from pre-event state y. An *event*
  is a maximal run of consecutive moves of which the last, and no earlier one, has wp = 1; the
  landing state of that last move is a waypoint. Moves with holding time zero and wp = 0 are the
  *sub-moves* of one event. The moves of an event before its last one are sub-moves, and the
  duration of the event sits on its last move (in a synchronous round the move that ends the round
  has the duration 1, and the moves before it take no time): the sub-moves select, the last move
  knows the joint action and where the event lands (default; `notes/model-design.md`, Section 11.1,
  item 1, which follows ruling 20; question D12). Before the batch the code put the discount factor
  of an event on its first draw.
  Open (question C6; register ST-16): which moves of an embedded tree carry wp = 1 is decided by
  no source; the flag belongs to moves, not to nodes. Working default: the moves that land in an
  outcome node, so that a whole embedded tree is one event (Section 5.7).
- **r : X → ℕ**: the rank. Its only law is r(x′) < r(x) for the state x′ after a move from x,
  required on transitions of non-zero weight of the undiscounted kernels; pre-event states need
  no rank. The purpose of the rank is finiteness. States without further moves are terminal. The
  values that a metric needs there are inputs of its formula at the blind spots of the model, not
  data of the model (ruling 16; Section 5.3).

**The chain of a model.** A play is a chain of *moves*, in each of which one mover acts. The n-th
move starts in a state x_n and has three stages:

- the draw: (τ_n, e_n, y_n) ∼ κ(x_n; ·), a holding time, an event type and a pre-event state;
- the action: a_n ∼ π_{o(e_n)}(· | e_n, b_{o(e_n)}(y_n)), chosen by the owner of e_n on its
  information at the pre-event state;
- the landing: x_{n+1} ∼ L_{e_n}(y_n, a_n, ·).

The time at which x_n is reached is T_n = Σ_{k<n} τ_k. A path consists of the tuples
(x_n, τ_n, e_n, y_n, a_n) of its moves. Histories, the finite initial parts of paths, thus record
the actions taken, so that goals and immediate contributions can refer to them (Sections 5.2, 5.4
and 5.5). In the finite layer a move is recorded as (x_n, e_n, y_n, a_n, x_{n+1}), and the law of
its waiting time is attached to the whole move (Section 5.3).

The tuple has no start state. Views and bridges are rooted: each takes a start state x₀ (or an
initial chance or ambiguity move), and properties of histories, such as recall (Section 5.2), are
stated "from x₀" and, where wanted, "from every state".

**Laws.** The laws of a model are separate predicates on these data, not parts of their types
(choice L7 in Section 6.2). A state is terminal if the undiscounted law of (e, y) lists no draw
there (the kernels are given as lists; see below). A finite model is *well formed* if: the weights
of the undiscounted law of (e, y) are non-negative; that law has total mass one at every state that
is not terminal; the law of the waiting time of every move is well formed, a probability over
sequences of well-formed pieces (Section 5.3); at every draw of non-zero weight the menu is not
empty and lists no action twice, chance has exactly one action, and the landing kernel is a
probability distribution at every action of the menu; and the rank law holds. A law about
transitions is required only of transitions of non-zero weight. In the finite layer the kernels are
given as finite lists of weighted points, and their meaning is the finitely supported measure that
such a list denotes (choice L1 in Section 6.2): the theory is stated for these measures, while the
laws are checked on the listed points. A profile is a policy profile (`Profile.IsPolicy`) if at
every label it puts weight only on actions of the menu and, where the menu is not empty, is a
probability distribution; a state policy or a believed joint policy is asked this at the draws of
the form only (Section 4.3, "Policy"). The label condition and recall (Section 5.2) are not laws of
the model: they are named properties, which the extensive-form view and single theorems take as
hypotheses. The same holds for the property that the sub-moves of an event take no time
(`InstantSubmoves`).

Open (question B4; register DR-7), reformulated at Checkpoint 1 (the user, 3 December 2026):
every single-level model contains all of its level's players (decision 14), so the question is
only which events enter the event sequence of a trajectory goal. No per-human parameter is
introduced: trajectory goals were introduced to remove a parameter (the goal set), and no other
may take its place. Which events enter is to be derived from axioms on the count (task 3.8); one
candidate axiom is recursive computability, which the user expects to force that every event
along a trajectory enters. Both possibilities (every event; a subset derived from the model) stay
open until then.

**Players need not be individuals.** In a single-level model, and especially in a discrete one that
serves as a coarse level of a hierarchy, a player in H or R may stand for a larger entity (a
household, a firm, an agency, a fleet of robots, an AI system made of several components) whose
internal cognition and decision-making is not resolved at that level. Its information map, memory
and behaviour model then describe the entity as a whole; they are modelling choices for that level.
This has several consequences:

- In a hierarchy, the actor maps (Section 5.9) say which finer players make up the entity. The
  entity's behaviour at the coarse level should be realisable by its members at the finer level. In
  the analyst's finest model the members act on their own information and the message actions
  available to them (reading (u)); a coarse model, and a robot's finest model, may also give the
  entity a joint behaviour that pools the members' information (reading (j)), since such a model
  need not resolve their communication (ruling 68). Where the analyst's finest model does not
  realise the entity's behaviour, the coarse model can overstate what the entity can do, and only
  one-sided bounds hold.
- An entity may combine humans and AI systems. The distinction between AI and non-AI players
  (Section 5.10) then applies to its members at a finer level; at the coarse level, the entity's
  behaviour is described by a behaviour model.
- The EMPO metrics aggregate the power of individuals (paper axiom (P0), individualism; the
  paper mentions collective power of groups only as an alternative). For a coarse player that stands
  for several humans a metric therefore needs its members' additive power quantities, for example
  the "powerlessness mass" Σ_{h∈G} 2^(−ξ I_h) for present aggregate power, never a pooled capability
  of the group (Section 5.4). These numbers are no data of the model: they are inputs of the
  metric's formula at a blind spot of the model, computed from a finer model of the same modeller or
  estimated by it, possibly as a bracket, and held by the modeller next to the metric (ruling 16).
- If an entity's behaviour is modelled as goal-conditioned, its goal labels are the entity's goals,
  not its members' goals.
- Responsibility at that level is the responsibility of the entity as one player. How it relates to
  its members' responsibility is a question for a finer level, where the group degrees, coalition
  strategies and group information models of `responsibility_theory` apply. The library holds the
  candidate theorems for this comparison: merging two members of a group into one agent leaves
  five of its measures unchanged, among them variants 0 and 1 of Heitzig and Hiller; for three
  others, among them the library's main measure, only a bound is to be expected, namely that
  merging never raises the group's degree (proved there over every ordered field; task 6.6).
- For steerability, whether a fleet of robots is one player or several is likewise a modelling
  choice (Section 5.7).

Because the rank bounds the number of moves, the path law under a policy profile and a resolution
of ambiguity is a *finite* composition of kernels. The likelihood of a set of outcomes under a
fixed profile and resolution, and every linear metric, is then a backward induction on r; so is
every other instance of the recursion on the rank over the stages of a move (Section 5.4). Not
every metric is of this kind: where information sets are not trivial, the optima in the
responsibility measures range over information-consistent profiles of the whole tree
(Section 5.4). Continuous time enters only through κ and the occupation kernel O, which has no
rate (ruling 34 (1)), derived from the laws of the whole moves (ruling 87). The core therefore
needs no theory of continuous-time stochastic processes; only
the construction of κ and O from a stochastic differential equation would, and until the libraries
support it such models are admitted as assumed kernels (ruling 34 (3)).

**Design principles** (from the design document; keep them in mind for every definition):

1. One mover per move. Simultaneity is hidden information inside one event. The default of earlier
   versions, that a correlated joint choice needs a chance sub-move that draws a recommendation for
   each mover, is overtaken (rulings 4, 12 and 18; ruling 33): a believed joint policy may be
   correlated, since a coarse model may not resolve how the players correlate, and it reads the
   tuple of the information states of those who select (`notes/model-design.md`, Section 3.3). It is
   written move by move: each later mover draws from its law given the tuple, in which the earlier
   selections of the event are recorded. For this a mover's information state records its own
   sub-move of the current event, which only the later factors of the joint law read, never the
   mover's own choice (confirmed by the user, ruling 43 of 10 December 2026, on question 3 of
   `notes/model-design.md`, Section 11.3; the alternative was one joint draw per round by a mover
   that stands for the group). Only in
   the analyst's finest model must the selection be uncorrelated. The order of the hidden moves is
   data of the model: that the chain of waypoints and the linear metrics do not depend on it is to
   be proved, and some responsibility measures do depend on it (task 4.4).
2. Events are waypoints and sub-moves are not. Sub-moves are composed before any ζ-th power is
   taken.
3. Discounting lives inside the capabilities: a candidate capability metric might or might not use
   some form of discounting, and where it does, the discounting is part of the candidate, not of the
   model (the user, 6 December 2026; ruling 33). Overtaken is only how: of the pre-event kernels the
   undiscounted law R⁰ is stored, and for every move the law of its waiting time, and discounting
   enters through the weights that a metric computes from these laws (rulings 1, 7, 20, 27 and 38;
   Section 5.3). A discounted steerability does not exist yet and may not fit this principle
   (Section 5.3).
4. The epistemic states of the believed players act inside their capabilities. The memory of the
   modeller's own movers enters them only through those movers' future actions; the modeller's
   credence (its uncertainty about the model) is aggregated outside them, in LP and in the
   assistance-game value. The modeller's belief about the present state is a separate item of its
   state, one for each of its models, and a metric stays a function of the state; what is done when
   the state is not known is the rule of the decision procedure (ruling 23; `notes/model-design.md`,
   Section 7.3). Ruling 33 keeps this principle and replaces its words "non-AI players" and "AI
   player" by the believed players and the modeller's own movers (ruling 17). Capabilities are thus
   computed separately for each model hypothesis ϑ. The "shared" case of the dynamic-consistency
   note, in which the human does not know ϑ either and the ζ-th power is taken after averaging over
   ϑ, is expressible as a second model in which ϑ is integrated out, so it needs no second metric
   (default; question C18).
5. Every reduction of a model comes with an exactness theorem or a bracket, for every metric.
6. The linear metrics share one algebraic core (Section 5.4), which is one instance of the
   recursion on the rank over the stages of a move.
7. Every model terminates. The values at its terminal states, like the other numbers at the blind
   spots of a model, are no data of the model: they are inputs of a metric's formula, held next to
   the metric (ruling 16; Section 5.3).
8. Decision rules are plug-ins. A decision rule is a policy together with, where the rule needs
   it, an update of the agent's own memory, on a model augmented by a memory type (task 5.1); the
   aspiration rule, for example, draws the action and the next memory state jointly
   (default; question C26). A tie rule is a parameter of a decision rule, not of the core
   (default; question D10). The power-law policy, constrained assistance-game policies, aspiration
   propagation and rules based on expected free energy are entries in a module of rules, not parts
   of the core.
9. The event game form carries no payoffs (the user's decision, 3 December 2026). Rewards, goal
   labels, outcomes, utility labels and vector-valued evaluation metrics (as in the aspiration
   paper) are separate objects over a form, so that one form serves every strand and every theorem
   about forms holds for every criterion. A planned structure of *criteria* over a form gives a
   vector in K^d for each step (pre-state, event, landing state) and for terminal states; it covers
   rewards, the aspiration paper's evaluation metrics and the per-event term c of a linear metric.
   Its exact shape is settled in Stage 1, where `Core/Linear` and `Metrics/` meet. In Lean the form
   is `EventGameForm` (renamed from `EventGame` on 3 December 2026); the name `EventGame` is
   reserved for a form together with criteria, should such a pair be needed.

### 5.2 Behaviour, information and path laws

- **Policies.** Behavioural strategies are the primitive notion; pure strategies are the
  deterministic case (decision 3). Amendment (approved at Checkpoint 0, 3 December 2026;
  register ST-6): the quantifiers of the responsibility measures stay pure. These measures never
  evaluate one closed model: they take minima and maxima over pure strategies of the *opened*
  movers and over resolutions of ambiguity, while a mover whose behaviour is given by a policy is
  *closed* into chance moves. The degrees depend on which movers are opened, so this set is an
  explicit input of the extensive-form view (question C5).

  A policy reads the label of a move and is supported on its menu (Section 5.1). A policy profile
  gives a policy to every mover; the policy of one mover, or of a group, can be replaced while the
  others stay fixed (default; question D3). Equivalence of mixed and behavioural strategies is
  proved only under the recall hypotheses of the next item: the direction from behavioural to mixed
  needs only that the agent acts at most once at each information state on every path; the converse
  needs recall over all histories (default; question D8).

  Profiles and this item are about individual policies: the modeller's own policy and individuals
  (rulings 4 and 12). The behaviour that the modeller believes of the other players is a joint
  policy: at an event, a law of the action given the tuple of the information states of the believed
  players, which may be correlated (`InfoPolicy`). The machinery reads a state policy
  (`StatePolicy`), to which a profile and a joint policy lift, and a model is closed with the own
  policy and the believed behaviour (Section 4.3, "Policy" and "Closing a model";
  `notes/model-design.md`, Sections 3.2 to 3.4).
- **Labels, absent-mindedness and recall.** The *label* of a move is the pair (e, b) of its event
  type and the owner's information state; it determines the mover and the menu. A model has *no
  absent-mindedness* from a start state x₀ for a set of opened players (the *label condition*) if on
  no history from x₀ the same label occurs twice among the decision moves of these players, that is
  their moves with at least two actions on the menu. Nothing is asked of chance, of the ambiguity
  agent, of forced moves or of closed movers. This is the structural part of the well-formedness of
  the responsibility library's trees (`GTree.WF`), which nearly all its theorems assume. It is
  weaker than perfect recall, which the library does not require, and a falling rank does not ensure
  it: an agent without memory can act twice at one information state. *Perfect recall* is defined
  through the agent's own record of (label, action) pairs along the histories from x₀, in two
  strengths: at the agent's decision points, and at all histories. The second implies the first, and
  each statement uses the weakest that suffices; the core design states the first (the second: Open
  (Stage 1)). None of these is a law of the model (Section 5.1): they are named predicates and
  hypotheses of the extensive-form view (Section 5.7) and of single theorems (default; question D8).
- **Observations are state.** What an agent has observed is part of the state: the landing kernel
  writes it and the agent's information map reads it (decision 12). There are no separate
  observation-likelihood objects in the core. Where a theorem needs a likelihood, as the Bayes
  filter and the ambiguity term of expected free energy do, it is defined as a conditional
  probability derived from the landing kernel.
- **Ambiguity.** Only rectangular ambiguity is used (decision 5). Amendment (approved at Checkpoint
  0, 3 December 2026; register DR-5): rectangular means that ambiguity is resolved separately at
  each ambiguity move. Where the ambiguity moves sit decides whether that is per state or per
  state–action pair: an ambiguity move may follow a decision as a sub-move of the same event.
  Ambiguity is a feature of the world, not of anyone's knowledge, so it is resolved per true state:
  in the core a resolution is the ambiguity agent's policy, and the named predicate
  `AmbiguityObservesState` asks that the information map of every ambiguity mover distinguish all
  states; every statement about ambiguity assumes it (default; question B6). A resolution that reads
  a coarser information state is a weaker adversary and not the intended notion: the independent
  check of Stage 0 found a tree-shaped model in which every resolution on such information states
  gives 1/2 while the minimum per true state, and per history, is 0. The extensive-form view
  resolves ambiguity per history, as the responsibility library does. On a tree-shaped model the two
  notions coincide. In general the tree has more resolutions than the model, which changes
  responsibility values; but for a single likelihood of an event determined by states, under fixed
  policies of the other movers, the minimum and the maximum over resolutions per history equal those
  per state, because the value from a state does not depend on how it was reached (backward
  induction on the rank; proved in the trial, task 4.6: `isLeast_worstValue`,
  `isLeast_worstValue_hist`). For events that depend on the history
  (prevention goals that refer to actions, responsibility measures on nodes) only bounds hold:
  minima per history are below those per state, maxima above (Stage 4).

  Ambiguity about whole trajectories, i.e. a set {P_ϑ : ϑ ∈ Θ} of path laws, is reduced to
  rectangular ambiguity by a modified model in which an ambiguity move at the very start chooses ϑ
  and stores it, hidden from all agents, in the state. For finite Θ (and, for metrics that are
  linear in the path law, the extreme points of a polytope suffice), metrics under given policies
  then cost |Θ| backward inductions and one minimum or maximum. What does not decompose this way
  is the choice of a *robust policy*, a maximum over policies of a minimum over ϑ, because no agent
  can condition on the hidden ϑ; for general non-rectangular sets such robust problems are NP-hard
  (Wiesemann et al. 2013). Decision rules that choose robust policies therefore use rectangular
  ambiguity directly. For responsibility the reduction does not preserve every value: not for
  variants 0 and 1 of Heitzig and Hiller, and not for ambiguity that can react to the group's
  choice (task 4.6).
- **Groups of agents.** Information maps are given per agent (a group's information is the product
  of its members' information maps). Sharing information is an explicit message action that updates
  other members' memories, never an assumption (decision 9). Amendment (approved at Checkpoint 0, 3
  December 2026; register ST-7): "product" is read as follows. Each member's policy reads only its
  own information map; a group strategy is the tuple of its members' policies; nothing is pooled
  without message actions. The class of positions that a group cannot tell apart is not derived from
  the members' maps. It is a separate parameter of the extensive-form view, the group-information
  model, by default the information set of the member who acts (the library's `ownerInfo`, the model
  of the responsibility paper); product information is not claimed for the responsibility strand
  (question C7). The scope of this item and of decision 9 is individual policies (ruling 4): the
  behaviour that a modeller believes of the other players is a joint policy that reads the tuple of
  their information states and may be correlated (Section 4.3, "Policy").
- **Path laws.** A history from a start state is a finite chain of moves, each recorded with its
  source state, event type, pre-event state, action and landing state (Section 5.1). The path law
  from a state, under a policy profile that includes a resolution of ambiguity, is the distribution
  of the histories that end in a terminal state. Since the batch it is taken under a state policy,
  to which the own policy, the believed behaviour and a resolution of ambiguity lift (L14). It is
  built from the undiscounted law of (e, y) (Section 5.3), and it is a probability distribution when
  the model is well formed and the state policy is a policy at the draws of the form
  (`IsPolicyAtDraws`, Section 4.3). In the finite layer, path laws are finite compositions of finite
  kernels. In the measurable layer, they are finite compositions of Mathlib kernels, for example
  via `partialTraj` (Marion 2025). No infinite path spaces and no coinduction are needed.

### 5.3 Time, discounting and termination

**Per-rate kernels** (a metric's derived quantities). With exponential discounting, e^(−ω T_n) =
Π_{k<n} e^(−ω τ_k), with T_n as in Section 5.1, and by the Markov property each factor depends only
on the current state. Each distinct discount rate ω therefore needs one discounted pre-event kernel
and, for quantities accumulated between events, one discounted occupation kernel:

- R^ω(x; de, dy) = E_x[ e^(−ωτ) ; e_τ ∈ de, Y_τ ∈ dy ],
- O^ω(x; dz) = E_x[ ∫_0^τ e^(−ωt) 1{Z_t ∈ dz} dt ].

Where the waiting time depends on the draw only, decision and landing happen at the event without
discounting, and the per-rate event kernel is Q^ω = R^ω ∘ π ∘ L. In a coarse model the duration may
depend on the action and on the landing state (ruling 20 (i)): the law is attached to the whole
move, and the discounted law of a move is the undiscounted one reweighted by the weight of the move
(`notes/model-design.md`, Section 2.6). These kernels and weights are the metric's: a world model
stores no R^ω, no O^ω and no discount weight (rulings 1, 2, 7 and 27; L4).

**The undiscounted kernel and the laws of the waiting times.** The mass of R^ω at x is E_x[e^(−ωτ)].
It is at most one, and it is one only where τ = 0 almost surely. Total mass one can therefore be
required only of the undiscounted pre-event kernel R⁰(x; de, dy), the law of the event type and the
pre-event state. Path laws, responsibility and the truncation bound below need R⁰. A finite model
therefore stores R⁰ and, for every move m = (x; e, y, a, x′), the law of its waiting time (the field
`hold`): a finite mixture of finite sequences of *pieces*, each a fixed duration d ≥ 0, a clock of a
rate Λ, or a clock of rate Λ cut off before the time d with a survival probability s; the empty
sequence is no wait (`notes/model-design.md`, Section 2.3). Durations are numbers that are not
negative, on the one time scale of the project, and no model has a time unit (ruling 38). A model
stores no discount weight and no occupation kernel (rulings 1 and 7).

A metric brings a weight function on these laws, in mathematics δ(l) = E[e^(−ωD)] for D with the law
l, and the weight of a move is δ of its law; the machinery takes a weight for every move (default;
`notes/model-design.md`, Section 11.1, item 2). The standard weight of a metric with the rate ω
(`WaitLaw.discount`) reads the metric's *factor function* χ for the fixed durations, where χ(d)
stands for e^(−ωd), and the rate ω for the clocks. Over the real numbers χ is determined by the rate
(`expFactor`); a generic field has no exponential, so there the factor function is given beside the
rate (default; `notes/model-design.md`, Section 11.1, item 10, and Section 2.7). That every weight
lies in [0, 1] (`UnitWeight`) is a hypothesis of the statements that need it, not a law of a world
model: for a cut clock the standard weight is at most 1 only where the numbers of the model fit
those of the metric (there). The landing kernels do not depend on the rate. "Rate 0" becomes "the
weight 1 on every move"; at the rate 0, with the factor function 1, every well-formed law has the
weight 1.

**Rates in use.** Rates are the metric's, per unit of time; a metric's rate rule is the same in
all models of one modeller, and it may give each human a rate of its own and a rate that depends on
the state, which stays flexible (rulings 20 (ii) and 27; `DiscountRule`, `notes/model-design.md`,
Sections 2.7 and 8.1). The paper's candidate has one rate ω_h for all humans, for goal-attainment
capabilities and counts (the ζ-th power is taken after the transform, so the rate stays ω_h), and
one rate ω_r for the robot's sum in long-term power. Responsibility, and steerability, which is
currently undiscounted, take the weight 1 on every move. The EMPO paper's axioms of delay
invariance, paper axioms (P5), (T7) and (L4), rely on the common factor γ_h; its results are
therefore stated for a common rate. A discounted steerability is open: by its sources a constraint
on aggregate steerability is slack in models with a finite horizon and needs a stationary,
discounted definition, which does not exist yet. The one candidate, equation (33) of the
steerability note, discounts logarithms inside a recursion with minima; it is neither a weight per
move nor linear, so it may not fit design principle 3. When states are eliminated, the law of the
waiting time of a coarse move is the mixture, over the fine paths that it stands for, of the
sequences of their waits, with the conditional probabilities of the paths as weights; this is exact
because the law is attached to the whole move, and the conditional probabilities depend on the
behaviour at the eliminated states (`notes/model-design.md`, Section 2.10). A coarse model therefore
needs no eliminated kernel for each rate.

**Where weights per move need care:** non-exponential discounting (a mixture of exponentials needs
one weight function per component, hyperbolic discounting a continuum of rates); fixed time horizons
(the clock must then be in the state); decisions that depend on elapsed time (put the age into the
pre-event state y; then weights per move suffice again).

**In the finite layer** holding times enter only through the laws of the waiting times of the moves,
and decisions may depend on elapsed time only through a discretised age in the pre-event state.
There is no occupation kernel in the finite layer; for a rate ω ≠ 0 the discounted length of a wait
follows from its law (`WaitLaw.length`, which no definition reads yet; how the sum of equation (4)
of Section 3.3 reads the durations of the steps is not decided; `notes/model-design.md`, Sections
2.7 and 11.2).

**Finite time.** No model is cyclic or runs for infinite time (requirement R11 of the design
document). The rank bounds the depth, so every recursion on the rank is a backward induction and
every path law a finite composition of kernels.
Open (question B3; register CO-2): the worked example of the trajectory-power note is stationary,
and two propositions of the EMPO paper contain infinite sums. The alternatives are (a) to keep
the requirement and to state such examples with an event cut and the error bounds given below,
(b) in addition, outside the rank-based core and for fixed policies, a uniqueness certificate by
which stationary examples can be checked exactly (on a finite state set a non-negative solution
of V = c + KV with c > 0 is the only solution; to be proved), and (c) to admit cyclic models in
the core. Working default: (a), with (b) as an option.

Truncated models stop at terminal states. The values that a metric needs there are inputs of its
formula at the blind spots of the model, not data of the model (ruling 16): one per metric and
discount rate, such as continuation capabilities for GAC, continuation counts per human, and
continuation values of the LP sum and of assistance-game rewards. They are computed from a fuller
model of the same modeller, and are then the metric's own quantities at the boundary states (ruling
31), or estimated by the modeller, possibly as a bracket; they are held next to the metric. In the
EMPO paper a terminal state contributes its full term: the continuation value of GAC at a terminal
state s is 1[s ∈ g], those of the LP sum are derived from it (Section 5.6), and the count at a
terminal state is 1, for the empty goal. Responsibility has no such continuation value. Replacing a
cut-off continuation by a chance or ambiguity node over outcomes changes the degrees: in an example
computed by hand in Stage 0, variant 3 of Heitzig and Hiller at a safe outcome is 0 in the full
tree, 1 with an ambiguity node and 1/2 with a fair chance node. Responsibility is therefore computed
on the fine unfolded tree, and a model is not cut below a decision of the assessed group (Section
5.7) (default; question C24). Truncation is a special case of elimination: the inputs at the
terminal states play the part of the constant c̃ of the eliminated future (Section 5.4). That a
metric can be computed from a truncated model and such inputs is an axiom, the truncation axiom
(ruling 29); for the paper's candidate it is expected to hold exactly when ρ = 1, apart from ρ = 0
and γ_r = 0, which is to be proved (ruling 31).

**Terminal hazards** (decision 11). Models end by a termination event at a constant rate λ_∂. It
needs only weights per move, and for metrics that vanish at the end it acts as extra discounting.
Amendment (approved at Checkpoint 0, 3 December 2026; register CO-13): the termination event is not
a waypoint, and the count at the terminal state is 1. A count does not vanish at the end, because
the empty goal gives 1. Under this reading, and only under it, the hazard still acts on a count
as extra discounting: the count with hazard is the count at the rate ω_h + λ_∂ (to be proved;
question C25). Restated for weights (decision 11; ruling 1; `notes/model-design.md`, Section 2.9): a
hazard that ends the world at the rate λ_∂ acts on the kernels between waypoints, on capabilities
and on counts as a change of the weight function from (ω, χ) to (ω + λ_∂, χθ), where χ is the
metric's factor function and θ(d) = e^(−λ_∂ d) is the probability that the hazard does not strike
within the time d; it does not act so on the discounted length of a step. Piece by piece this is
proved in the library (`hazard_piece`, `SafeAgents/Models/Discount.lean`); law by law and move by
move it is checked numerically, not proved. Its hypotheses: the model with the hazard is a game form
on the same states and pre-event states exactly if the survival probability of every move is a
product of a factor of the draw and a factor of the landing (sufficient: `DrawOnly`, or a survival
that does not depend on the source state); the new terminal state lies in no target and in no cell
and has Ψ = 0; every capability is 0 there; and the weights at (λ_∂, θ) lie in [0, 1]. Where the
landing law carries the survival, the hazard move has the waypoint flag of its draw, so "not a
waypoint" cannot then be asked.

A hazard bounds the number of events only in probability, so the rank comes from cutting the model
after n events. For bounded metrics whose continuation values lie in their range, this changes a
value by at most the range times the probability of more than n events before the end. That
probability is at most q^(n+1), where q < 1 is the largest probability that another event comes
before the end. This geometric form needs no intensities and is the form of the finite layer. The
forms with intensities are derived from it in the measurable layer (task 7.4): with event
intensities at most Λ and no forced events, q ≤ Λ/(Λ + λ_∂), so that the probability is at most
(Λ/(Λ + λ_∂))^(n+1); with a fixed time horizon T instead, it is at most P(Poisson(ΛT) > n). A
discretised clock is used only where a deadline matters.

Counts are not bounded metrics: their kernel can have more than unit mass, and a count can
diverge. They have a bound of their own. For the count system V = 1 + KV with a non-negative
kernel K, let V_N = Σ_{n ≤ N} K^n 1 be the count of the model cut after N events. If Ku ≤ θu for
some vector u ≥ 1 and some factor θ < 1, then V_M − V_N ≤ θ^(N+1) u/(1 − θ) for all M > N; and if
a solution V is known, then V − V_N = K^(N+1) V. Both statements are derivations made in Stage 0
and are still to be proved (task 1.10). The cyclic examples named under "Finite time" are stated
with such a cut and these bounds.

**Diffusions** (Stage 7; admitted as assumed kernels, and only their construction waits for the
libraries; ruling 34 (3), task 7.6). For a diffusion with generator 𝓛, event intensities λ_e and
exit domain D, both per-rate kernels are Feynman–Kac resolvents of the diffusion killed at rate ω +
λ, with λ = Σ_e λ_e. The function u(z) = E_z[ e^(−ωτ) g(e_τ, Y_τ) ] solves (𝓛 − ω − λ) u + Σ_e λ_e
g(e, ·) = 0 in D, with u = g(∂, ·) on the boundary ∂D; integrals against O^ω solve the same equation
with a source term and zero boundary values.

### 5.4 The linear core

Reach probabilities, trajectory counts, the prevention recursion of the steerability strand, and
expected discounted sums all solve a linear system over events,

V = c + K V,

one system per discount rate of a metric. Here c(x) is the expected immediate contribution of the
move from x, and K(x, x′) is the weight with which the value at the landing state x′ enters. An
immediate contribution may depend on the whole move: the event type, the action (including the
ambiguity agent's selection) and the landing state. Since every move of non-zero weight lowers the
rank from its source state to its landing state, K is nilpotent, so V = Σ_{n<N} K^n c is the unique
solution, computed by backward induction. The inputs at terminal states (Section 5.3) enter through
c. Values may be vectors (several metrics at once), so the solution operator is stated for values in
a module over the scalar field (decision L5). In this section K is the kernel; where the scalar
field needs a letter it is written 𝕂 (default; question D13). The solution, its uniqueness and the
elimination formulas need no subtraction. They are stated for a semiring of scalars, with values in
a module over it, where that costs nothing; the agreement of the staged recursion below with the
linear system needs commutative scalars; order assumptions enter only in the laws and in the
monotonicity lemmas; the generic ordered field stays the standing setting (default, to be confirmed;
register DR-11). Of these lemmas, monotonicity in the constant c is proved in the compiled sketch
(`linSolve_mono`); monotonicity in the kernel K and non-negativity of the solution (non-negative c
and K give non-negative V) are Open (Stage 1; L5). For the cyclic examples of the sources, in which
K is not nilpotent, see the open point under "Finite time" in Section 5.3.

**The recursion on the rank.** The linear system is one instance of a recursion over the three
stages of a move (Section 5.1): the draw of the event type and the pre-event state (e, y) from a
state x, the owner's action a, and the landing in a state x′. The recursion is stated for values
of any type. An instance gives one rule per stage. The first rule combines the values after the
possible draws from x; at a terminal state it gives the continuation value. The second combines
the values of the owner's actions at (x; e, y). The third combines the values at the landing
states of the move (x; e, y, a). The values at states, at draws and at moves may be of three
different types (L12). Together the three rules form a one-step operator F on functions
v of the state. If each rule reads its arguments only where the model has non-zero weight (at
draws in the support of the undiscounted law of (e, y), at actions of the menu, and at landing
states in the support of the landing kernel), then by the rank law F(v)(x) depends on v only at
states of lower rank than x. The equation v = F(v) then has exactly one solution, which is
computed by backward induction on the rank. The instances are:

- the *linear* instance. Each stage takes an expectation: under the undiscounted pre-event kernel
  R⁰, under the owner's policy, and under the landing kernel. Every move adds its immediate
  contribution and passes on the value of its landing state with a continuation weight; weight 0
  ends the recursion there, as a hit of the goal does for GAC. The contribution and the weight may
  depend on the whole move. A metric's weight w(m) of a move multiplies both, so that the value with
  discounting is the value without it for the scaled contribution and weight (`linValue w`;
  `notes/model-design.md`, Section 2.6). Collapsing the three stages gives c and K of the linear
  system, and for commutative scalars the two values agree. The instance reads its arguments only
  where the model has non-zero weight if the policy puts weight only on actions of the menu (L11);
- a *minimum* or a *maximum over a mover's actions*. At the moves of chosen movers the second
  rule takes the minimum or the maximum over the menu, in place of the expectation under a
  policy. For the ambiguity agent this is the minimum or the maximum over resolutions that may
  depend on the state. The two operations are named by what they do. Such a value is that of an
  optimiser who observes the state (see "Non-linear metrics" below);
- the *set-valued* instance of extension point B (Section 5.11), in which values are sets and
  the second rule takes the convex hull of a union.

The joint backward induction of decision 13, in which the policy at a state depends on metrics of
later states, is meant to be a further instance; a trial definition of Stage 2 tests this.

**Computation.** Examples are computed by filling a table over a finite list of states in which
every state comes before the states it can move to. The table gives the value of the recursion
at every listed state if the one-step operator reads, at each listed state, only states listed
after it and of lower rank. For the linear system, and for every instance that reads its
arguments only where the model has non-zero weight, this is a check on the listed states alone:
no law on other states and no enumeration of all states is needed (L15).

**Elimination.** Removing the states Z = X \ Y keeps the same form on the retained states Y:

- c̃ = c_Y + K_YZ (I − K_ZZ)^(−1) c_Z,
- K̃ = K_YY + K_YZ (I − K_ZZ)^(−1) K_ZY,

where (I − K_ZZ)^(−1) = Σ_n K_ZZ^n is a finite sum because K_ZZ is nilpotent. No inverse and no
subtraction is needed: K̃ is the kernel of the first arrival at a retained state, and c̃ is the
constant collected before that arrival. In matrix language this is a Schur complement.
Elimination is transitive (eliminating in two steps gives the same result as eliminating at
once). For linear metrics under fixed policies a local refinement therefore leaves the rest of a
coarse model unchanged. For minimum and maximum metrics and for policy-optimised summaries only the
data of the rest are unchanged: values change at all ancestors, and the numbers that a metric
computed upstream from them, its inputs at blind spots (ruling 16), stay sound but are no longer
optimal (default; question C21). Truncation is the special case that
eliminates everything beyond a cut.

**Instances.** The instances differ only in c and K; the metrics named are the sources' forms,
candidates in the sense of decision 16:

| Metric | c | K |
|---|---|---|
| GAC for a fixed reach goal g | indicator of the goal | discounted kernel, killed on the goal and on terminal states |
| Trajectory count V_h (trajectory-power note) | 1 | count kernel K_h with weights (Ψ(A)/p₀)^(1−ζ) |
| Prevention recursion R_e (steerability), used together with R_0 | 1 | Σ_{a_r} q(s, a_r)^e σ̃(s, a_r)(s′), with e = −1/ζ′ |
| Expected discounted sum (assistance-game value; LP with ρ = 1) | reward accumulated per event | discounted transition kernel |

Notes on the rows:

- *GAC.* The goal is attained at the first waypoint in it (decision 1), so the kernel is killed
  by a move with wp = 1 that lands in the goal. In the EMPO paper's setting the continuation
  value at a terminal state s is 1[s ∈ g] (Section 5.3), which is the indicator again.
- *Trajectory count.* V_h is the count of Section 5.5, which the trajectory-power note writes V.
  It is not called "2^(I_h)", because the EMPO paper's individual power I_h is another definition
  (default; question D13): I_h is defined for any goal set and is computed pointwise from the GAC
  values, as a non-linear aggregate, so it is not a row of the table. The two agree in a special
  case (Section 5.6). The count kernel has the ζ-th powers of the discounted hitting function
  inside (Section 5.5), and it can have more than unit mass. The constant 1 stands for the empty
  goal.
- *Prevention recursion.* The symbols are those of the steerability note (its equation (13)):
  q(s, a_r) is the one-step prevention capability; σ̃(s, a_r) is the successor distribution under
  the overseer's greedy action, conditioned on the robot avoiding a_r in the successor; and e is
  the note's exponent, not an event type. R_e does not count the prevention goals and is not the
  steerability: through it S_r(s) is only bounded below, by −ζ′ log₂(1 + R_e(s) − |G(s)|)
  (Section 5.7). The bound needs the number |G(s)| of goals at s, which in a layered model is
  R_0, the same recursion with exponent 0 (to be proved). The instance is therefore the pair
  (R_e, R_0), one system with values in pairs. Only the recursion is linear. Its inputs are not:
  q is a maximum over the overseer's actions, and σ̃ depends on a chosen maximiser, the greedy
  action, which is data with its optimality as a hypothesis (default; questions C12 and D11).
  Over the generic field q^e is a field operation only if 1/ζ′ is a natural number, and q > 0 is
  a hypothesis (decision 7). Check the current version of the note before formalising it.
- *Expected discounted sum.* For LP with ρ = 1 the linear core uses the positive quantity
  2^(−L(s)), the expected discounted sum of the terms 2^(−η P). This fits the non-negativity
  lemma of task 1.4; the paper's equation (7), which is written for −2^(−L(s)), is a corollary.

Open (question B1; register S3-1): whether the logarithmic scales over ℝ stay the paper's or get
the proposed factors 1/ζ, 1/ξ and 1/(ηρ) is not decided. Working default: the linear core and the
exact layer are stated on the count-level quantities, which do not depend on the answer: the sum
Σ_g C^ζ (for trajectory goals the count V_h), the sum over the humans of its (−a)-th powers and,
for ρ = 1, the expected discounted sum of the b-th powers of the latter, with natural exponents a
and b (Section 3.3). Logarithms and scale factors occur only over ℝ, and the paper's symbols keep
the paper's meaning.

**Aggregation.** Merging states into cells is described by two lemmas of the trajectory-power
note, with weights that depend on the metric. (a) *Unresolvability* (the note's Assumption C):
the human cannot steer within target cells, and landings are spread over a cell according to the
importance measure. For a general linear system this reads: for every state x and every target
cell s′, the kernel K(x, ·) restricted to s′ is proportional to the weights on s′. Then the
weighted averages of the solution over cells solve the aggregated system (its Lemma 14); for the
count, the aggregated kernel uses ζ-power means over source cells (its Theorem 15). What is exact
under (a) is the average of the count over a cell, not the count at a state, and cell averages
that are used inside PP and LP are then approximations. (b) *Strong lumpability* (its
Proposition 33): if in addition the discounted hitting function q^ω(s′ | x) does not depend on x
within a source cell, the values agree at every state. Without (a) there are only one-sided
statements. The coarse value is a lower bound for the cell average if no part of a cell is harder
to aim at than the cell as a whole (its Proposition 20, under its Assumption A), and the count of
one event is bounded on both sides under its Assumptions A and B (its Proposition 18). Otherwise
lumping can *overstate* power (its Remark 19; that example is cyclic, so task 1.6 builds an
acyclic one). "Lumpable" without a qualifier is not used.

Without a fine model, the inputs at the blind spots of a coarse model must be estimated or corrected
(ruling 16). The trajectory-power note proposes an uninformed correction, F(w) = (w^ζ − 1)/(ζ ln w)
for w > 1 and F(w) = 1 for w ≤ 1. The formula assumes that the unknown share of resolvable scales is
uniformly distributed. F needs the logarithm and is therefore defined over ℝ only. The note's
section on the value of information (its Section 9) is formalised as well, at Stage 3 (ruling 67).

**What a metric needs at a coarse step.** Each metric family has its own sufficient statistics for a
coarse step. They are inputs of the metric's formula at that blind spot of the model, not data of
the model: computed from a finer model of the same modeller, or estimated by it, possibly as a
bracket, and held next to the metric (ruling 16). Which numbers a candidate metric takes there, and
how it uses them, is part of the candidate and is to emerge from axioms; the forms below are
candidates (ruling 30; `notes/model-design.md`, Section 7.2). Linear metrics need a constant and a
kernel per metric and per discount rate. Minimum and maximum metrics (robust values; for
responsibility, the likelihood of the undesired outcome set) need either the finer model itself or a
set-valued input: finitely generated sets of pairs of a row of K̃ and a constant c̃, per metric and
per rate. Guarantee and ceiling brackets, that is the minimum and the maximum over the choices that
a model leaves unresolved, are computed from these as functions of the continuation values. They are
not kept: a pair of numbers is valid for one vector of continuation values only and cannot be used
again for another goal or metric (default; question C21). For responsibility the brackets bound the
likelihood of the undesired outcome set per option profile, not the degrees of responsibility, which
ranges of likelihoods do not determine; bounds on degrees are an open task per measure (Section 5.7)
(default; question C24). LP with ρ = 1 is linear, while ρ ≠ 1 would need joint laws of step duration
and of what accumulates within a step. Over the generic field only natural ρ can be defined; general
ρ is therefore defined in the finite layer at most for natural ρ in the synchronous case with
deterministic holding times, or is left to the measurable layer (default, to be confirmed; register
EM-9). ρ ≠ 1 is expected to be rare and ρ = 1 is the default (the user's statement, 3 December
2026). For natural ρ ≥ 2 the moment recursion needs the weights at the rates jω_r, j = 1, …, ρ; the
model lists none of them, and a metric computes them from the laws of the waiting times (rulings 1
and 7). For the candidates that are to satisfy the truncation axiom (rulings 29 and 31), ρ = 1 is
accepted, and ρ ≠ 1 is kept as a candidate known to fail it (the user, 10 December 2026; ruling 41,
on question 1 of `notes/model-design.md`, Section 11.3).

Transition probabilities alone are *not* enough: two models whose macro processes on the retained
states have the same attainable joint laws of return time and return state can have different
constants c̃ and kernels K̃ (Proposition 21 of the trajectory-power note; the counterexample
"options do not determine counts" of Stage 2). Exactness is therefore a statement per metric,
made through that metric's inputs and not through the coarse dynamics alone (Section 5.9).
Abstractions that preserve the values of reward processes, such as bisimulation (Givan et al.
2003), therefore do not preserve power. In games, abstraction also changes what agents can
distinguish, and refining an abstraction can even make the resulting strategy worse (Waugh et
al. 2009).

**Non-linear metrics.** Metrics defined by minima and maxima are not linear. There are two kinds.
In the first, the minimum or maximum is taken state by state at the action stage of the recursion
on the rank: over the ambiguity agent's selections (robust values, and the brackets above), or
over the actions of an optimising mover. For these metrics elimination holds at the level of
monotone operators, and the metric keeps the finer model or the set-valued inputs described above. A
state-wise optimum is the value of an optimiser who observes the state.
Theorems on such optima are stated on information states (ruling 65; question D11): the optimum
ranges over the optimising mover's policies on its information states, the sources' state-wise
results are the special case in which the information map determines the state, and where a result
does not carry over, the state-wise value is stated as a bound. In
the steerability strand the capabilities of a fully rational overseer are of this kind, and so is
the worst-path product M(s) for ζ′ → 0, a recursion with minima and products that is computable
over every ordered field; it is a second instance beside R_e, and not a linear one
(Section 5.7) (default; question C12).

The responsibility measures are of the second kind. Where information sets are not trivial,
their optima range over information-consistent pure profiles of the whole tree. They are neither
a backward induction on the rank nor covered by the statement on elimination; only the
likelihood of the undesired outcome set under a fixed profile and resolution is a linear metric.
Responsibility is therefore computed on the fine unfolded tree (Section 5.7).

Open (question C23; register EM-10): how the EMPO metrics are defined on a model with ambiguity
moves, and whether this is in scope, is for the user; if it is, each metric is taken per
resolution of ambiguity, followed by the infimum and the supremum over resolutions. Working
default: out of scope until Stage 6 (Section 5.6).

**Groups of actors.** Grouping must use the additive quantity of each metric, for example the
"powerlessness mass" Σ_{h∈G} 2^(−ξ I_h) for present aggregate power, never a pooled capability.
For fleet steerability the note has more than one aggregate, and each has its own additive
quantity: Σ_r 2^(−ξ′ S_r) for F, which is the default, and Σ_r (2^(−ξ′ S_r) − 1) for the variant
F⁰ (Section 5.7); pooled capabilities occur there only in the attainment variant
(default; question C14). Responsibility groups use coalition strategy spaces and group
information models: each member reads only its own information, and what a group cannot tell
apart is a parameter of the extensive-form view (Section 5.2) (default; question C7).

### 5.5 Goals

**Goals are labels with a meaning** (decision 10). For each human h, 𝒢_h is a type of goal labels
that is fixed *before* the state space X. The rule concerns stored labels (actual goals), so no
exemption is needed: the trajectory count below is defined by its kernel, without labels, and the
type of all finite sequences of states occurs only as an index type inside the agreement theorem
(default; question B5). A separate meaning map, defined *after* X, assigns each label its meaning.
A meaning is either a set of states (a *reach goal*), attained at the first visit to the set, or a
finite waypoint sequence (a *trajectory goal*) and, more generally, a set of finite history
prefixes, attained as soon as the history has a prefix in the set. At the start state the GAC is
the indicator of the goal, as in equation (1) of the paper: it is 1 if the start state lies in the
goal. Separately from this, only waypoints count as visits later on: a landing after a move with
wp = 0 attains nothing (decision 1). Both kinds are supported from the start. A set of complete
histories is not a meaning, because it does not fix the time of attainment: on a chain s₀ → s₁ → g
every history from s₀ lies in the set, yet the capability at s₀ is γ_h², not 1. Histories record the
actions taken, so that a meaning can also refer to actions (prevention goals, below).
In the core design (L6) a meaning (`Meaning`) is a reach goal, given by a set of states, or a
waypoint-sequence goal, given by a list of cells that the successive waypoints must lie in (a plain
waypoint sequence is the case of one-point cells). With the batch the goal data of today
(`GoalSpec`: the meaning map and a weight per label) are replaced (rulings 3, 8, 19 and 21;
`notes/model-design.md`, Section 5). A *goal family* (`GoalFamily`) holds what is common to all
kinds of goals: for each human a collection of goals, what each goal means, and the aims of each
goal; its type is common to the strand libraries (ruling 8). A *goal set* (`GoalSet`) is a goal
family of a lumpy kind, state-set or trajectory goals, which has in addition a volume for each goal,
a measure that is not a probability (ruling 3). The aims of a state-set goal are the goal itself;
those of a sequence goal are its cells, in order (Section 4.3, "Aiming map"). Each kind has its
capability, under the believed behaviour for each aim, and the game form does not mention goals.
Meanings given by sets of history prefixes are not yet in the design (Open (Stage 2, trial of task
2.2)). The same convention applies to utility functions in assistance games: a type of labels with a
meaning map into functions. They are a goal family without a volume; the prior over them is a
probability and belongs to `CIRL`, and a human's own discounting in an assistance game is part of
the utility goal itself, neither a parameter of a metric nor part of the world model (ruling 21).

**Goal types used now.**

- *Reach goals*: sets of states, attained at the first visit. These are the goals of the EMPO paper;
  the capability for a reach goal is a discounted first-hitting probability (equation (1) of the
  paper; Section 5.6).
- *Trajectory goals* (waypoint-sequence goals): finite sequences of landing states of the next
  consecutive events, the empty sequence included (default; question B5). They are counted by the
  *trajectory count* V_h, which the trajectory-power note writes V; the symbol X_h is not used,
  because it clashes with the state space X (default; question D13). In the note's discrete setting,
  with weight 1 for every state, the count solves the note's equation (2),

  V(s) = 1 + 1[s ∉ 𝒮^⊤] γ_h^ζ Σ_{s′} q(s′ | s)^ζ V(s′),

  where 𝒮^⊤ is the set of terminal states and q(s′ | s) is the probability of reaching s′ in one
  step when h aims at s′.

  Open (Stage 3, characterisation; decision 15): the displayed form presumes steps of equal length
  (a constant factor γ_h^ζ) and weight 1 for every state. How the count treats unequal step
  lengths, weighted states, weighted humans and weighted actions is not fixed: each form is to be
  derived from axioms, for example invariance under splitting a step into shorter steps and under
  splitting a state into micro-states that h cannot tell apart. A draft of the user (private
  storage, `drafts/weighted-metrics.md`; a draft, not a decision) proposes a time-weighted
  immediate term and passes two such merge tests. Neither the note's form nor any variant of it is
  adopted before then.

  The ζ-th powers stand inside the sum; the form without them in the design
  document matches no source, and no source has a symbol q_h. In general the count is defined by the
  note's count kernel K, without goal labels, as the solution of V = 1 + K V; that V is the sum of
  the ζ-th powers of the capabilities of all trajectory goals from the state is then a theorem,
  stated for the canonical label type of all finite sequences of states (default; question B5). With
  the batch the theorem reads: the count by its kernel is the integral, over the trajectory goal set
  at the finest resolution, of the contributions μ(g)^(1−ζ)·C(g)^ζ of its goals g with their volumes
  μ(g); it holds under Assumption T, with boundary values 0 and with K = 0 at the states of
  Ψ-measure 0 (checked on finite models, not proved; task 3.2; `notes/model-design.md`, Section
  5.4). The kernel has the product form K(x, s′) = w(s′)^(1−ζ) q^ω(s′ | x)^ζ, with the weight w and
  the function q^ω defined below, on a finite state set whose states are the finest targets, and for
  cells under the note's Assumption C (unresolvability). The recursion is not in the EMPO paper.
  Section 5.6 says how the count relates to the paper's I_h and which believed behaviour the
  recursion presupposes.
- *Prevention goals* (in the steerability note: *trajectory prevention goals*): finite sequences
  (c¹, …, cᵏ) of action cells of a robot, the empty sequence included. Such a goal is attained if
  the robot's action at step j, counted from the next state, lies outside cʲ for every j ≤ k. It
  does not mean "prevent this sequence from occurring". The cells are those of one fixed partition
  of the robot's actions; in the note every cell is a single action (default; question D18). The
  capabilities of these goals define the steerability S_r(s). The prevention recursion R_e does not
  count the goals: through it, S_r(s) is only bounded below (Section 5.7).

  Open (question C11; register ST-2): a prevention goal constrains the robot's actions, which are
  not waypoints, and the note's equation (11) for the capability is the probability of the goal only
  if the robot's action is a function of the state or does not influence the successor. The readings
  are (i) robot actions that are a function of the state, (ii) a state that records the action the
  robot has just drawn, so that the overseer sees it, and (iii) the note's simultaneous step, with
  the recursion on the joint kernel P(s′ | s, a_h, a_r); the working default is (iii), with (11) as
  a theorem under the hypothesis that the successor does not depend on the robot's current action.
- Trajectory goals and prevention goals are cylinder sets of histories, and a reach goal is a finite
  union of cylinder sets. Further measurable goals can be added later as further kinds of meaning,
  without changing these definitions.
- *Undesired outcomes* in the responsibility strand are not human goals. They remain sets of
  histories, which record the actions taken.
- *Assistance games* use utility functions u_h, of which a goal is the special case in which the
  utility is the goal reward U_h(·, g_h), the indicator that the goal is attained. (U_h is a name of
  this framework; the EMPO paper has no such symbol.)

**Actual goals are optional** (decision 6). A model *may* contain the actual goal g_h(x) ∈ 𝒢_h (or,
in assistance games, the actual utility label u_h(x)) as a component of h's mental state. Goal
changes, such as persuasion, are then part of the landing kernels, and the information maps
decide who can see the component (b_h may read it; the information maps of others need not). Models
without the component, such as the EMPO paper's, describe behaviour by the two believed behaviours
π_H(g_h) and π⁰_H of the modeller's record, given directly (rulings 4 and 22). There is no goal
average and no goal-averaging measure (ruling 3); the amendment GO-3 of Checkpoint 0, by which the
goal average E_{g_h} π_h(b_h(x), g_h) was taken with a goal-averaging measure that is explicit model
data, is overtaken (question C1). Because labels are fixed before X, a state component holding a
label is not circular. How an actual goal that is a trajectory goal is stored in the state is left
open (question B5; register GO-4).

**Goals about goals.** A meaning may constrain any state component, including the actual goals of
others or of h itself. Goals about goals therefore need nothing new. Example: the goal "reach a
state x with g_{h′}(x) = g′".

**Special goal types for later study.** With x ∈ g meaning that x is a target state of a reach goal
g or a waypoint of a trajectory goal g, one may study goals g with g_h(x) = g for all (or for some)
x ∈ g, and goals with x ∈ g_h(x) for all (or for some) x ∈ g. Such properties are always well
defined, because they are evaluated after the meaning map has been fixed.

**Where circularity can arise.** Only for a meaning that reads other *meanings*, for example "the
paths on which h′ gets what h′ wants". Reach goals are supported from the start, so this caveat
applies from the start. Such goals need a well-founded order on labels (levels) or a fixed-point
definition, and a fixed point need not exist: no meaning fits the "liar" goal {x : x ∉ g_h(x)} if
some state has it as h's actual goal, while the goal "be content", {x : x ∈ g_h(x)}, has several
fixed points. In Lean the meaning map is ordinary data, so such a circular definition cannot be
written down directly; it has to be resolved first, by levels or by a chosen fixed point.

**Goal volume: Ψ, p₀ and the weight.** In a continuous state space, the probability of reaching a
small target set vanishes as the set shrinks once landings have densities. The trajectory-power note
resolves this with the importance measure Ψ, the precision p₀ and a weight that is forced by
invariance under refinements the human cannot resolve:

- q^ω(A | x) = E_x[ e^(−ω_h τ) μ_{σ(A | b(φ_τ x), τ)}(A | x, τ) ],
- k(A | x) = (Ψ(A)/p₀)^(1−ζ) · q^ω(A | x)^ζ.

Roughly, q^ω(A | x) is the discounted probability that the next event lands in A when the human uses
the policy σ aimed at A (the note's *aiming map*; in the framework the believed behaviour for the
aim A, Section 4.3); see the note for the exact definitions. The human acts on the information at
the pre-event state, written φ_τ x: the state that the note's flow φ reaches from x after the
holding time τ (the pre-event state y of Section 5.1). Without a flow it is x itself, and the
formula is the note's equation (3). Without the weight, splitting a target into n
parts changes its contribution by a factor between n^(1−ζ) and n. Counts must be measures relative
to Ψ, because coordinate densities are not invariant (a count of the form g_Ψ g^ζ dy acquires a
factor |J|^ζ under a change of coordinates with Jacobian J).

Ψ and p₀ set the yardstick of power (rulings 12 and 25). Ψ is a finite measure on the states and a
datum of each world model; it need not sum to one, and the counting measure is an example. Every
model has its own Ψ, a vector of weights in a discrete model, the analyst's models and every robot's
alike; no type asks two of them to agree, and that one is the image of the other is a named
consistency property (`MergedAlong`). p₀ is no datum of the world model: it is a parameter of a
trajectory goal set and is stored with the goal set, and the weight w = Ψ/p₀ is formed where a goal
set is given (`notes/model-design.md`, Section 4.1). ζ is a parameter of a metric. The trajectory
note warns that the yardstick must not be chosen to suit the system that is constrained; no type
states this. In the note p₀ is also a law on every landing distribution (Assumption A of the note):
the probability of landing in a target set A is at most the weight w(A) = Ψ(A)/p₀ of the set. The
framework states this law as a named predicate (a law in the sense of L7), which the results that
rest on it take as a hypothesis; at the finest resolution it implies that every sequence goal has a
capability of at most its volume, under Assumption T (`notes/model-design.md`, Section 5.6; since
proved for every resolution, under the law at every draw,
`HumanModel.capBelowVolume_of_landingBound`). Result (task 2.1 (a), 3 December 2026): the trial stored the weight per human
(`PowerData.stateWeight`; the note calls p₀ a feature of the human) and states the law at the
waypoint moves of the game form (`EventGameForm.LandingBound`), which is stronger than the note's
form where an event has several sub-moves (question E12). `PowerData.stateWeight` went with the
batch (its step 8): the weight is Ψ/p₀.

Ψ measures a coarse goal's volume in the space of fine-grained goals; it is *not* a prior or a
belief about anyone's actual goal. There is no goal averaging (ruling 3). A metric integrates over
the goals of a human with their volumes: the contribution of a goal g with the volume μ(g) > 0 and
the capability C(g) is μ(g)·(C(g)/μ(g))^ζ = μ(g)^(1−ζ)·C(g)^ζ (`notes/model-design.md`, Section
5.4). In the flat case every volume is 1, as in the paper, whose sum is unweighted (a uniform
probability weight would shift I_h by −log₂ of the number of goals and break I_h ≥ 0); in the Round
domain every goal has the volume 1 (ruling 12). For a trajectory goal the volume is the product of
Ψ(cell)/p₀ over its cells, so that the note's weight (Ψ(A)/p₀)^(1−ζ) of a target set A is the factor
μ^(1−ζ) of a contribution. Of the amendment GO-3 of Checkpoint 0 the *goal weight* is thus replaced
by the volume, and the *goal-averaging measure* is withdrawn, since the believed behaviours are
given directly (rulings 3, 4 and 22; question C1). That volumes add up when goals are merged is a
named consistency of two goal sets, not a law (ruling 15; `notes/model-design.md`, Section 5.5). Ψ
must also give weights to goals about goals.

Open (question B4; register DR-7), reformulated at Checkpoint 1 (the user, 3 December 2026):
every single-level model contains all of its level's players (decision 14), so the question is
only which events enter the event sequence of a trajectory goal. No per-human parameter is
introduced: trajectory goals were introduced to remove a parameter (the goal set), and no other
may take its place. Which events enter is to be derived from axioms on the count (task 3.8); one
candidate axiom is recursive computability, which the user expects to force that every event
along a trajectory enters. Both possibilities (every event; a subset derived from the model) stay
open until then.
In a model with all players the plan must also say on which state components Ψ and the cells of
the goal sets are defined.

### 5.6 EMPO inside the framework

Under decision 16 the formulas of this section, like those of Sections 3.3, 5.4 and 5.5, are the
sources' forms: they say what the framework must be able to carry, and each is a candidate until
Phase A of Stage 3 has selected a form for its level.

- **The paper's setting is a special case.** In the *synchronous* special case each round is one
  event: the move that ends the round has the duration 1 and the moves before it take no time (laws
  `fixed 1` and `none`; the paper's factor per step, γ = e^(−ω), is the factor of the duration 1);
  the robot and then each human move with hidden information, chance lands, and wp = 1 only for the
  landing, the last move of the round (terms as in Section 4.2; default; `notes/model-design.md`,
  Sections 2.11 and 11.1, item 1; question D12). The resulting chain of waypoints is the paper's
  stochastic game form, which is finite and acyclic and has terminal states. GAC, IP and PP coincide
  with the paper's, and LP coincides exactly when time is aggregated per event. Under the time
  integral of decision 2 the occupation form equals κ times the per-event form, where κ = (1 −
  γ_r)/ω_r is the discounted length of one round, which the metric computes from the law of the
  round, and γ_r = e^(−ω_r) for a round of the duration 1. In logarithmic units this is the additive
  constant −ρ log₂ κ; the theorem has the multiplicative form because a generic field has no
  logarithm. Both statements need the inputs at terminal states (Section 5.3). In the paper a
  terminal state contributes its full term, so the continuation value of GAC at a terminal state s
  is 1[s ∈ g], and those of the LP sum are derived from it (under the time integral: κ · 2^(−η
  P(s))). Proving this is the "embedding theorem" of Stage 3.

  The embedding theorem (task 3.1) is a statement about models of the Round domain, which are given
  directly with π_H(g_h) and π⁰_H. The paper's setting is the special case `PaperSetting` of the
  modeller's record: the believed behaviour is uncorrelated at the draws, and for every relevant
  human h the players other than h do not react to the aim of h; the second part alone is not enough
  (rulings 4, 12 and 22; `notes/model-design.md`, Sections 6.3 and 8.6). The earlier hypothesis that
  the paper's joint human policy is a product of per-human policies, with a chance sub-move that
  draws a recommendation for each human where it is correlated, is overtaken: π_ℋ(s, g) is no datum
  (ruling 22 (ii)), and a believed joint policy may be correlated without a chance move (ruling 12;
  question C1). The paper's candidate is defined on the models with a constant population: the
  humans whose power counts, an argument of the metrics (ruling 12), are the same at every state.
  Who is counted where the population changes is part of each candidate; the user named three
  candidates, (A) all humans, alive or not, (B) those alive where the sum is taken, (C) those alive
  at the state at which the robot evaluates, to be told apart by axioms (ruling 28). No axiom is
  required: the table of the proposed axioms says which candidate satisfies which (ruling 46).
  Goals do not end at death, and a dead human has no decisions, or one action, "remaining dead",
  so the capabilities of the dead follow from the same recursion (ruling 46). The datum of the
  truncation axiom is the continuation value for the set of humans of the evaluation, an argument,
  so that (C) can satisfy the axiom; and the welfare of people not yet born can still count
  indirectly, through the goals and the choices of those alive (ruling 42; `notes/model-design.md`,
  Sections 6.6 and 8.7).
- **Human model.** The modeller's record of the other players holds the two believed joint
  behaviours π_H(g_h) and π⁰_H, given directly; no law relates them (rulings 4, 22 and 26; Section
  4.3, "Goal-conditioned policy"). Individual policies π_h(b_h(x), g_h) are the special case of a
  product. The count recursion of Section 5.5 rests on Assumption T (*one target at a time*): for a
  goal (A₁, …, Aₙ) the believed behaviour is one joint behaviour for each target, and while A₁ is
  the next target of h it does not depend on the later targets (ruling 19). The capability of a
  sequence goal is derived leg by leg: a *leg* is the state policy in force while a cell is the next
  target, with that cell (`Leg`). Legs are needed: at a coarser resolution no single policy that
  reads the state gives the capability that the legs give (`notes/model-design.md`, Section 5.3).
  The note's aiming map σ_h(target | event type, b_h(y)) is the believed behaviour for each aim, a
  field of the record and no argument of the count (ruling 19). This replaces the *stepwise
  hypothesis* of earlier versions and the reading of the aiming map as an argument instantiated from
  π_h (question B5). That the count is the integral of the contributions of the goals of the
  trajectory goal set is the agreement theorem (task 3.2), under Assumption T.
- **GAC** is a linear metric per goal (Section 5.4). **IP** has two definitions, which are kept
  apart. The paper's I_h is defined for any goal set and is computed pointwise from the GAC values,
  as a non-linear aggregate (the logarithm of a sum of ζ-th powers). The weighted **trajectory
  count** V_h of Section 5.5 is a linear metric, defined by its count kernel with the volumes of
  Section 5.5; it is not in the paper. The two agree, as 2^(I_h) = V_h, for the goal set of all
  trajectories on a tree, under Assumption T and with volume 1 (a sufficient condition; the
  agreement theorem of task 3.2). The weighted count replaces paper axiom (I1), and that task says
  which of the paper's axioms it satisfies. The paper's covering condition (G1) on goal sets is a
  predicate that results assume where they need I_h ≥ 0 or Σ_g C^ζ > 0, not part of the goal
  structure (Section 3.3). **PP** is computed pointwise from the IP values. **LP with ρ = 1** is the
  expected discounted sum of 2^(−η P); in continuous time it aggregates over time as ∫ e^(−ω_r t)
  2^(−η P(x_t)) dt (decision 2), with the paper's axioms for aggregation over time restated for
  continuous time.

  Open (question B1; register S3-1): under the proposed normalisation of the scales, which is not
  decided, the relation above would read 2^(ζ I_h) = V_h. Working default: the exact layer is stated
  on V_h and the other count-level quantities with natural exponents, which do not depend on the
  answer, and the paper's symbols keep the paper's meaning.
- **Orders of aggregation** (ruling 36). The paper aggregates in the order goals, the humans at each
  state, time, trajectories. In the other orders a human's power is first aggregated along time and
  chance, and only then across humans. They can tell a human who trades their own future power for
  present power from a trade of a future cohort's power for that of the present cohort; the paper's
  order cannot, since its long-term power reads a trajectory only through aggregate power, which is
  symmetric in the humans. The other orders are candidates like every formula of this section. The
  abstract objects have levels per human for them (task 2.1 (c)), and `notes/model-design.md`,
  Section 6.7, names the orders, with the literature of welfare theory that discusses them.
- **The weight theorem.** If a weight W ≥ 0 satisfies calibration (W1), W(p₀) = 1, and invariance
  under unresolvable refinement (W2) for all masses in (0, 1], then W(p) = (p/p₀)^(1−ζ) (Proposition
  2 of the trajectory-power note). The hypothesis W ≥ 0 and the interval (0, 1] of the masses are
  part of the statement. This is stated over ℝ: it needs real powers, and its proof needs the
  Archimedean property (there is a non-Archimedean counterexample); a version for natural ζ over
  Archimedean ordered fields may be possible. In text that mixes strands, (W1) and (W2) are called
  the *weight axioms*, because the text that accompanies the responsibility library uses the same
  two labels for its conditions on trees (default, to be confirmed; register GL-3).
- **Power under a policy model of the AI players** (decision 13). Present aggregate power depends on
  what the AI players will do in the future. Power is therefore evaluated under a *policy model* of
  the AI players that is a function of the power metrics: either their actual policy (power-law,
  aspiration-based, assistance-game or other) or a hypothetical one (passive, adversarial, or one
  that might turn harmful). Since the policy model at a state may depend on the power metrics of
  later states, one backward induction computes both. The robot-policy basis is part of the
  metric at two places (ruling 63, replacing "two parameters"): in capability (passive, planned,
  adversarial, switching to passive or adversarial with a probability per unit of time, and
  others) and in the aggregation of P over time and uncertainty in L (the same candidates); the
  paper's form is "planned" in both. *Commitments* are a separate device: a commitment
  is a state component that restricts availability (L3), as in the paper, where commitments are
  restricted action sets in distinct states; a restriction holds even for a faulty robot, whereas a
  resolution lapses. Since the menu is a function of the label, a commitment restricts it only if
  the owner's information state shows the commitment. In a modeller's model the open policies are
  those of the modeller's own movers, and every other player's behaviour, human or robot, is
  believed (rulings 9 and 17; Section 4.1, "Modeller; own movers; believed players").

  Amendment (approved at Checkpoint 0, 3 December 2026; register EM-6): a decision rule is a total,
  single-valued map from the values of the available actions to a distribution over them (with,
  where the rule needs it, an update of the agent's memory; design principle 8), and its tie rule
  is a parameter of the rule, not of the core. For β_r = ∞, which the paper uses without a
  tie rule, the default is the uniform distribution on the actions with the largest Q_r (in models
  with weighted actions: weighted by the actions' volume; ruling 64), which is the limit of the
  rule; under this hypothesis the joint backward induction has exactly one solution (question D10).

  Settled (ruling 74 (c); question E4; register EM-1): the model "one that might turn harmful" is
  the switching basis of rulings 63 and 69, from the planned policy to an adversarial or a reference
  policy, at most once and for good. The paper's sentence, which flips the signs of L(s′) and P(s)
  in logarithmic units and so counts a corrupted future far below its true cost, and the
  dynamic-consistency note's flips of the terms −2^(−L(s′)) and −2^(−η P(s)) of equation (7) are not
  defined in the framework.
- **A caution for aspiration-driven AI players.** If the AI player follows an aspiration-based rule,
  the per-step term 2^(−η P(x_u)) of LP depends on its memory and is non-linear in its
  randomisation. Convexity of feasibility sets and the guarantee of Dima et al. (2025) are then no
  longer automatic. If the policy model does not depend on the AI player's aspiration, as for a
  passive or adversarial model, the per-step term is a fixed function of the state, and with ρ = 1
  the constraint LP ≥ ℓ becomes the one-sided aspiration E Σ_u γ_r^(u−t) 2^(−η P(x_u)) ≤ 2^(−ℓ),
  which can be combined with task metrics into one aspiration in several dimensions.

  The constraint then holds at the state x_t at which the aspiration is given: the guarantee of
  Dima et al. is ex ante, so the one-sided aspiration yields LP ≥ ℓ at that state only. A bound at
  every reachable state, as in the EMPO paper's own examples of a constraint along the trajectory,
  is a different requirement, which the propagation of aspirations does not ensure and which can be
  infeasible (which of the two is wanted: question C27). The combination with task metrics is
  covered by the results of Dima et al. only if all coordinates share one discount rate. Their paper
  is undiscounted; one scalar discount or a sub-stochastic kernel keeps its propagation step,
  whereas different rates per coordinate keep the convexity of the feasibility sets but break the
  shift-and-shrink step and the (shift, scale) encoding of aspirations, and are therefore new
  theory.

  Open (question B1; register S3-1): on the proposed normalised scale the bound would be 2^(−ηℓ)
  instead of 2^(−ℓ). Working default: the aspiration is stated over the generic field as a bound w
  on the expected discounted sum, and the translation between ℓ and w belongs to the layer over ℝ.
- **EMPO metrics on models with ambiguity moves.** Open (question C23; register EM-10): the plan
  does not yet say how the EMPO metrics are defined when a model contains ambiguity moves, and
  whether this is in scope is for the user; if it is, each metric is taken per resolution of
  ambiguity, followed by the infimum and the supremum over resolutions (GAC is linear in the kernel
  only for policies that do not depend on the resolved kernel). Working default: out of scope until
  Stage 6.

### 5.7 The other strands inside the framework

- **Steerability.** The overseer is a non-AI player and the robots' policies are fixed. The
  steerability note has two settings, and the framework treats both.
  - *Behaviour cells* (a strategic form with behaviours and partitions, which also covers sequential
    models). The prevention capability q(c) of a cell c of a robot's behaviours (an action cell) is
    the largest probability, over the overseer's strategies, that the robot's behaviour lies outside
    c. The steerability of a robot is S_r = −ζ′ log₂(1 + Σ_c (q(c)^(−1/ζ′) − 1)), a sum over the
    cells c of its actions.
  - *Trajectory prevention goals* (a layered sequential model with one robot; Section 5.5). With the
    capability C^g(s) of the overseer for the goal g and the set G(s) of the goals at s, the
    steerability at s is S_r(s) = −ζ′ log₂(1 + Σ_{g ∈ G(s)} (C^g(s)^(−1/ζ′) − 1)).

  In the second setting three things are defined: the capabilities C^g(s) with S_r(s); their greedy
  variants Ĉ^g(s) and Ŝ_r(s); and the prevention recursion R_e, which is a linear instance (Section
  5.4), currently with the weight 1 on every move, and is used as the pair (R_e, R_0), where R_0,
  the same recursion with exponent 0, is the number |G(s)| of goals (e is the note's exponent here,
  not an event type). R_e is neither the sum over the goals nor the steerability. The link is the
  note's Proposition 3: for e = −1/ζ′, −ζ′ log₂(1 + R_e(s) − |G(s)|) ≤ Ŝ_r(s) ≤ S_r(s), so that
  S_r(s) is bounded below through the recursion R_e; the bound equals Ŝ_r(s) if all transitions are
  deterministic (a sufficient condition). For ζ′ → 0, the case that the sources recommend for
  safety, the working quantity is the worst-path product M(s) of Proposition 3(e), a recursion with
  minima and products. It is a second instance, not a linear one, and it is computable over every
  ordered field.

  In the note the overseer is fully rational: q and C^g are maxima over the overseer's strategies,
  so they are maximum metrics, not linear ones. The framework defines the capabilities for a given
  believed behaviour of the overseer for each aim, a field of the modeller's record (linear per
  goal; rulings 4 and 19; Section 4.3), and, separately, the optimal values. Theorems on the optimal
  values are stated on the overseer's information states (ruling 65); the note's state-wise maxima
  are the special case in which the information map determines the state, and otherwise only a
  bound. The greedy action is data, with its optimality as a
  hypothesis, because the note's "a maximiser" depends on a choice under ties
  (default; questions C12 and D11).

  The note has more than one fleet aggregate. The default is F = −(1/ξ′) log₂ Σ_r 2^(−ξ′ S_r), and
  F⁰ = −(1/ξ′) log₂(1 + Σ_r (2^(−ξ′ S_r) − 1)) is a named variant. Grouping uses the additive
  quantity of the aggregate (Section 5.4, groups of actors): Σ_r 2^(−ξ′ S_r) for F and Σ_r (2^(−ξ′
  S_r) − 1) for F⁰. For trajectory prevention goals the aggregate is applied to the values S_r(s) of
  the single robots. The note's axiomatic characterisation of F is to be proved under decision 15,
  like the EMPO characterisations (the user's decision, 3 December 2026; question C14). How robots
  are individuated is a modelling choice. Take all formulas from the current version of the
  steerability note (Heitzig 2026a).
- **Responsibility.** A finite extensive form is a special case of the event game form (the
  *embedding*, task 2.3 since ruling 49): X is the set of histories, ambiguity nodes are owned by
  the ambiguity agent, b_i is the information-set label, and wp = 1 at outcome nodes (working
  default; question C6). This holds for trees without branches of probability zero, because a kernel
  has no successors apart from its support, and without nodes that have a single successor, which
  the unfolding described below contracts (default; question D7). Since b_i is total on X, while an
  information set of the responsibility paper contains only decision nodes of its agent, the
  embedding gives b_i a dummy value where i does not move.

  Open (question C6; register ST-16): the waypoint flag belongs to moves, and outcome nodes have
  none, so the plan must say which moves of an embedded tree carry wp = 1; no source decides this.
  Working default: the moves that land in an outcome node carry it, so that a whole embedded tree is
  one event; responsibility itself does not use waypoints.

  Conversely, the *extensive-form view* unfolds the chain of moves from a start state x₀ (or from an
  initial chance or ambiguity move): the model itself has no start state, and responsibility is a
  function of the root and the history. A finite truncation maps into `GTree`, whose information
  labels are the labels (e, b) of Section 5.2 (event type and the owner's information state); the
  agent of a label is the owner of e. The unfolding also takes the set of opened movers (Section
  4.3), whose moves become decision nodes, while the others are closed into chance nodes by their
  policies (default; question C5). It follows the recorded conventions of the library: it lists
  successors of positive weight only and creates no node with a single successor (forced moves and
  chance or ambiguity nodes with one successor are contracted), and it proves the library's
  predicates `GTree.PosProb` and `GTree.NoUnary` for its output. Several measures change their value
  otherwise: equal path laws, outcomes and information structure do not fix the degrees of
  responsibility. A random landing after a player's action becomes an inserted chance node, and the
  round trip between trees and models holds up to this contraction and renaming (default; question
  D7). In the core design every ambiguity move becomes an ambiguity node, which the library resolves
  per node, that is per history, also where the ambiguity agent's information map hides the history;
  the alternative for hidden information, a decision node of a fictitious agent outside every group,
  is not in the design (default, to be confirmed; register CO-4).

  In the core design (L16) the unfolding takes the model, the set of opened movers, a policy
  profile, by which the other movers are closed, and the start state x₀. Its labels are the labels
  that occur at decision moves of opened players on histories from x₀, so the label type needs no
  enumeration; the actions at a label are its menu, in the menu's fixed order; the successors are
  the draws and landings of non-zero weight, each once and in a fixed order; its outcomes are the
  histories, which record the actions. That its output satisfies `GTree.WF` is stated (`TreeViewWF`)
  under three hypotheses: the model is well formed, the profile is a policy, and the label condition
  holds for the opened players from x₀; perfect recall is not needed. This statement and the
  statement that every leaf is a history from x₀ (`TreeViewLeaves`) hold for the toy model of the
  compiled sketch (Appendix A; since Stage 1 in `SafeAgents/`); in general they are to be proved
  once the library is a dependency (Open (Stage 2, trial of task 2.3); the library is in this
  repository since the answer to question A1).

  The library's well-formedness `GTree.WF`, which nearly all its axioms and theorems assume,
  requires of the opened players that no label (e, b) occurs twice among their decision moves
  (moves with at least two actions on the menu) on a history from x₀ (the *label condition*, or no
  absent-mindedness; Section 4.3); nothing is asked of chance, of the ambiguity agent, of forced
  moves or of closed movers. This is weaker than perfect recall, which the
  library does not require. A falling rank does not ensure it: an agent without memory can act twice
  at one information state. The label condition is a named predicate and a hypothesis of the
  unfolding and of every use of the library's theorems; it is not part of the core's
  well-formedness, and models in which a label recurs are outside this view. Recall is defined
  separately, through the agent's own record of (label, action) pairs, in two named strengths,
  and each statement uses the weakest that suffices; the core design states the decision-point form
  (the other: Open (Stage 1)). These are checkable properties of the
  information maps together with the histories from x₀ (default; question D8).

  Since the unfolding produces `responsibility_theory`'s own tree type, its responsibility measures
  and theorems apply to unfolded models directly, under these hypotheses (Section 8.6). They are
  defined by minima and maxima, so they are not linear metrics. Responsibility is computed on the
  fine unfolded tree, and a model is not cut below a decision of the assessed group. On coarse
  models, brackets bound the likelihood of the undesired outcome set per option profile
  (Sections 5.4 and 5.8), not the degrees of responsibility, which likelihood ranges do not
  determine; bounds on degrees are an open task per measure (default; question C24).
- **Assistance games.** The principal's actual utility label u_h(x) is an optional hidden component
  of the state (decision 6). The AI player's belief about it is the conditional probability given
  the AI player's information (decision 4). Amendment (approved at Checkpoint 0, 3 December 2026;
  register ST-14): the exact belief is defined relative to a full policy profile; that it does not
  depend on the AI player's own policy, and is then a function of its memory alone, is proved under
  the hypothesis that the AI player recalls its own play at its decision states (question C19). Once
  the human model is fixed, the AI player faces a partially observed Markov decision process inside
  the framework, and its value is an expected discounted sum (Section 5.4). The discounting in it is
  the human's own: it is part of the utility goal itself, a goal of the utility kind in the common
  goal family without a volume, and neither a parameter of a metric nor part of the world model
  (ruling 21; decision 10).
- **World-model updating (the AI player's view).** The term covers two things, which are kept apart.
  *Belief updating* changes an agent's beliefs inside a fixed model, by a filter; it is the subject
  of this item and of Stage 5. *Model revision* changes the model itself, by refinement (Stage 6) or
  through model codes (extension point A, Section 5.11). For belief updating, the memory or belief
  m_r of an AI player is a component of x, updated by a filter (Bayes, or credal for sets of
  probabilities) from its observations, and its policy is π_r(· | m_r). Human capabilities are
  computed on this augmented state, separately for each model hypothesis ϑ. The "shared" case of the
  dynamic-consistency note, in which the human does not know ϑ either and the ζ-th power is taken
  after averaging over ϑ, is expressible as a second model in which ϑ is integrated out, so it needs
  no second metric (default; question C18). The AI player's credence over (ϑ, x) enters only the
  outer expectation in LP and the assistance-game value (design principle 4). In the finite layer,
  beliefs are exact: a finite set of priors (or hypotheses ϑ) is chosen by an initial chance or
  ambiguity move, and the memory is represented either by the observation history or by the finite
  set of reachable beliefs (decision 4, with the amendment proposed under "Assistance games"). Since
  finitely many events give finitely many observation histories, each prior yields finitely many
  exact beliefs, and Bayes' rule needs only field operations, so beliefs live over the generic
  field. The number of reachable beliefs can grow exponentially with depth; finite-state controllers
  remain an approximation for large models.

### 5.8 Special cases and derived views

Special cases are theorems about the core; views are constructions on it.

- **Special case: synchronous stochastic game form (terminating)** (the EMPO paper's setting;
  Section 5.6).
- **Special case: finite extensive form** (the responsibility setting; Section 5.7).
- **Special case: the trajectory-power micro-model.** Exponential, flow-driven or diffusion-driven
  clocks, threshold events, one decision per event, wp ≡ 1, cut by an event budget, a terminal
  hazard or a time horizon. The note's own micro-model has deterministic flows and no cut;
  diffusion-driven clocks and the three kinds of cut are extensions of it. For counts, the
  termination event of a terminal hazard is not a waypoint and the terminal count is 1, as the
  amendment of decision 11 in Section 5.3 says (question C25).
- **View: extensive form.** The unfolding into `GTree` (Section 5.7).
- **View: macro model.** Choose retained states Y ⊆ X, a partition of Y into cells, groups of
  actors, and sets of options (partial policies that run until the chain returns to Y). The result
  is a semi-Markov game form on the cells, whose actions are profiles of options chosen
  simultaneously. For each metric, the numbers that it needs at the blind spots of the macro model
  are inputs of its formula, computed from the fine model and held next to the metric, not data of
  the macro model (ruling 16). A profile of options is chosen, like every simultaneous choice
  (design principle 1), by one move per group of actors within one event, each hidden from the
  movers that follow. The inputs are (candidates in the sense of ruling 30):
  - EMPO: per human, the constant c_h and kernel K̃_h, with weights w(s′)^(1−ζ) and ζ-power means
    over source cells;
  - steerability: open. The sources contain no reduction result, and how steerability depends on the
    granularity of actions and of the time step is an open question there. Elimination is exact for
    the prevention recursion R_e, as for every linear system (Section 5.4), but this says nothing
    about S_r;
  - responsibility and other minimum and maximum metrics: per option profile, the finer model or a
    set-valued input (finitely generated sets of pairs of a row of K̃ and a constant c̃, per metric
    and rate). Guarantee and ceiling brackets are computed from these as functions of the
    continuation values, and are not stored. For responsibility they bound the likelihood of the
    undesired outcome set, not the degrees (Section 5.7) (default; questions C21, C24 and D14);
  - assistance games and LP (with ρ = 1): discounted transition kernels and discounted
    accumulations, which the metric computes per rate from the laws of the waiting times of the fine
    model.

  Exactness is a statement per metric, made through that metric's inputs and not through the coarse
  dynamics alone (Section 5.9). In this sense the macro model is exact for policies restricted to
  the chosen options. The count inputs c_h and K̃_h come from the fine model: a
  count aggregates over all goals of the fine model, including those with waypoints among the
  eliminated states, each with its own partial policy, so it is determined neither by the coarse
  dynamics nor by the chosen options (Proposition 21 of the trajectory-power note). The macro model
  approximates the fine model only in that it forbids reacting inside a coarse step, which is what
  "approximately simultaneous" means formally.

  Open (question C22; register HX-1): the nested-model drafts refine single state–action pairs by
  local sub-models and give a coarse action a set of options, which this view (one option per coarse
  action) and Section 5.9 do not express. The alternatives are a construction for local refinement
  in Section 5.9, nested models as flat models with ambiguity moves and a refinement relation, and
  action aggregation as a further reduction; working default: the second, until Stage 6. Overtaken
  by rulings 11 and 13 to 16: models of partial scope must be natively possible, and they are
  designed anew at Stage 6 (Section 5.9; `notes/model-design.md`, Section 9).
- **View: the AI player's view** (Section 5.7, world-model updating: belief updating).

### 5.9 Families of models of partial scope (provisional, decision 14)

First design, 25 December 2026, in Lean: `Trial/Levels/Family*.lean`,
`notes/model-families.md`, Section 9 (rulings 11, 13 to 16, 23 and 24). It replaces the earlier
design of a partially ordered set of levels with total maps.

A modeller holds a **family of models**:

1. Finitely many *models of partial scope*. Each is a model of its own and not a piece of a larger
   one: it describes a part of reality, which starts somewhere and stops at its *exits*, more or
   less coarsely. No order on the models is asked for. What a linear metric reads from one model,
   for a fixed behaviour, is its exits, its payments and its weighted moves (`PartModel`); every
   game form gives such a reading, and the metric's own value function solves it
   (`EventGameForm.part_isValue`), so the types of a single-level model need nothing new.
2. For each ordered pair of models a *link* (`PartLink`): which states of the two correspond, a
   partial relation, and at some states of the first a *hand-over* into the second with its entry
   law (ruling 24). The way back out of a finer model is the hand-over of the link in the other
   direction. A hand-over from a step under one action starts at a place of the reading by states
   and steps (`stepPart`).
3. What belongs to a metric and not to the family: the rule that says which link is used where
   (`PassRule`, ruling 15) and the inputs at the exits at which none is used (ruling 16). With them
   the family is one linear system, the single-level formula on the disjoint union of the states
   (`ModelFamily.IsValue`). It can be solved at once, or model by model with inputs taken from
   the others (`ModelFamily.isValue_iff_cut`). With finitely many states it has exactly one solution
   exactly if from every place play can reach a place that loses weight, by the end of a
   description, the end of the world or the passing of time (`ModelFamily.wellPosed_iff`).
4. For each model a belief about its present state. The beliefs of two models may disagree.

No law relates two models. *Consistent* and *contained* are named properties, for each datum
(ruling 15; the table in the note's Section 9.3). In a consistent family the value in every model,
with the inputs at its blind spots taken from the others, is the value of reality at every state
that the model describes (`ModelFamily.Consistent.cut_value_eq`). That the landing laws of a coarse
model are the images of the finer ones is not enough for that (`not_LandingEnough`). A contained
family gives bounds on both sides, each with a certificate of its own
(`ModelFamily.Contained.lower`, `.upper`).

A coarse model is *exact* for a metric when the metric commutes with the reduction that produces the
level (requirement R2): computed on the coarse level with the inputs at its blind spots, it equals
the metric of the finer level. Exactness is a property per metric and is stated through the inputs,
not through the dynamics alone. That the coarse dynamics are the image of the finer
dynamics under the maps is not enough: counts aggregate over all goals of the finer level with
waypoints in the eliminated states, and neither the coarse dynamics nor a chosen set of options
determines them (trajectory-power note; Section 5.4). For the aggregation of states the note has
two named conditions. *Unresolvability* (the human cannot steer within target cells, and landings
are spread over a cell according to Ψ) makes the Ψ-averages of the count over cells exact, with
ζ-power means over source cells. *Strong lumpability* (in addition, the discounted hitting
function q^ω is constant on source cells) makes the count exact at every state. Otherwise there
are error bounds or brackets. This generalises the macro view of Section 5.8 and is the precise form
of requirement R2 ("hierarchy with weights"; the weights are inputs of the metrics, ruling 16).

Question C22 (register HX-1) is overtaken: a finer model beneath a part of a coarser one is a link with
hand-overs.

### 5.10 The analyst, AI players and non-AI players (provisional, decision 14)

We distinguish three roles: the analyst (us), AI players and non-AI players (Section 4.1).

- **The analyst's hierarchy.** The analyst also has a hierarchical model. Its finest level is a
  measurable, continuous-time single-level model that is regarded as *reality* for the purpose of
  the analysis. Most computations and most proofs happen on coarser levels, which may be finite or
  again continuous (for example macroscopic quantities that approximate the high-dimensional
  dynamics of a finer level; the user's ruling, 3 December 2026); the maps of Section 5.9 connect
  them to reality. At coarser levels, players may stand for larger entities
  (Section 5.1). Each modeller, the analyst and every AI player, holds its own models, each with its
  own Ψ (rulings 9 and 25); the analyst's finest model is taken as reality. The models may be of
  partial scope, and the maps between them partial (rulings 11, 13 and 15; Section 5.9).
- **AI players inside reality.** In reality, each AI player is a physical subsystem. Its sensors,
  actuators, memory and model code are components of the state. Its perception (sensor readings
  becoming memory), its model updating, and its decision procedure are part of the dynamics:
  perception and updating happen in the landing kernels, and the decision procedure is the AI
  player's policy π_r, a fixed function of its memory and code. A decision rule that also updates
  the AI player's memory, as aspiration propagation does, is a policy together with a memory
  update (Section 5.11, test case 2) (default; question C26). Plugging these policies in is
  "closing" the model (Section 4.3). The AI players' events keep their action sets, so the model can
  be "opened" again: responsibility needs the alternative actions, and decision 13 needs
  hypothetical policies of the AI players. Steerability reopens the overseer's events instead; the
  AI players' action sets define the prevention goals.
- **The AI players' own models.** Each AI player has its own hierarchical model, with its own
  levels, maps and priors, stored in its state as a model code with a meaning map (Section 5.11). It
  computes its estimates (of power, of its principal's utility) and its policy in its own model,
  not in the analyst's.
- **Non-AI players.** Their decision processes are *modelled*, not given as code: they keep a
  behaviour model, with optional goals in m_h. For EMPO it suffices that each modeller's record, the
  analyst's and every AI player's, holds the two believed joint behaviours π_H(g_h) and π⁰_H: joint
  policies on the tuple of the information states of the believed players (rulings 4 and 12). In a
  modeller's model every player that is not one of the modeller's own movers is believed in this
  way, AI players included: a robot models other robots as it models humans, and it may not be sure
  which agents are humans (ruling 17). Modelling a human as having a world model of their own
  (beliefs, updating) is optional; it is needed only for some analyses, for example of incentives to
  give humans valuable information (the user's ruling, 3 December 2026). In reality the two kinds of
  players still differ: for an AI player the decision process is a program (possibly uncertain to
  the analyst), for a non-AI player it is a behaviour model.
- **A shared vocabulary.** Agents, goals and message alphabets are labels from one common
  vocabulary. Each model gives these labels its own meanings and dynamics. Of the normative inputs,
  ζ is a parameter of a metric and has no meaning in a model, and Ψ is a datum of each world model,
  every model having its own (ruling 25). This is what makes a shared objective, such as "no
  disempowerment", and messages between AI players mean the same thing in every model.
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
  is what makes sharing information valuable to them. Information is shared only by message
  actions (decision 9). Open (question C20; register HX-8): decision 9 does not yet say whether
  messages are costless and whether they are verifiable; the working default fixes neither, and
  the statements below say which they assume. The next two statements are motivation, not
  planned theorems: each presupposes optimising players, which AI players whose behaviour is given
  by their code need not be. If their objectives were fully shared, the AI players would form a
  team, and sharing could never hurt the team, since a message can always be ignored; this holds
  for a jointly optimal team policy, not for arbitrary fixed programs. With different principals
  their interests partly conflict and communication becomes strategic: in the standard model of
  strategic information transmission, the better-informed side reveals only which cell of a
  partition its information lies in, and the partition is coarser the more the interests differ
  (Crawford and Sobel 1982); this is a result about the equilibria of a sender–receiver game with
  costless, unverifiable messages, and it would be proved under an equilibrium assumption among
  deployers or inside an AI player's model (default; question C20).
- Without a common model, AI players can share all their data and still disagree about estimated
  power. With a common prior, equal information gives equal posteriors, and by Aumann (1976) even
  common knowledge of the posteriors does; both statements assume the common prior. AI players may
  therefore also want to share parts of their models, such as parameters or counts; this is
  world-model updating by message, in the sense of model revision (Section 5.7).
- A robot models other robots as it models humans: their behaviour is believed, a part of the
  believed joint behaviour of its record (ruling 17; `notes/model-design.md`, Sections 0 and 6.1).
  Where a believed behaviour is derived from a model of the other AI player's decision process, the
  derivation is a modelling choice. Finite nesting with fixed behaviour
  models at the bottom gives level-k reasoning, in which players differ by their models of other
  players (Stahl and Wilson 1995). A common model that contains itself (possible with codes) gives
  equilibrium. Theorems that evaluate inner models assume finite nesting, in the form of a
  well-founded order on codes; a model that contains itself is a separate fixed-point
  construction and is marked as such (Section 5.11, extension point A)
  (default, kept at Checkpoint 5; register HX-4).

### 5.11 Extension points

The core does not change when new theories are added. New theories attach in three ways: as state
components read through functions (goals, models, codes); as new value types (vectors are covered by
the module-valued linear core; sets of values use extension point B); and as new modules of metrics
or decision rules. Two extension points are named:

**Extension point A: models inside mental states, via model codes.** A mental state may hold a
model code (a finite label, or a parameter vector such as Dirichlet counts), with a meaning map that
turns the code into a single-level or hierarchical model. Active-inference learning and world-model
updating in the sense of model revision (Section 5.7) then use the same state component.
Variational belief updates are allowed, but the theorems specific to Bayesian updating do not cover
them. (The design document formulates this extension point with subjective models stored directly
in the state and a finite nesting depth. Codes avoid moving the state type into a higher universe
in Lean, and they make self-reference expressible.) Once a code may refer to itself, a quantity
that is evaluated inside an agent's own model, such as expected free energy or an AI player's
estimate of power, is not well-founded in general; Section 5.5 notes the same problem for goals
whose meaning reads other meanings. A well-founded order on codes is therefore the standing
hypothesis of theorems that evaluate inner models, and self-reference is a separate fixed-point
construction, marked as such (default, kept at Checkpoint 5; register HX-4). The representation of
codes froze at Checkpoint 5, and interpretation maps freeze at Stage 8 (default; register HX-4).

**Extension point B: set-valued values.** Feasibility sets solve a set-valued version of the linear
core, with the policies of non-AI players and of chance folded into c and K at their events. In
summary:

- 𝒱(x) = conv ⋃_a [ c(x, a) + Σ_{x′} K(x, a, x′) 𝒱(x′) ] at events of the AI player,
- 𝒱(x) = c(x) + Σ_{x′} K(x, x′) 𝒱(x′) at the events of non-AI players and chance.

This summary is written on states. In the event game form the owner of the next event is random
given x, so "at events of the AI player" is not a property of x, and events of other players lie
between two decisions of the AI player. The set-valued operator therefore gets explicit stages:
the state, the drawn event with its pre-event state, and the action. The aspiration paper has the
same alternation, with sets for states and sets for state–action pairs, and its aspirations
alternate likewise. The operator also says how an aspiration crosses the events of other players.
In the core design the recursion on the rank has one rule per stage of a move, with three value
types: values of states, of the owner's actions at a drawn event type and pre-event state, and of
the pending moves after a draw (L12). The set-valued operator is one of its instances
(`hullStaged`): at the draw it forms the weighted Minkowski sum over the draws of non-zero weight;
at a move of a mover whose choice is free (the AI player) it takes the convex hull of the union
over the menu, and at other moves the weighted sum under the policy; at the landing it adds the
contribution of the move to the weighted sum over the landing states. The sums run over terms of
non-zero weight only, because a term of weight zero is not neutral for sets (0 · ∅ = ∅). Its
locality, from which the unique solution follows by the rank law, is proved in the compiled
sketch (Appendix A; since Stage 1 in `SafeAgents/`) for policies that put weight only on the menu.

The union over the AI player's actions is taken state by state, as in the aspiration paper, whose
agent observes the state and the successor. The theorems on feasibility sets are
stated on the AI player's information states (ruling 65; question D11); the state-wise sets are the
special case in which the information map determines the state, and otherwise only a ceiling (an
outer approximation), which is stated separately.

Sums of sets are Minkowski sums, and at the terminal states of a truncated model the metric takes
continuation sets as inputs (ruling 16). Eliminating the AI player's choice nodes gives conv ⋃_{π′}
(c̃_{π′} + K̃_{π′} 𝒱), with one Schur complement for each
sub-policy π′ on the eliminated states. For one metric (d = 1) the sets are intervals
[V^(π_min), V^(π_max)], the minimum and the maximum over the AI player's own choices. They have the
type of the brackets of Section 5.4, which are the minimum and the maximum over the choices that a
model leaves unresolved; a statement that uses a bracket lists which choices are resolved by a
minimum and which by a maximum (default; question D15). Inner approximations (subsets of the
feasibility sets) are guarantees: some policy attains every value in them. Outer approximations
(supersets) are ceilings. This is the "angelic" reading of Marthi et al. (2007) in the space of
expected values. An inner approximation alone does not support the propagation of aspirations.
The reference simplices of Dima et al. (2025) do, because the same Markov policies define them at
all states, so that they satisfy the two inclusions of the recursion (the paper's conditions (6)
and (7)). A family of sets with this property is called *self-supporting*. `Core/Sets` holds this
notion, the lemma that a self-supporting family lies inside the feasibility sets, and propagation
inside such a family. The framework allows reference families of any finite size, whose hulls can
be degenerate, and therefore says *reference hull* (test case 2).

That finitely many policies suffice rests on Lemma 1 of Dima et al. (2025), which task 9.2 proves:
the feasibility set is the convex hull of the values of the pure Markov policies. By
Carathéodory's theorem, on which the paper relies without naming it, the values of at most d + 1
pure Markov policies then suffice to reach any feasible point. Mathlib states the theorem over
linearly ordered fields, without the count d + 1, which comes from a separate lemma on affinely
independent families; so this layer stays over the generic field. Sets under Minkowski sums do not
form a module, so they get their own backward operator rather than reusing the linear one.

Further notes: aspirations handed down from a higher level to a lower one correspond to refining a
macro model, with the soundness condition 𝒱^in_macro ⊆ 𝒱_micro; different discount rates per
coordinate turn the scalar weights K(x, a, x′) into diagonal matrices, which keeps the recursion
linear and the feasibility sets convex; under partial observability, 𝒱 lives on the AI player's
information states, exactly for a finite horizon, at a worst-case cost exponential in the horizon.
Per-coordinate rates are new theory all the same: they break the paper's propagation step, which
shifts and shrinks the aspiration set, and the encoding of an aspiration as a pair (shift, scale).
A scalar discount or a sub-stochastic kernel keeps the propagation step.

**Test case 1: active inference.** Versions with discrete decisions fit natively: expected free
energy over policies and its recursive form, sophisticated inference (Da Costa et al. 2020; Friston
et al. 2021).

- *Role.* First as a model of human behaviour: the goal-conditioned policy becomes
  π_h(b_h(x), g_h)(a) ∝ exp(−β_h G_{g_h}(a | b_h(x))), where a preference prior p̃_{g_h} encodes the
  goal g_h, G_{g_h} is computed in the human's own model (extension point A), and β_h is the EMPO
  paper's rationality parameter. A version for AI players would be one more decision rule.
- *Observations.* Nothing extra is needed (decision 12). The likelihood Ω(o | s) of an observation
  given the hidden state, which the ambiguity term needs, is a conditional probability derived from
  the landing kernel.
- *Computation.* Sophisticated inference evaluates expected free energy recursively on beliefs q,
  with the agent's belief update U:
  G(a | q) = c(q, a) + E_{o′} E_{a′ ∼ π(· | q′)} G(a′ | q′), with q′ = U(q, a, o′) and
  c(q, a) = KL[ q(o′ | a) ‖ p̃ ] + E_{q(s′ | a)} H[ Ω(· | s′) ].
  With a finite horizon only finitely many beliefs are reachable. For a fixed policy the recursion
  is V = c + K_π V on the graph of reachable beliefs; with π ∝ exp(−βG) it is a backward induction,
  as for the power-law policy. Entropy and KL divergence live in the layer over ℝ.
- *Limits.* Continuous-time active inference with continuous actions conflicts with "control only
  at events" and would need sample-and-hold. Mixed generative models, which combine discrete and
  continuous parts, resemble the split into coarse and fine levels used here.

**Test case 2: aspiration-based decision rules.** Dima et al. (2025) make the vector of expected
totals of d evaluation metrics lie in a convex aspiration set; the guarantee is ex ante, at the
state where the aspiration is given. They approximate feasibility sets by simplices and propagate
aspirations so that they stay feasible, at a cost that is, according to the paper's abstract,
linear in the number of state–action–successor triples and polynomial in d; the claim is partly
conjectured in the paper, and no Lean theorem on cost is planned. Two things fit as they are:
vector-valued metrics are V = c + KV with vector-valued c, and aspiration propagation, with the
paper's safety criteria, is an entry in the module of decision rules. The rest needs care:

- *Statement.* The paper states its guarantee in prose, with hypotheses that differ between
  places. The statement to formalise is fixed by this project and recorded as the framework's: the
  aspiration set is convex and meets the feasibility set at the start state x₀; the rule starts
  from a non-empty convex subset of it inside a reference hull; the value of the resulting policy
  at x₀ lies in the aspiration set. As an existence statement the guarantee needs neither memory
  nor propagation. Propagation keeps the aspiration inside the reference hulls.
- *Nondegeneracy.* The paper assumes that all reference simplices have full dimension d. This
  cannot hold: the feasible set of a state–action pair is a single point when all its successors
  are terminal, and a Lean theorem that copied the assumption would be vacuous. The results are
  restated without it: coefficient vectors replace the paper's tracing maps, reference families
  have any finite size, and the sets are called reference hulls.
- *Observation.* The paper's agent observes the state and the successor, so the theorems carry
  the hypothesis of extension point B (default; question D11).
- *Memory.* The current aspiration is a component of the AI player's memory. It is written ℰ, as in
  the paper; the letter E stays reserved for the set of event types
  (default, to be confirmed; register GL-3). The paper's policy draws the action and the next
  memory state jointly, and the memory update (aspiration propagation) is specific to the rule,
  whereas in this framework a policy is a kernel on actions and memories are written by the
  landing kernel, which is part of the model. In general a decision rule is therefore a policy
  plus, where needed, a memory update, on a model augmented by a memory type (task 5.1); a tie
  rule, where the rule has one, is a parameter of the rule (default; question D10). The first
  formalisation uses a deterministic update, obtained by merging the action-aspirations that
  belong to the same action. The aspiration is then a function of the AI player's history of
  states and own actions, the rule is an ordinary history-dependent policy on a model with generic
  perfect-recall memory, and the aspiration is stored as a finite label (the history, or an index
  into the reachable aspirations) with a meaning map into sets (L6) (default; question C26). The
  same question covers whether the propagation rule itself is later written with actions that
  write memory. The core design has a construction for this, a signature whose actions carry the
  memory state to be written (L3); it is not yet exercised (Open (Stage 2, trial of task 2.16)).
- *Instructions.* The paper says that the aspiration set "can be thought of as" an instruction to
  the agent, given once before the episode. That it can arrive through an instruction event of a
  non-AI player is this plan's extension. The guarantee then concerns the total from the
  instruction on, given feasibility there; the paper says nothing about infeasible aspirations
  (question C29).

**A bridge between the two: satisficing active inference.** This bridge is the plan's own; it is
not in the aspiration paper. Classical expected free energy is a convex function of expected
totals. Take the metrics f_{τ,o}(x) = Ω(o | x) at step τ and h(x) = H[Ω(· | x)]; they need the
step index as a component of the state. If every step τ is reached with probability one under
every policy (a fixed episode length T, which is a hypothesis), then E_π f_τ is the predicted
distribution of outcomes at step τ, and G(π) = Σ_τ KL[ E_π f_τ ‖ p̃ ] + E_π Σ_τ h(x_τ). The KL
divergence is convex in its first argument, so {G ≤ G₀} is, for any threshold G₀, a convex
aspiration set in d = T·|O| + 1 dimensions (T steps, |O| outcomes). The set is not a polytope and
needs ℝ. The components f_{τ,o} sum to 1 over o, so the feasibility sets are degenerate by
construction; the theorem takes d = T(|O| − 1) + 1 instead, or makes no assumption on the
dimension. It is the statement of test case 2: for a convex A ⊆ ℝ^d that meets the feasibility set
at x₀ there is a policy whose value lies in A. With A = {G ≤ G₀} this gives a *satisficing* active
inference: whenever G ≤ G₀ is feasible at x₀, some policy attains G ≤ G₀, by mixing actions instead
of moving towards the minimiser of G. The argument covers classical expected free energy only, not
the sophisticated version.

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

Each entry states the decision, its status, and the checkpoint at which it freezes (Section 7). A
paragraph that begins "Proposed amendment" or "Open" is not part of the decision: the decided text
stands until the user has approved the amendment or answered the question (Section 1.5). A
paragraph that begins "Amendment (approved …)" is part of the decision and takes precedence over
the text before it where the two differ. Rulings cited as "ruling n" are those of
`notes/what-belongs-where.md`, Section 1, which `DECISIONS.md`, Section 5, records; the amendments
that cite them were recorded with the batch of 9 and 10 December 2026 (Section 1.6).

1. **Waypoints** (decided). Events are waypoints; sub-moves never are; other agents' events count as
   waypoints for every human, as in the trajectory-power note. *Frozen at Checkpoint 3 (the user,
   25 December 2026; ruling 116) for goals whose steps are single states, on the domains on which
   axioms force it (`checkpoints/CHECKPOINT-3.md`, Section 4); elsewhere a hypothesis that is
   named where it is used. The freeze had been postponed at Checkpoint 1 until the count has been
   characterised from axioms (decision 15; question B4).*

   Sub-moves are not waypoints, but histories record the actions taken in them, and a goal may refer
   to these actions (decision 10).

   Amendment (approved at Checkpoint 0, 3 December 2026; register CO-13): the event that ends a
   model under a terminal hazard (decision 11) is not a waypoint, and the trajectory count at the
   terminal state is 1 (question C25).

   Open (question B4; register DR-7), reformulated at Checkpoint 1 (the user, 3 December 2026):
   every single-level model contains all of its level's players (decision 14), so the question is
   only which events enter the event sequence of a trajectory goal. No per-human parameter is
   introduced: trajectory goals were introduced to remove a parameter (the goal set), and no other
   may take its place. Which events enter is to be derived from axioms on the count (task 3.8); one
   candidate axiom is recursive computability, which the user expects to force that every event
   along a trajectory enters. Both possibilities (every event; a subset derived from the model) stay
   open until then.
2. **Long-term power in continuous time** (decided). With ρ = 1, LP is linear and aggregates over
   time as ∫ e^(−ω_r t) 2^(−η P(x_t)) dt, with the paper's axioms restated for continuous time.
   There are two reasons for ρ = 1. Only then does LP satisfy a Bellman equation (equation (7) of
   the EMPO paper; Section 3.3), which makes it a linear metric. And only then do successive selves
   of the AI player rank lotteries alike, which removes one of the three reasons that the
   dynamic-consistency note finds for the power-law policy to bind its later selves (that note is a
   sketch in which nothing is proved). The time integral is a decision of this framework, not a
   statement of a source: the paper and that note are in discrete time, and the trajectory-power
   note leaves the aggregation over time for coarse steps of random duration outside its scope.
   *Freezes at Stage 7.*
3. **Strategies** (decided). Behavioural strategies are primitive; pure strategies are the
   deterministic case. Still to check: which responsibility measures change when agents other than
   the assessed one may randomise. *Freezes at Stage 1.*

   Amendment (approved at Checkpoint 0, 3 December 2026; register ST-6): the quantifiers of the
   responsibility measures stay pure: a scenario is a pure profile of the other agents together with
   a resolution of ambiguity, and the measures take minima and maxima over scenarios. The
   extensive-form view takes the set of opened movers as an argument; their moves become decision
   nodes, the other movers are closed into chance nodes by their policies, and the degrees of
   responsibility depend on this argument (question C5). The user notes (3 December 2026) that which
   responsibility measures would be affected if the quantifiers also allowed behaviour strategies
   is an interesting theoretical question; it is kept as a research question for task 4.8 (question
   C8), and the quantifiers stay pure meanwhile.

   Checked (task 4.8, 25 December 2026; question C8, option (a)): the library
   `responsibility_theory` compares a tree with the tree in which the decision of an agent outside
   the group is a chance node with positive probabilities (its axiom (OCM), `RF.OCM`). Under strict
   causation (variant 0) the group's backward responsibility stays the same (`clbodm_OCM`). Every
   other measure examined there can rise, already with complete information and over every ordered
   field (`odrsuw_not_OCM_K` for variant 6, and one theorem for each of the others). In the
   smallest example the group goes on instead of stopping, the outsider either hands back or passes
   to a lottery with an even chance of harm, and after handing back the group may take the same
   lottery: the value rises from 1/2 to 3/4 when the outsider tosses a fair coin, because the two
   answers of the outsider, two scenarios before, then count within one. So it matters for
   responsibility whether a modeller describes others by open decisions or by probabilities, which
   is why the extensive-form view takes the set of opened movers as an argument.

   Amendment (approved in rulings 4 and 12; recorded with the batch of 9 and 10 December 2026): the
   decision stays for individual policies: the modeller's own policy and the policies of
   individuals. Added: the behaviour that a modeller believes of the other players is a joint policy
   on the tuple of their information states, which may be correlated (`InfoPolicy`; Sections 4.3 and
   5.2; `notes/model-design.md`, Section 3.2).

   Question C8 (register DR-12), answered with its working default (see "Checked" above): the
   responsibility library, which has pure profiles only, gives the answer to "still to check". When
   a decision node of an agent outside the
   assessed group is replaced by a chance node with positive probabilities, the group's backward
   responsibility never rises under strict causation (variant 0 of Heitzig and Hiller), and it can
   rise under every other measure examined, over every ordered field (for example from 1/2 to 3/4).
   The alternatives are to take this as the answer, or to ask for measures with mixed scenarios,
   which would be new theory for that library (task 4.8); the working default, the first, is used.
4. **Beliefs of AI players in the finite layer** (decided). Exact beliefs; a finite set of priors
   chosen by an initial chance or ambiguity move; memory represented by the observation history or
   by the finite set of reachable beliefs; finite-state controllers only as approximations; under
   terminal hazards, the finitely many events come from the event cut. *Freezes at Stage 5.*

   Amendment (approved at Checkpoint 0, 3 December 2026; register ST-14): the exact belief is
   defined relative to a full policy profile. That it does not depend on the AI player's own policy,
   and is then a function of its memory alone, is proved under the hypothesis that the AI player
   recalls its own play at its decision states. This matters for the hypothetical policies of
   decision 13 and for L9 (question C19).
5. **Ambiguity** (decided). Rectangular ambiguity only; ambiguity over trajectories is encoded by a
   hidden initial ambiguity move; decision rules that choose robust policies use rectangular
   ambiguity directly (Section 5.2). In the finite layer the ambiguity agent is an ordinary mover
   with finitely many actions, each of which selects one distribution (decided on 2 December 2026;
   L10). The encoding by a hidden initial move is a reduction for metrics under fixed policies. For
   responsibility it does not preserve every value: not for variants 0 and 1 of Heitzig and Hiller,
   and not for ambiguity that can react to the group's choice (task 4.6). *Freezes at Stage 4.*

   Amendment (approved at Checkpoint 0, 3 December 2026; register DR-5): rectangularity is defined
   by where the ambiguity moves sit. An ambiguity move may follow a decision as a sub-move of the
   same event, which gives one set of distributions per state–action pair, as the nested-model
   drafts need. In the core a resolution of ambiguity is a policy of the ambiguity agent that may
   depend on the true state (named predicate `AmbiguityObservesState`; Section 5.2); in the
   extensive-form view resolutions are chosen per history, as in the responsibility library, and the
   correctness of the unfolding is stated for that notion. The two coincide on tree-shaped models,
   and for one likelihood of an event determined by states under fixed policies of the others (to be
   proved); for history-dependent quantities such as degrees of responsibility the view states
   bounds (Section 5.2; question B6).
6. **Human models** (decided). One model, as in the EMPO paper: the goal-conditioned policy
   π_h(b_h(x), g_h), extended to utility functions u_h for assistance games (a goal is the special
   case u_h = U_h(·, g_h)). Actual behaviour is π_h at the actual goal or utility function; there is
   no separate behaviour map. The actual goal is an optional state component; models without it use
   the goal average. Visibility of the component is set by the information maps. EMPO needs no
   belief about actual goals and averages with the goal-volume measure induced by Ψ, which is not a
   prior; only in assistance games does an AI player hold a belief about u_h. Goal weights are a
   general function from the goal labels into the scalar field from the start, not only the uniform
   one (decided on 2 December 2026). *Freezes at Stage 3.*

   Amendment (approved at Checkpoint 0, 3 December 2026; register GO-3): two objects are kept apart.
   The *goal weight* is the weight of a goal in the sum over goals of individual power and in
   counts; in the flat case it is 1 for every label, as in the paper's unweighted sum. The
   *goal-averaging measure* is the probability measure, one per state, with which the
   goal-conditioned policies of the other humans are averaged; it is explicit model data, uniform in
   the flat case, and a choice of this framework, not a definition of the paper (Section 5.5;
   question C1).

   Amendment (approved at Checkpoint 0, 3 December 2026; register EM-2): π_h(b_h(x), g_h) stays the
   one human model. The trajectory count is defined by its count kernel and takes an *aiming map* as
   an argument: for each target and each information state (and event type) a policy of the human.
   Where the goal labels include the one-step targets, the aiming map induced by π_h is the
   canonical choice, and that the count is the sum, over all waypoint-sequence goals, of the ζ-th
   powers of their capabilities is a theorem under the stepwise hypothesis (the policy for a
   sequence goal aims at its next waypoint; Section 5.6). The aiming map is thus neither a new
   primitive of the model nor only a derived object (question B5).

   Amendment (approved at Checkpoint 0, 3 December 2026; register EM-3): the embedding theorem of
   Stage 3 is stated under the hypothesis that the paper's joint human policy is a product of
   per-human policies, π_ℋ(s, g) = ∏_h π_h(s, g_h). A correlated π_ℋ, or one in which a human's
   action depends on the other humans' goals, is outside the theorem, or needs a chance sub-move
   that draws a recommendation for each human, hidden from the others (question C1).

   Amendment (approved in rulings 3, 4, 8, 9, 19, 21, 22 and 26; recorded with the batch of 9
   and 10 December 2026): there is no goal average and no goal-averaging measure (rulings 3 and 4).
   The modeller's record of the other players (ruling 9, read "per modeller" by ruling 25) holds two
   believed behaviours, given directly: π_H(g_h), the joint behaviour of the believed players given
   the goal g_h of the human h, and π⁰_H, their joint behaviour that is not conditioned on any goal.
   Both are joint, and no law relates them (rulings 4, 22 and 26). The paper's policy for a whole
   profile of goals is no datum; averaging it is one named way of obtaining the two, and no part of
   a definition (ruling 22). The kinds of goals that have a volume, state-set and trajectory goals,
   carry one, a measure that is not a probability; goals of the utility kind do not (rulings 3 and
   21); the types of goals are common to the strand libraries (ruling 8). For a sequence goal the
   believed behaviour is one joint behaviour for each target, under the named Assumption T (ruling
   19). The amendment GO-3 and the product hypothesis of the amendment EM-3 lapse. Of the amendment
   EM-2, the aiming map becomes the believed behaviour for each aim, a field of the record and no
   argument of the count, and the stepwise hypothesis becomes Assumption T (Sections 4.3, 5.5 and
   5.6; `notes/model-design.md`, Sections 5 and 6).
7. **Scalars** (decided). A generic ordered field in the core; ℝ for metrics that need logarithms
   and real powers; ℚ with natural-number exponents (such as ζ = 2) for computed examples, lifted to
   every ordered field by transfer lemmas. Exact examples for steerability use ζ′ = 1/m and ξ′ = j·m
   with natural numbers m and j, for which 2^(−S_r/ζ′) = 1 + Σ_c (q(c)^(−m) − 1) and
   Σ_r 2^(−ξ′ S_r) = Σ_r (2^(−S_r/ζ′))^j need field operations only, or the limit cases ζ′ → 0 and
   ζ′ = ∞, which need no powers. That the prevention capabilities q are positive is a hypothesis of
   these statements, not a convention for division by zero. *Freezes at Stage 0.*

   Decided by ruling 70 (13 December 2026): reading A, with the factor 1/η on T as well. Formerly
   open (question B1; register S3-1): the user had proposed to put the factors 1/ζ, 1/ξ and 1/(ηρ)
   in front of I_h, P and L; the alternatives are to adopt this with each level built on the
   normalised level below, to adopt it as worded, or to keep the paper's scales (which robot policy
   goes with a normalised L is question B2). Working default, whatever the decision: the exact layer
   over the generic field is stated on the quantities without logarithms, with the natural-number
   exponents listed in Section 3.3, and logarithms and scale factors appear only in the layer over
   ℝ.

   Amendment (approved at Checkpoint 0, 3 December 2026; register WP-2): where a result involves an
   irrational constant, the exact example takes it as a parameter in the field. For example,
   Proposition 7 of the EMPO paper uses e^(β_h), which is irrational for rational β_h ≠ 0, and is
   stated with the parameter b = e^(β_h) (task 3.7; question E5). The user notes (3 December 2026)
   that reasoning about continuity may need the full real line: such statements are made in the
   layer over ℝ, or symbolically over K where they hold there (Section 8.2, rule 4), never by giving
   up the generic field for the definitions.
8. **Code base** (decided). Build on elazarg/GameTheory wherever it fits, as an emerging standard,
   to stay compatible with other people's work. For responsibility (refined on 1 December 2026),
   reuse as much of the existing code of `responsibility_theory` as possible: ideally only import
   lines change and aliases are added, and a few things are renamed only if necessary (Section 8.6).
   If the two libraries need different Mathlib versions, compatibility with GameTheory takes
   precedence over avoiding a few internal changes to the responsibility code (the user's tentative
   preference, 1 December 2026; Section 8.6). The Stage 0 check found that this case does not arise
   at present: GameTheory and the framework are on Lean `v4.36.0` and Mathlib `v4.36.0`, and every
   module that the root file of the responsibility library imports compiles unchanged with these
   versions (L8). Since GameTheory uses Mathlib's `PMF` with values in ℝ≥0∞ while the core is over a
   generic field, bridges into GameTheory's types are stated for real scalars. *Freezes at Stage 0.*

   Amendment (approved at Checkpoint 0, 3 December 2026; register DR-4): "build on GameTheory
   wherever it fits" is read as follows. GameTheory is a Lake dependency that only a separate bridge
   library imports (Section 7.3); `Core/` imports neither GameTheory nor the responsibility library.
   A bridge theorem into GameTheory's types holds for real scalars, discount rate 0, a fixed start
   state and resolved ambiguity; it covers probability laws and expected values at rate 0, and count
   kernels and occupation kernels have no image. The target for sequential models is GameTheory's
   `FOSG.Game`, never its `Stochastic.Game`, which has no terminal states. The reason is that no
   type of GameTheory that carries a probability law can occur in a definition over a generic field
   (question A2, answered 3 December 2026; Section 7.3).

   Amendment (approved in rulings 4 and 12; recorded with the batch of 9 and 10 December 2026): the
   views and bridges are about profiles. That the behaviour is uncorrelated becomes a hypothesis of
   every bridge, and "discount rate 0" becomes "the weight 1 on every move"; the occupation kernels,
   which had no image, are no longer data of a model (rulings 1 and 7; L16; `notes/model-design.md`,
   Section 3.5).
9. **Groups of agents** (decided). Information maps per agent (product information); sharing
   information only through explicit message actions. *Freezes at Stage 4.*

   Amendment (approved at Checkpoint 0, 3 December 2026; register ST-7): "product information" is
   read as follows. Each member's policy reads only its own information map; a group strategy is the
   tuple of its members' policies; nothing is pooled without message actions. Which positions a
   group cannot tell apart is a separate parameter of the extensive-form view, the group-information
   model: by default the information set of the member who acts (the library's `ownerInfo`, the
   model of the responsibility paper), with the library's `groupRecall` as the named alternative.
   Product information is not claimed for the responsibility strand (question C7).

   Amendment (approved at Checkpoint 0, 3 December 2026; register HX-8): the decision is to say what
   a message action can and cannot do, in particular whether messages are costless and whether they
   are verifiable; at present neither is fixed (question C20).

   Amendment (approved in ruling 4; recorded with the batch of 9 and 10 December 2026): the text
   stays; its scope is individual policies. The behaviour that a modeller believes of the other
   players is a joint policy that reads the tuple of their information states (decision 3; Section
   5.2).
10. **Goal types** (decided). Reach goals (sets of states, attained at the first visit, as in the
    EMPO paper) and waypoint-sequence goals (trajectory goals) are both supported from the start
    (decided on 2 December 2026; Version 1 deferred reach sets). Trajectory goals and prevention
    goals are cylinder sets of event histories; undesired outcomes of responsibility are sets of
    histories, not goals; assistance games use utility functions. Goals are labels with a meaning
    map. The meaning of a label is a set of states, a sequence of cells, or in general a set of
    finite history prefixes (prefixes are not yet in the design; Open (Stage 2, trial of
    task 2.2)), and it is attained at the first hit: at the first visit to the set of states, or as
    soon as the history has a prefix in the set. A set of complete histories is not a meaning,
    because it does not fix the time of attainment. Histories record the actions taken, and a
    meaning may refer to them. Goals about goals are allowed; the special goal types and the
    circularity caveat of Section 5.5 apply; Ψ must also weigh goals about goals.
    *Freezes at Stage 3.*

    The rule that goal labels are fixed before the state space (Section 5.5) concerns stored goal
    labels, such as actual goals. It needs no exemption for goal types that are canonical in the
    state space: the trajectory count is defined by its kernel, without labels, and the type of all
    finite sequences of states occurs only as an index type inside the theorem that the count is a
    sum over all trajectory goals (Section 5.6). How an actual goal that is a trajectory goal is
    stored in the state stays open (default; question B5).

    Open (question C11; register ST-2): a prevention goal constrains the robot's actions, which
    belong to sub-moves and are not waypoints, and equation (11) of the steerability note, its
    formula for the capability, is the probability of the goal only if the robot's action is a
    function of the state or does not influence the successor. The readings are (i) robot actions
    that are a function of the state, (ii) a state that records the action the robot has just drawn,
    and (iii) the note's simultaneous step, with equation (11) under a hypothesis; the working
    default is (iii) (Section 5.5).

    Amendment (approved in rulings 8 and 21; recorded with the batch of 9 and 10 December 2026): a
    utility function is one kind of goal, in the common base type of goals (`GoalFamily`) and
    without a volume. The prior over utility goals is a probability and belongs to `CIRL`. A human's
    own discounting in an assistance game sits inside such a goal: it is neither a parameter of a
    metric nor part of the world model (Section 5.5; `notes/model-design.md`, Section 5.1).
11. **Horizons** (decided). Terminal hazards; the rank comes from an event cut with the error bound
    of Section 5.3; a discretised clock only where a deadline matters. The only law on the rank is
    r(x′) < r(x) for the state x′ after a move from x; pre-event states need no rank; the purpose of
    the rank is finiteness (decided on 2 December 2026; L7). The error bound is for bounded metrics.
    In the finite layer it has a geometric form: a cut after n events changes a value by at most the
    range of the metric times q^(n+1), where q < 1 is the largest probability that another event
    comes before the end; the forms with event intensities and with the Poisson distribution are
    derived from it in the measurable layer (task 7.4). Counts are not bounded and have a bound of
    their own, which is still to be proved (task 1.10). *Freezes at Stage 7.*

    Amendment (approved at Checkpoint 0, 3 December 2026; register CO-13): for trajectory counts,
    the termination event of a terminal hazard is not a waypoint and the terminal count is 1
    (decision 1). A hazard at a constant rate λ_∂ then acts on a count exactly as extra discounting:
    the count with the hazard is the count at the discount rate ω_h + λ_∂ (a derivation made in
    Stage 0, to be proved; question C25).

    Amendment (approved in rulings 1 and 38; recorded with the batch of 9 and 10 December 2026): the
    sentence on the hazard is restated for weights, with its hypotheses. A hazard that ends the
    world at the rate λ_∂ acts on the kernels between waypoints, on capabilities and on counts as a
    change of a metric's weight function from (ω, χ) to (ω + λ_∂, χθ), where χ is the metric's
    factor function and θ(d) = e^(−λ_∂ d) is the probability that the hazard does not strike within
    the time d; it does not act so on the discounted length of a step. The hypotheses are those of
    Section 5.3: the model with the hazard is a game form (sufficient: `DrawOnly`, or a survival
    that does not depend on the source state); the new terminal state lies in no target and in no
    cell, has Ψ = 0 and the capability 0; and the weights at (λ_∂, θ) lie in [0, 1]. Piece by piece
    this is proved in the library (`hazard_piece`), law by law and move by move it is checked;
    those two proofs are still to be done (question C25; `notes/model-design.md`, Section 2.9).
12. **Post-event kernels** (decided). The general post-event kernel only. What an agent has observed
    is part of the state and is read by its information map; likelihoods are derived conditional
    probabilities where a theorem needs them. *Freezes at Stage 1.*

    Section 4.2 and L4 call this kernel the *landing kernel* (default; question D12).
13. **Power under a policy model of the AI players** (decided). General: power is evaluated under a
    policy model of the AI players that is a function of the power metrics, actual or hypothetical
    (Section 5.6). The robot-policy basis is part of the metric at two places (ruling 63): in
    capability and in the aggregation of P in L, each with the candidates passive, planned,
    adversarial, switching and others; the paper's form is "planned" in both. Commitments are a
    separate device: a commitment is a state component that restricts availability (L3). The
    guarantee of Dima et al. (2025) needs a policy model that does not depend on the AI player's
    aspiration. *Freezes at Stage 3, revisited at Stage 8.*

    Amendment (approved at Checkpoint 0, 3 December 2026; register EM-6): a decision rule is a
    total, single-valued map from the values of the available actions to a distribution over them,
    and its tie rule is a parameter of the rule, not of the core. For β_r = ∞, which the EMPO paper
    uses without a tie rule, the default is the uniform distribution on the actions with the largest
    Q_r (with weighted actions: weighted by volume; ruling 64), which is the limit of the rule;
    under this hypothesis the joint backward induction of this decision has exactly one solution
    (question D10).

    Amendment (approved at Checkpoint 0, 3 December 2026; register HX-5): a decision rule consists
    of a policy and, where the rule needs it, a memory update, on a model augmented by a memory type
    (Section 5.11; task 5.1); the aspiration rule is the first example (question C26).

    Settled (ruling 74 (c); question E4; register EM-1): the hypothetical policy model "one that
    might turn harmful" of Section 5.6 is the switching basis of rulings 63 and 69; neither
    sign-flip form (the EMPO paper's sentence, the dynamic-consistency note's reading) is defined.

    Amendment (approved in rulings 9, 17 and 25; recorded with the batch of 9 and 10 December 2026):
    each modeller, the analyst and each AI player, holds its own models (rulings 9 and 25). A robot
    models other robots as it models humans, and it may not be sure which agents are humans (ruling
    17).

    Open (the reading of ruling 17, to be confirmed; `notes/model-design.md`, Section 0): in a
    modeller's model the open policies are those of the modeller's own movers, the argument of its
    metrics, and every other player's behaviour, human or robot, is believed and stands in the
    modeller's record (Section 4.1, "Modeller; own movers; believed players"). For the analyst the
    own movers are those whose policies the analyst varies; in the Round domain this is the one
    robot. Working default: this reading.
14. **Analyst, AI players and non-AI players; hierarchical models** (provisional, 1 December 2026).
    Sections 5.9 and 5.10. *Levels and maps freeze at Stage 6; the representation of codes freezes
    at Stage 5, where it is first used, and interpretation maps freeze at Stage 8 (register HX-4;
    both done, Checkpoints 5 and 8). Levels and maps are replaced by families of models of partial
    scope with links (Section 5.9); their first design is in Lean since 25 December 2026 (task 6.1),
    not frozen.*

    Open (question C22; register HX-1): the hierarchy of Section 5.9 (global levels, total state
    maps, one option per coarse action) does not express the nested-model drafts (local sub-models
    beneath single state–action pairs, a set of implementations per coarse action, containment
    between levels). The alternatives are (a) to add local refinement to Section 5.9, (b) to keep it
    and treat nested models as flat models with ambiguity moves and a refinement relation, and (c)
    to add action aggregation as a fourth reduction; the working default is (b) until Stage 6, and
    nothing of this decision freezes before then.

    Amendment (approved in rulings 9 to 11, 13 to 18 and 23 to 25; recorded with the batch of 9
    and 10 December 2026): these rulings are recorded with this decision (rulings 13 to 18 and 23 to
    25 also in `DECISIONS.md`, Section 5). In short: each modeller holds its own models, and the
    analyst's finest model is taken as reality (rulings 9 and 25); each robot may use its own
    decision procedure, combining metrics, some of which may read its whole family of models (ruling
    10); several models that overlap only in parts of reality must be natively possible, and a model
    is a summary of a part of reality, described by which part it covers and how coarsely (rulings
    11 and 13); nothing is built before the basis is right (ruling 14); the types put no constraint
    between two models of one modeller, with consistent and contained as named special cases (ruling
    15); the numbers at the blind spots of a model are not in the model (ruling 16); a robot models
    other robots as it models humans (ruling 17); a coarse model may contain assumed behaviour, but
    none at its own decision points, and what it does not resolve is folded into its chance laws and
    durations or into ambiguity (ruling 18); the belief about the present state is a separate item
    of the modeller's state (ruling 23); the law of where a narrower model is entered belongs to the
    link between the two models, and no rule for ambiguity is fixed (ruling 24). Question C22 and
    its working default are overtaken (rulings 11 and 13 to 16): Section 5.9 is designed anew at
    Stage 6.

15. **Characterisations and named hypotheses** (decided, 3 December 2026). Axiomatic
    characterisation is a main activity of the project, not an optional one. Each characterisation
    is split into three parts: *sufficiency* (the functional form satisfies the axioms), stated over
    the generic field in log-free form with natural-number parameters and instantiated at ℝ;
    *independence* (dropping an axiom admits another form), by concrete counterexamples over ℚ
    lifted to every field; and *necessity* (the axioms imply the form), over ℝ. Over ℝ, sufficiency
    and necessity together give the equivalence. Necessity is not attempted over a generic field: in
    a non-Archimedean field the functional equations behind it have further continuous, strictly
    increasing solutions (for example x ↦ x + c·(coefficient of ε⁰) on ℝ((ε))), and an Archimedean
    ordered field embeds into ℝ. Well-established, widely used theorems (for example the von
    Neumann–Morgenstern theorem, Debreu's additive separability, the representation of
    quasi-arithmetic means, the solutions of Cauchy's and Pexider's equations under monotonicity)
    enter as *named hypotheses* (rule 8a of Section 8.1): they are replaced by Lean proofs only if
    resources remain at the end of the project. The same holds for the steerability note's
    characterisation of the fleet aggregate F (question C14) and, where they arise, for
    characterisations of the other strands. *Freezes at Stage 0.*

16. **Axioms first; domains** (decided, the user, 3 December 2026: axioms first, and domains, which
    the user proposed. Provisional: how a domain is written in Lean). In every strand the axioms are
    stated before any formula of a metric. A level of a metric first exists as an *abstract object*,
    a function of models without a formula, and the axioms are predicates on abstract objects. A
    formula enters the library in one of two roles: as a *candidate*, a row of a verdict matrix that
    records which axioms it satisfies, or as the form that a characterisation (decision 15) selects;
    its docstring says which. No formula is adopted as the metric: the project forms a theory, a paper
    discusses the pros and cons of its variants, and society chooses among them (ruling 109). The formulas of Sections
    3.3, 5.4, 5.5 and 5.6 are those of the sources: they say what the core must be able to carry,
    which Stage 2 tests (task 2.1), and they are candidates. The levels of the power metrics are
    treated in the order of their chain: GAC, IP, PP, TP, LP.

    Every axiom and every characterisation is stated for a *domain* (Section 4.7): a class 𝒟 of
    models, each with the data the metric reads. An axiom has the form "for all models in 𝒟, …", and
    a characterisation the form "if Φ satisfies the axioms on 𝒟, then Φ agrees with the form F on
    𝒟". Work begins on a small domain and changes it step by step, mostly by widening. The Round
    domain of the power strand is the EMPO paper's setting under its coverage condition (discrete
    time with steps of equal length, a state that everyone observes at each step, many humans and
    one robot, finite and acyclic, goal sets that cover the states); it is a class of event game
    forms with their goal and policy data, not a model type beside the core. A discount factor is
    neither a datum of its models nor a parameter of the domain (the user's ruling, 3 December 2026;
    Section 4.7). Three points belong to the plan of every level. (a) Let 𝒟 ⊆ 𝒟′. An axiom on 𝒟′
    that quantifies only universally over models implies the same axiom on 𝒟, provided the axiom's
    operations do not lead out of 𝒟. A characterisation on 𝒟 determines an object on 𝒟′ only on 𝒟. A
    characterisation on 𝒟′ gives none on 𝒟, because an object on 𝒟 that satisfies the axioms there
    need not extend to 𝒟′. Each domain therefore needs its own theorem, and a changed domain comes
    with a *compatibility axiom*: on the common part, the new object is the old one. (b) An axiom
    that applies an operation presupposes that the operation does not lead out of 𝒟. That it does
    not is a statement to be proved, and it is stated with the operation. Where it fails, the axiom
    holds only for the models whose image stays in 𝒟, which is a weaker axiom, and the report says
    so. (c) A necessity proof solves a functional equation on a set of value profiles. Its
    conclusion concerns only the profiles that models of 𝒟 realise, and the proof needs enough of
    them: a set that is closed under the operation of the equation and on which the solution theorem
    applies. The lemmas that provide such a set are *realisation lemmas*; where they fail, the
    result is stated for what is realised, or the gap is reported.

    Provisional: how a domain is written in Lean, as a predicate on event game forms with their goal
    and policy data, or as a type of its own with an interpretation map into these, whose range is
    the domain. The trial of task 2.1 writes the paper's setting both ways, and Checkpoint 2 fixes
    one by the criterion of question 13 of Section 10; the user has left this choice to the project
    (3 December 2026). *Freezes at Stage 3; the representation of domains at Checkpoint 2.*

    Amendment (approved in rulings 2, 20 and 38; recorded with the batch of 9 and 10 December 2026):
    a domain is a set of pairs of a world model and the modeller's record of the other players, and
    a model of the Round domain carries durations: the move that ends a round has the law `fixed 1`,
    the duration 1, and the moves before it the law `none` (Section 5.6; `notes/model-design.md`,
    Sections 2.11 and 8.2).

    Found in step 8 of the batch (`notes/model-design.md`, Section 11.1, item 21; question 15 of
    Section 10): the Round domain as a predicate is not closed under the product of two models as
    defined. The product of two signatures has pairs of movers. A pair that mixes the roles, such as
    a human of one component with the robot of the other, is a player of the product that never
    moves, and its information changes at a sub-move that it does not own as soon as a human's
    information state records its own sub-move (design principle 1 of Section 5.1). This contradicts
    the clause of the predicate by which nobody but the owner of a sub-move learns from it; a
    counterexample was proved in the trial as it stood then (then `SyncExample.syncProd_not_hidden`,
    which went with that product). Alternatives: (a) ask
    the clause of the robot and the listed humans only; (b) form the product along a matching of the
    movers, the robot with the robot and the humans in their listed order; (c) leave both and state
    the axioms about products on the Round domain as a type, where the product is not affected.
    Recommended: (b). Decided (the user, 10 December 2026; ruling 39): (b). The product has the
    movers of the first component, and no player of it is a pair that mixes the roles. Applied on
    the same day: the specification (`notes/model-design.md`, Sections 8.3 and 8.4) and
    `Trial/Power/Operations.lean` have this product. Proved in the trial: the clause holds for it
    (`IsRound.prod_hidden`), and the product of two members is a member (`IsRound.prod`), for a
    matching that sends the robot to the robot and the listed humans to the listed humans in order
    and under which the owners of simultaneous draws are matched. For the movers of the kind chance
    the last is a hypothesis of its own, because the predicate admits several of them.
17. **Libraries** (decided, the user, 3 December 2026: the strand libraries and their two parts; the
    library `Models`, which the user proposed; and the answers to questions 11 and 12 of Section
    10). The framework has three layers. (1) The core, `Core/` (Sections 5.1 to 5.4; Section 4.7):
    finite distributions, the linear core, the evaluator, and the event game form with behaviour and
    path laws. (2) `Models/`: every type of model other than the event game form, with the
    constructions that relate it to the event game form (special cases, classes of models and views;
    Section 5.8), hierarchies of models, and the model-like data that metrics read, that is, goal
    labels and meaning maps, the humans' policy models, the memories and model codes of AI players,
    domains (decision 16) with the EMPO paper's setting as the first, and the operations on models
    that axioms speak about. (3) One library per strand: `Power`, `Steerability` and `CIRL`
    (assistance games; CIRL is their technical name), next to the reused `Responsibility`; the
    strand of a later stage gets a library of the same form when its stage begins (Section 7.3 names
    `ActiveInference` for Stage 9). Each strand library has two parts: `Axioms` (abstract objects,
    axioms, and what the axioms imply: necessity, independence, impossibility) and `Metrics`
    (formulas, as candidates or as selected forms, with their sufficiency proofs and consequences).
    Imports go downwards only: `Models/` imports the core; a strand library imports `Models/` and
    the core, and another strand library only where Section 7.3 says so; a source check enforces
    this. A quantity that two strands read belongs to `Models/`, under a name that belongs to
    neither strand.

    All declarations stay in the root namespace `SafeAgents`; those of a strand library are in
    `SafeAgents.Power`, `SafeAgents.Steerability` or `SafeAgents.CIRL`; existing declarations keep
    their names. A library is a folder of the one Lake library `SafeAgents` with a root file of its
    own, so that module names and namespaces agree and one build, one gate and one audit cover it
    (the user; question 11 of Section 10). The files that import GameTheory
    stay in a Lake library of their own (Section 7.3). Files of `SafeAgents/` import single modules
    of `Responsibility` and `RevealingGoals`, which the default build then compiles (amended with
    merge batch 75, 26 December 2026). The event game form stays in the core, in `Core/Fin`, and
    every other type of model goes into `Models/` (the user; question 12 of Section 10); what
    freezes at Checkpoint 2 is the folder `Core/` as it then stands, and the word "core" keeps one
    meaning. Which planned modules define types of models is this plan's reading (default; Section
    7.3). The existing files move in one batch (task 2.18), and no file moves before or outside it.
    *Freezes at Checkpoint 2.*

    Amendment (approved in ruling 8; recorded with the batch of 9 and 10 December 2026): the types
    of goals and of the believed joint behaviour are common to the strand libraries and are no part
    of `Power` alone. The list of what moves to `Models/` (task 2.18) names the new types of the
    batch: the world model with its importance measure, goal families and goal sets, the modeller's
    record of the other players and the inputs at blind spots (`notes/model-design.md`, Sections
    5.7, 6.5 and 10.4).

### 6.2 Lean representation choices (fixed in Stage 0)

These are the choices that, like ℚ versus a generic field in `responsibility_theory`, would touch
every file if they were changed later. Each had a proposal in Version 1 of this plan. Stage 0 has
confirmed or replaced it in task 0.5, where the finite core was designed as Lean files that compile
with Lean `v4.36.0` and Mathlib `v4.36.0`: the compiled sketch (Appendix A; since Stage 1 in
`SafeAgents/`; nine files, without `sorry` and without added axioms), from which Appendix A quotes
the main declarations. The result is recorded here in short: the decision, with the Lean names of
the sketch (namespace `SafeAgents`), the main reason, the main alternative that was rejected, and a
test that could refute the choice, with the task that runs it. `DECISIONS.md` holds the full
version, with all reasons, measurements and risks.

An item with the status "fixed in Stage 0; tested by the trial definitions of Stage 2" stands unless
its test fails; Checkpoint 2 reports the results (Section 9.2) and freezes the core interface. L10
to L16 are choices that the design had to make and that Version 1 did not name. L8 and L17 rest on
the notes on the two libraries and on measurements of Stage 0. L9 stays open. In this section a
*label* is the pair of an event type and the information state of its owner, and the *menu* of a
label is its list of available actions. The eight questions that the core design puts to the user
are marked "Open (core-design question n)" at the item they concern, each with its default, and
`DECISIONS.md` lists them together. A requirement of this plan that the sketch does not meet yet is
marked "Open (Stage 1)" or "Open (Stage 2, task …)", with the design's deferral where it gives one.

- **L1. Finite distributions** (fixed in Stage 0; tested by the trial definitions of Stage 2). Two
  layers. The reference is `Meas K α := α →₀ K` (Mathlib's finitely supported functions), with
  kernels `Kern K α β := α → Meas K β`; every statement about measures, kernels, the linear solver,
  lumping and elimination is made there, with `=` as equality. The data and computing form is the
  weighted list `FinDist K α` (field `entries : List (α × K)`): the fields of a model, the profiles
  and the kernels derived from them are such lists. Its denotation `FinDist.toFinsupp` commutes with
  the operations, one agreement lemma each, and expectation (with values in a module over the
  scalars) and mass agree (`expect_toFinsupp`, `mass_toFinsupp`). No theorem states an equation
  between lists; an equation between kernels of a model is one between denotations, decided by
  `equivB` (`equivB_iff`). The laws (non-negativity, `IsProb`, `IsSubProb`) are separate predicates
  on both layers, as well-formedness is in `responsibility_theory` (`GTree.WF`, with the lemmas
  `GTree.wf_decision_iff`, `GTree.wf_chance_iff` and `GTree.wf_ambiguity_iff`), so that one carrier
  serves probability, sub-probability and count kernels. Lists have a computable support (`support`,
  `normal`), which the extensive-form view needs (default; question D7). *Reason.* The theory needs
  true equality (with lists up to an equivalence relation every operation needed a congruence
  lemma), and models need data that Lean's kernel evaluates without an enumeration of the states.
  *Rejected.* Lists alone or up to an equivalence relation; a computable quotient of lists; a
  function on a `Fintype`; Mathlib's `Convexity.StdSimplex`, which bundles the laws and is
  noncomputable. The framework's types are a deliberate deviation from Mathlib, connected to it by
  bridges (L16; task 1.11), and nothing is built on the deprecated function-valued `stdSimplex`.
  *Test.* The hierarchy trial (task 2.9: at least 30 fine states; lumping, and elimination in two
  orders) needs, for more than two recursively defined kernels, a list copy whose agreement lemma is
  longer than about ten lines or needs a law; or the belief trial needs measures as components of
  states (task 2.4). Either favours the computable quotient.
  Open (core-design question 1): is `α →₀ K` the reference and the weighted list the data of a
  model, although operations, laws and some kernels then exist on both layers? Default: yes; decided
  again after task 2.9.
  Result (task 2.4, 14 December 2026; `notes/assistance-games.md`, Sections 4.5 and 9): the
  belief trial's half of the test is passed, none of F1 to F4 is met. Beliefs are components of
  states as weighted lists, with decidable equality by entries (`finDistDecEq`, proposed for the
  core); the carrier C1b reaches one belief as two lists (only after `ask`), and its filter is
  tilted along its reachable states (by the kernel, one round), not in general; the limit of the
  kernel checks at n = 8 is memory, for every carrier that evaluates.
- **L2. States and carriers** (fixed in Stage 0; tested by the trial definitions of Stage 2). States
  are an opaque type whose components are read through functions, not a record with fixed fields;
  optional components (actual goals, codes, sensors) are then just more functions. States `X`,
  discount rates `Rate` and scalars `K` are type parameters of the game form `EventGameForm S X Rate
  K`; movers `M`, event types `E`, information states `B` and actions `A` are fields of the
  signature `S : GameSig`, which also carries their decidable equality and is a parameter too.
  Pre-event states have the type `X`. Everything lives in the universe `Type`, without universe
  variables. No definition or theorem of the theory asks `X` for a `Fintype`, an enumeration or
  decidable equality: evaluators, checkers and the view ask for decidable equality on `X`, and only
  the checkers `wfB`, `isPolicyB` and `rankDecreasingB` for an enumeration (L13) (default; question
  D6).
  *Reason.* It is the layout of the responsibility library's tree type `GTree S O K`; models can
  share states or a signature; no universe argument has to be given by hand. *Rejected.* A `Fintype`
  of states, as in Version 1 (no order of the elements; the bijections onto `Fin n` are
  noncomputable); all carriers as type parameters (eight parameters in every statement); a second
  type of pre-event states (every component of a state would be given twice). *Test.* A model with
  thousands of states, with states that are lists or histories, whose well-formedness cannot be
  stated, proved by hand or checked on its reachable states at acceptable cost (the model of the
  test of L15).
  Amendment (approved in rulings 1 and 7; recorded with the batch of 9 and 10 December 2026): `Rate`
  is no longer a parameter of the game form, which becomes `EventGameForm S X K`; a discount rate is
  a parameter of a metric (rulings 2 and 27; Section 5.3; `notes/model-design.md`, Section 2.12).
- **L3. Actions and availability** (fixed in Stage 0; tested by the trial definitions of Stage 2).
  One action type `A` and one type `B` of information states serve all movers. Availability is a
  menu, `menu : E → B → List A` in the signature: a function of the label, which lists the available
  actions in a fixed order; at a pre-event state it is read through the owner's information map
  (`EventGameForm.menuAt`) (default; question D3). This replaces the availability set per state of
  Version 1 and the dependent action types of its Appendix A. The values of the landing kernel at
  actions outside the menu enter no metric (rule 3 of Section 8.1). Goals and contributions that
  refer to actions are functions of whole moves (L14). A commitment (decision 13) restricts
  availability through a state component that shows in the label. `GameSig.withMemory` builds the
  signature whose actions also write a memory (task 2.16). *Reason.* A policy reads only the label,
  so it is well defined by typing; both existing libraries tie actions to information; no statement
  needs a cast. *Rejected.* Action types indexed by the mover or by the event type; availability per
  pre-event state with a law that ties it to information. *Test.* A trial with three or more agents,
  beliefs and a rule that writes memory (tasks 2.4 and 2.16) needs injections or case splits on the
  action type in more than a few statements.
  Result (task 2.16, 12 December 2026; `notes/aspiration.md`, Section 9): `GameSig.withMemory`
  pairs the actions of every move with the memories, so that a menu has |menu| · |mems| entries,
  and a form over it with a chance draw of positive weight is well formed only if there is one
  memory (proved, `GameSig.withMemory_not_wf`); the moves of the other players carry memory too.
  The trial's variant `GameSig.withMemoryFor`, which pairs only the actions of a given set of
  movers, serves: the rule that writes memory is written on it with one projection of moves and
  no case split on the action type beyond the policy. Restricting `withMemory` to a set of movers
  is a change of the core, for the second batch that the note of Checkpoint 2 reports.
  Result (task 2.4, 14 December 2026; `notes/assistance-games.md`, Section 5.3): the half of the
  test is passed. Of the 77 statements of the trial none needs a case split on the constructors of
  the action type, and two split an action of `withMemoryFor` into its parts (the bar is more
  than three).
- **L4. Rates and kernels** (fixed in Stage 0; tested by the trial definitions of Stage 2). A model
  stores the undiscounted pre-event kernel R⁰ (`pre : X → FinDist K (E × X)`), a probability kernel
  from a state to the pairs of an event type and a pre-event state, and, for every discount rate ω,
  a discount weight d^ω(x; e, y) in [0, 1] for each draw (`disc : Rate → X → E → X → K`). The
  discounted pre-event kernel is R^ω = R⁰ · d^ω (`preAt`) and is thus pointwise at most the
  undiscounted one. A model also stores an occupation kernel O^ω per rate
  (`occ : Rate → X → FinDist K X`), with non-negativity as its only law, a rate-free landing kernel
  (`land : E → X → A → FinDist K X`) and a waypoint flag per move (`wp : E → X → Bool`). `Rate` is
  an opaque type without a distinguished rate 0. A state is terminal when no pre-event draw is
  listed (`isTerminal`); for a well-formed model this is the same as no outgoing mass, and the test
  needs no decidable equality on the scalars. *Reason.* Path laws, the normalisation law,
  responsibility and the truncation bounds need the undiscounted kernel, and total mass one can hold
  only there. *Rejected.* One discounted kernel per rate, as in Version 1, with a distinguished
  rate 0 (two more laws, and a division for the ratio); terminal states through the computable
  support (decidable equality on the scalars in every metric). *Test.* A trial of trajectory power
  with holding times (task 2.1) needs a rate that changes the support, or reads the occupation
  kernel in a way that needs a law relating it to R⁰ and d^ω; the measurable layer must be able to
  share this shape (task 2.11).
  Open (core-design question 2): is "no pre-event draw listed" the definition of a terminal state,
  so that a model must not list a draw of weight zero at a terminal state? Default: yes.
  Amendment (approved in rulings 1, 2, 7, 16, 20 and 38; recorded with the batch of 9 and 10
  December 2026): the choice is replaced. A world model stores the undiscounted pre-event kernel R⁰
  (`pre`) and, for every move, the law of its waiting time (`hold : Move S X → WaitLaw K`; Section
  5.3); no discount weight (`disc`, `preAt`) and no occupation kernel (`occ`). A duration is a
  number that is not negative, and no model has a time unit (ruling 38). Discounting is the
  metric's: the machinery takes from the metric what its rate rule and the laws give, and at a step
  where the metric's formula has an input (ruling 16) a contribution and a landing kernel
  (`notes/model-design.md`, Sections 2.5 to 2.7 and 7.2). Core-design question 6 lapses: the
  occupation kernel goes.
  Open (`notes/model-design.md`, Section 11.1, items 1, 2, 9 and 10): where the duration of an event
  sits, how the machinery takes the discount, whether durations get a type of their own, and where
  the discount sits. Working defaults: on the move that ends the event; a weight for each move,
  which the metric computes from the law of the move; durations in the field of the values; the
  discount the metric's rule for each person and state (`DiscountRule`), with the factor function
  given beside the rate where the scalars have no exponential.
  Result (task 2.11, 14 December 2026; `notes/measurable-layer.md`; ruling 87): the second half of
  the test is passed, the measurable layer shares the shape with the law of the waiting time per
  whole move, with the qualifications of ruling 87 (the path law is untested).
- **L5. Values** (fixed in Stage 0; tested by the trial definitions of Stage 2). The linear solution
  operator `linSolve rank c k : X → V`, for a kernel `k : Kern K X X` of the reference layer, has
  values in a module over the scalars (`[Semiring K] [AddCommMonoid V] [Module K V]`), so that
  vectors of metrics need no second implementation; it is an instance of the recursion of L12, and
  its rank law `RankDecreasing` is stated on the support of the kernel. Proved: the defining
  equation, uniqueness, additivity, homogeneity, monotonicity in the constant (`linSolve_mono`),
  transfer (`linSolve_mapK`), and exact lumping (`linSolve_lump`), elimination (`elimination`) and
  its transitivity (`elimKernel_trans`) as equations. The generic ordered field stays the standing
  setting. The solution, its uniqueness and the elimination formulas need no subtraction and are
  stated for a semiring of scalars, which covers count kernels and sub-probability kernels; order
  assumptions enter only in the monotonicity lemmas (default, to be confirmed; register DR-11). Sets
  of values get their own operator (extension point B; L12). *Reason.* One definition covers vectors
  of metrics and kernels that are not probability kernels, and on the reference layer lumping and
  elimination are equations. *Rejected.* Matrices with an inverse (they need a ring and a finite
  index type, and do not evaluate); a solver on lists as the reference. *Test.* A metric of Stage 2
  that is not of the form V = c + KV with a rank law, such as the recursion of long-term power for
  ρ = 1 (task 2.1). The solver does not evaluate; values of examples come from L15.
  Open (Stage 1): non-negativity of the solution, monotonicity in the kernel K, and transitivity of
  elimination for the constant, which the design defers.
- **L6. Labels and meaning maps** (fixed in Stage 0; tested by the trial definitions of Stage 2).
  Goals, utility functions and models are referred to by labels (or codes) with separate meaning
  maps; models are never stored directly inside states. An aspiration is stored in the same way, as
  a finite label with a meaning map into sets (default; question C26). The game form does not
  mention goals. Goal labels `Γ` with their meanings and weights (`GoalSpec Γ X K`, with
  `meaning : Γ → Meaning X` and `weight : Γ → K`), the goal-conditioned policies (`GoalPolicy`, one
  profile per goal label) and the aiming map (`AimPolicy`, one profile per next target) sit above
  the core, and a metric takes the meaning as an argument. A meaning is a reach goal
  (`Meaning.reach`, a decidable set of states) or a waypoint-sequence goal (`Meaning.waypoints`, a
  list of cells to be visited in this order at successive waypoints). Their capabilities, `gac`
  (1 at a state in the goal, the start state included; otherwise the first hit at a waypoint move)
  and `seqCap` (a linear system on pairs of a state and the number of
  cells passed), are linear metrics with a continuation value read at terminal states only;
  `capability` maps a meaning to its metric. The rule that labels are fixed before the state space
  concerns stored labels and needs no exemption (default; question B5). Theorems that evaluate the
  model named by a code assume a well-founded order on codes
  (default, to be confirmed; register HX-4). *Reason.* The core stays unchanged when goal types are
  added; the number of cells passed, unlike the list of remaining cells, has decidable equality, so
  the evaluator of L15 applies. *Rejected.* Goals as sets of complete histories (they fix no time of
  attainment); goal components as fields of a state record; the remaining cells as a component of
  the state of the waypoint-sequence metric. *Test.* A waypoint-sequence metric of the
  trajectory-power trial that is not a linear system on states and numbers of cells passed, for
  example with cells that depend on the path (task 2.1); prevention goals, which refer to actions
  (task 2.2).
  Open (Stage 2, task 2.2): meanings that are sets of finite history prefixes (decision 10), such as
  prevention goals, which refer to actions, are not in the sketch; the design defers the prevention
  capability to the steerability trial.
  Open (Stage 2, task 2.1): the weight w of Section 5.5, a function from the states into the
  scalars, is not stored by the sketch, whose weights are on goal labels only.
  Result (task 2.1 (a), 3 December 2026): the trial stores it beside the game form, in the record
  `PowerData` of `Trial/Power/Data.lean`, with the humans, the AI players, the goal labels of each
  human, the goal-averaging measure and the goal-conditioned policies; `GoalSpec`, `GoalPolicy` and
  `AimPolicy` are reused unchanged.
  Amended by step 8 of the batch: `PowerData` is gone; the record of the other players
  (`HumanModel`, `SafeAgents/Models/Humans.lean`) and the world model
  (`SafeAgents/Models/World.lean`)
  replace it, and the weight w is Ψ/p₀ (`notes/model-design.md`, Section 4.2).
  Open (core-design question 5): does landing in the goal after a sub-move count as a hit? Default:
  no; after the start state only waypoint moves count as visits (decision 1). Separately, the
  capability at a start state in the goal is 1, the indicator at the start state (Section 5.5).
  Amendment (approved in rulings 3, 8, 19 and 21; recorded with the batch of 9 and 10 December
  2026): `GoalSpec` with its `weight` becomes `GoalFamily` (carrier, meaning, aims), common to the
  strand libraries, and `GoalSet` adds the volume, for the kinds of goals that have one. The
  believed behaviour is joint and indexed by aim labels; the aiming map is believed behaviour, a
  field of the modeller's record, and no argument of a metric. `GoalPolicy` and `AimPolicy` go, and
  `seqKernel` and `seqCap` take legs (`notes/model-design.md`, Sections 5.1 to 5.3 and 5.7). The
  goal-averaging measure of the result of task 2.1 (a) goes without a successor (ruling 3).
  Amendment (ruling 40, 10 December 2026; met in step 8 of the batch): nothing uses `GoalSpec`,
  `GoalPolicy`, `AimPolicy` and the `capability` built on the last any more, but they are still in
  `Metrics/Goals.lean`, and the note of Checkpoint 1 cites `capability_mapK`. They stay until the
  move of task 2.18, which splits that file (the user: "2 keep"). Nothing new is built on them.
  Since task 2.18 they are in `Models/Goals.lean`, with `capability` in `Power/Metrics.lean`.
  Open (`notes/model-design.md`, Section 11.1, items 5, 7 and 13): how the record serves goals of
  every kind, how the boundary values of a sequence goal are represented, and the carrier of a goal
  family. Working defaults: a record generic in the type of its goal families; a function of the
  state and the number of cells passed; a predicate.
- **L7. Laws as predicates** (fixed in Stage 0; tested by the trial definitions of Stage 2). No law
  is built into a type. The laws of a model are stated on its data with the proposition
  `FinDist.Charges d a` ("`a` is listed with a non-zero weight"), which needs no decidable equality,
  and every clause about a transition concerns charged draws only. The propositions are the
  reference, and the laws of `WF` and of profiles have Boolean checkers with agreement lemmas
  (rule 2 of Section 8.1): `wfB_iff`, `isPolicyB_iff`, `isProbB_iff`, `rankDecreasingB_iff`,
  `noAbsentMindednessB_iff`, and `mem_histories` for the list of histories; `PerfectRecall`,
  `TreeShaped`, `InstantSubmoves` and `WaypointBeforeEnd` have none yet (Stage 1, where needed).
  Well-formedness of a finite event game form is one predicate, `EventGameForm.WF`, with eight
  clauses: non-negative pre-event weights; total mass one of the undiscounted pre-event kernel at
  every state that is not terminal (normalisation is required there only); discount weights in
  [0, 1]; non-negative occupation weights; non-empty menus without repetitions; a single action for
  chance; landing kernels that are probabilities at the actions of the menu; and the rank law
  (`RankLaw`). The rank law is the only law on the rank: r(x′) < r(x) for the state x′ after a move
  from x, on transitions of non-zero weight of the undiscounted kernels; pre-event states need no
  rank. Outside well-formedness are named predicates, which a theorem assumes where it needs them,
  on the histories from a start state `x₀` (default; question D8): that a profile is a policy
  (`Profile.IsPolicy`; L11); the label condition `NoAbsentMindedness who x₀`, which asks only that
  the labels of the decision moves (moves with at least two actions) of the players in `who` do not
  recur, and nothing of chance, the ambiguity agent, forced moves or closed players; recall at
  decision points (`PerfectRecall`); `TreeShaped`; `InstantSubmoves`; and `WaypointBeforeEnd`.
  *Reason.* One type of kernels serves all uses, each view states exactly what it assumes, and only
  checkers and evaluators need decidable equality on the scalars. *Rejected.* Laws through a
  computable support; laws on the denotation only (the checkers would not be complete); recall
  inside well-formedness (it would exclude models that the responsibility library accepts). *Test.*
  A construction of Stage 2 that creates cancelling or zero-weight entries, so that well-formedness
  fails for a model whose denotation is lawful, such as the eliminated model of the hierarchy trial
  as an event game form (task 2.9); a view or bridge that needs a law which well-formedness does not
  state (tasks 2.3 and 2.14).
  Result (task 2.14, 3 December 2026): the bridge into GameTheory needs no further law. Its
  structures ask for a transition law and a legal joint action at every state that is not terminal;
  with the pending moves that no draw produces declared terminal, the clauses of well-formedness on
  charged draws give every proof field (`Trial/GameTheoryBridge.lean`).
  Open (Stage 1): recall at all histories, the second strength of recall (Section 4.3), is not in
  the sketch.
  Open (Stage 2, task 2.1): the predicate that the landing probability of a target is at most its
  weight (Assumption A of the trajectory-power note; Section 5.5) is not in the sketch.
  Result (task 2.1 (a), 3 December 2026): `EventGameForm.LandingBound`, a predicate of the same
  shape as the clauses of well-formedness (charged draws, actions of the menu), restricted to
  waypoint moves; it holds for the weight 1 in every well-formed game form
  (`Trial/Power/Data.lean`).
  Open (core-design question 4; question D8): is absent-mindedness judged on the label, and only for
  opened players at moves with at least two actions? Default: yes.
  Open (core-design question 7): should `InstantSubmoves` be a clause of well-formedness? Default:
  no; it is a hypothesis of the theorems that compare discounting per move and per event.
  Amendment (approved in ruling 1; recorded with the batch of 9 and 10 December 2026): the clauses
  of well-formedness on discount weights and on occupation weights go, and one comes: the law of the
  waiting time of every move is well formed (`WF.hold_wf`). The laws of the modeller's record of the
  other players are stated relative to a game form (`notes/model-design.md`, Sections 2.12 and 6.2).
  `InstantSubmoves` is restated on `hold`: a move that does not end an event takes no time, and
  nothing happens between the sub-moves of one event; whether it is a clause of well-formedness
  stays core-design question 7.
- **L8. Versions and dependencies.** One Lean and Mathlib version for the whole project: Lean
  `v4.36.0` and Mathlib `v4.36.0`, the versions of GameTheory. The Stage 0 check found that they
  serve the responsibility library too: it is pinned to a release candidate of the previous version
  (`v4.35.0-rc3`), and in a trial build of a scratch copy every module that its root file imports
  compiled unchanged with `v4.36.0`. No change in the library is therefore needed for the framework
  to build. About 430 uses of deprecated names in it compile with warnings and must be replaced
  before a later release removes those names; whether and when its version pins and these names are
  changed is the user's decision, as is the approval of this version plan at Checkpoint 0 (question
  A3, approved). Still to test once: that Lake builds the library at its present commit, with its
  own pin files, under the framework's toolchain. The rule for later versions stands: if the two
  libraries do not build with the same Mathlib version, the user's tentative preference is to follow
  GameTheory, since outside compatibility matters more than avoiding a few internal changes, and the
  responsibility code is then adapted to GameTheory's Mathlib version (Section 8.6). Upgrades follow
  rule 13a of Section 8.2 (questions A2 and A3, answered).
  - *GameTheory* is a Lake dependency, pinned to its release tag `v4.36.0` with the resolved commit
    recorded (`c20fa93c`), and added at the start of Stage 2 with the trial bridge of task 2.14.
    Only the bridge library imports it, a Lake library of its own outside the default build
    (Section 7.3) (question A2, answered).
  - *The responsibility library* is the Lake library `Responsibility` of this repository, copied
    unchanged from `responsibility_theory` at commit `3b9918d` (question A1, answered 3 December
    2026; register DR-2; Section 8.6). Single modules are imported, never its root file. The
    importing files are in `Resp/` and `Rules/` of the main library (amended with merge batch 75, 26
    December 2026; Section 7.3).
  - *`Core/`* imports only Mathlib and other files of `Core/`: neither GameTheory nor the
    responsibility library (default; question D5).
  - Measured in Stage 0: the default build compiles neither GameTheory nor the responsibility
    library when only separate libraries import them. The file format is the subject of L17; the
    figures behind this item are in `notes/gametheory.md` and `notes/responsibility_theory.md`.
- **L9. Beliefs after events of probability zero** (settled with a default at Stage 5). A convention
  for what an exact belief is after an observation history that had probability zero. This is needed
  in Stage 5; propose options in Stage 2 and ask the user. The options collected so far: (a) beliefs
  are defined only on histories of positive probability; (b) a default belief is used; (c) no
  convention: a predicate "is a posterior" in product form, which needs no division and holds
  vacuously at probability zero (it determines the belief only at positive mass), with the filter
  theorem stated as "the filter satisfies the product identity"; (d) a conditional probability
  system. Two points bear on the choice. By the amendment proposed for decision 4, the exact belief
  is defined relative to a full policy profile (question C19). And where the main measure of the
  responsibility library, which needs the probability of reaching each node from the root, is
  applied to an unfolded model, the library's own convention binds: a node counts as reachable only
  with positive probability. Decided (ruling 79, Checkpoint 2): L9 stays open until Stage 5, where
  task 5.2 compares an updating rule with the posterior; the trial files keep option (c) meanwhile.
  By ruling 54 the options are no choice of how an AI player updates; candidate axioms for readings
  of probability zero are in `notes/updating-axioms.md`, Section 3, and lexicographic beliefs,
  related to option (d) (the note's UZ5), are formalised first (ruling 93).
  Settled at Checkpoint 5 (25 December 2026, by the main session, ruling 117; for objection): option
  (c) stays. Every belief meets the product form at mass 0, so the filter theorem covers every
  default belief, options (a) and (b) included.
- **L10. Kinds of movers** (fixed in Stage 0; tested by the trial definitions of Stage 2). Every
  mover has a kind, `Kind` with the cases `player`, `chance` and `ambiguity` (`GameSig.kind : M →
  Kind`); the kind does not separate AI players from non-AI players. The owner of a move is a
  function of its event type (`GameSig.owner : E → M`). There may be any number of movers of each
  kind. Chance has a single action at each of its moves (a clause of `WF`) and therefore the trivial
  policy, and the ambiguity agent is an ordinary mover with finitely many actions, each of which
  selects a landing distribution (decision 5). In the extensive-form view every ambiguity move
  becomes an ambiguity node (`Kind.ambiguity`), also where the ambiguity agent's information map
  hides the history; a decision node of a fictitious agent outside every group is an alternative
  that is not in the design (Section 5.7; register CO-4). *Reason.* Views and bridges branch on the
  kind: the responsibility library treats chance and ambiguity as kinds of node, not as agents, and
  GameTheory has no chance player and no ambiguity. *Rejected.* A sum type of movers with exactly
  one chance mover and one ambiguity agent, into which the players are injected (the injection would
  appear in every statement about players). Resolutions are per true state: the named predicate
  `AmbiguityObservesState` (the information map of every ambiguity mover is injective) is a
  hypothesis of every statement about ambiguity (Section 5.2). *Test.* On a model that is not
  tree-shaped, minima over resolutions per state and per history differ for a quantity that the
  responsibility strand needs exactly (task 2.3). Open (core-design question 3; question B6): the
  core resolves ambiguity per true state, the responsibility library per node; which is the
  reference where they differ? Default: per true state in the core; equal on tree-shaped models and,
  to be proved, for one likelihood of an event determined by states; bounds for history-dependent
  quantities (Stage 4).
- **L11. Policies and profiles** (fixed in Stage 0; tested by the trial definitions of Stage 2). A
  policy profile gives, for every label, a weighted list of actions:
  `Profile S K := S.E → S.B → FinDist K S.A`, read at the label `(e, b)` (default; question D3). The
  policy of a mover is the restriction of the profile to the event types that the mover owns, a
  resolution of ambiguity is the policy of the ambiguity agent, and chance has the trivial policy.
  Letting the policy of one mover, or of a group, vary while the rest stays fixed is an update of
  the profile (`Profile.update`, `updateGroup`). A profile is a policy (`Profile.IsPolicy`) if at
  every label only actions of the menu are charged (`OnMenu`) and, where the menu is not empty, the
  policy is a probability; every signature has a profile that is a policy (`exists_isPolicy`). A
  state-dependent rule (decision 13) is a profile only if it depends on the state through the
  information map. *Reason.* Behavioural strategies are primitive (decision 3), a policy must be
  able to act differently at different event types of one owner, and `OnMenu` at every label makes
  the staged recursion of L12 local (`Staged.linear_local`). *Rejected.* Policies that read the
  mover and the information state only; the menu condition only where the menu is not empty (not
  enough for locality); a probability at every label (no profile is a policy where a menu is empty).
  *Test.* Rules of the AI players for decision 13 that do not factor through their information state
  and cannot be treated under full observation (task 2.1).
  Open (Stage 2, task 2.1; core-design question 8; question C1): joint goal-conditioned policies for
  profiles of goals are not in the sketch. Default: they are encoded by a chance move that draws the
  profile of goals into the state.
  Amendment (approved in rulings 3, 4 and 12; recorded with the batch of 9 and 10 December 2026):
  `Profile` stays, for the modeller's own policy and for individual policies. The machinery is
  defined on state policies (`StatePolicy`, to which a profile lifts), and the believed behaviour
  has a type of its own, a joint policy that reads the tuple of the information states of the
  believed players (`InfoPolicy`, lifted by `liftInfo`). The open point of core-design question 8
  lapses (Section 5.2; `notes/model-design.md`, Section 3).
  Open (`notes/model-design.md`, Section 11.1, items 3 and 4): where a state policy or a believed
  policy must be a policy, and the conditional laws of a joint policy at prefixes of mass 0. Working
  defaults: at the draws of the form only (`IsPolicyAtDraws`); the law of that entry alone.
  Result (task 2.1 (a), 3 December 2026): the goal-averaging measure of Section 5.5 is indexed by
  the state, so the average of a human's goal-conditioned policies is a profile only if the measure
  reads the state through that human's information map (`PowerData.AvgReadsInfo`), and then only
  through a section of the information map; a measure indexed by the information state would give
  the profile directly. A point for Checkpoint 2. Overtaken by ruling 3: the goal-averaging measure
  and `AvgReadsInfo` go without a successor.
- **L12. The recursion on the rank and the stages of a move** (fixed in Stage 0; tested by the trial
  definitions of Stage 2). The core has a generic recursion on the rank, for values of any type:
  `rankRec F bot n x` recurses on a fuel, and `rankFix rank F bot x` uses the fuel `rank x + 1`.
  Under the locality condition `RankLocal` (F reads v only at states of lower rank) it gives the
  unique solution of an equation v(x) = F(x, v); `rankFix_rel` transports relations without a rank
  law. Its staged form `Staged G β γ δ` has one combinator for each stage of a move (`draw`: the
  event type and the pre-event state; `act`: the owner's action; `land`: the landing) and three
  value types (states, state–action pairs, pending moves); `Staged.Local` gives the defining
  equation from the rank law alone. The instances, each with its locality proved, are the linear
  metric (`Staged.linear`, equal to the solution of L5 for commutative scalars, `linear_value`), a
  minimum or a maximum over the actions of a set of movers (`withChoice`), which is the value of an
  optimiser who observes the state (default; question D11), and the set-valued operator of extension
  point B (`hullStaged`). Immediate contributions may depend on the whole move: the event type, the
  action (including the ambiguity agent's selection) and the landing state. *Reason.* Minima and
  maxima, hulls of sets and decision rules that depend on the metrics of later states (decision 13)
  are not linear and need the stages of a move. *Rejected.* A collapsed one-step kernel only; a
  masked recursion that shows the operator only values of lower rank (the equation would then hold
  for the masked operator; locality is proved once per instance instead). *Test.* A stage operator
  of Stage 2 that is not local although its value is well defined: the joint recursion of
  decision 13 (task 2.1), the prevention capability and the worst-path product of the steerability
  strand (task 2.2), the set-valued operator (task 2.8).
  Amendment (approved in ruling 12; recorded with the batch of 9 and 10 December 2026): the
  recursion takes a state policy and a weight for each move, and its instances lose their rate
  argument (`notes/model-design.md`, Sections 2.6 and 3.6; the weight for each move is the default
  of item 2 of its Section 11.1, under L4).
- **L13. Enumerations** (fixed in Stage 0; tested by the trial definitions of Stage 2). A type is
  enumerated by the class `Enum`: a complete list `elems` of its elements, in a fixed order and
  without repetitions (`complete`, `nodup`). No definition or theorem of the theory asks for it;
  only the checkers `wfB`, `isPolicyB` and `rankDecreasingB` do, and the signature carries no
  enumeration (default; question D6). `Enum.ofFinEnum` turns a Mathlib `FinEnum` into an `Enum`.
  *Reason.* Lean's kernel evaluates checks over a plain list, and models with very many states need
  no enumeration (L2, L15). *Rejected.* `Fintype` (no order); Mathlib's `FinEnum` as the class (its
  list is computed through an equivalence with `Fin n`); enumerations as fields of the signature (a
  model whose information states are its states had to enumerate them). *Test.* A definition of
  Stage 1, not a checker, that needs a sum over all elements of a carrier; such a sum must be over a
  `Finset`.
- **L14. Histories and the path law** (fixed in Stage 0; tested by the trial definitions of
  Stage 2). A history is a list of moves, `List (Move S X)`, and a move records its source state,
  event type, pre-event state, action and landing state (fields `src`, `e`, `y`, `a`, `dst`). The
  path law `pathLaw` (from a start state: `pathLawFrom`) is a weighted list of histories; with
  enough fuel they end at terminal states (a lemma that it lists exactly the complete histories is
  open, Stage 1), and its denotation is a probability for a well-formed model and a
  profile that is a policy (`pathLaw_isProb`, `pathLawFrom_isProb`). The reach probability of a node
  of the extensive-form view is `prefixMass`, the mass of the histories that extend a prefix;
  `pathWeight` is the product of the weights of the moves. *Reason.* Goals and contributions refer
  to actions (decision 10), and the extensive-form view needs the probability of reaching each node
  from the start state. *Rejected.* A law of the state after n moves (it loses its mass at terminal
  states and forgets the actions). *Test.* A path-level quantity of Stage 2 on a model whose
  histories cannot be listed, such as the likelihood of an event on a model whose paths meet again
  (task 2.5); then the path law is defined on the reference layer by recursion on the rank, with the
  list as its computing form.
  Open (Stage 1): that the two agree is stated (`PrefixWeightAgrees`), not proved.
  Amendment (approved in ruling 12; recorded with the batch of 9 and 10 December 2026): the path law
  takes a state policy, and so do `moveWeight`, `pathWeight` and `PrefixWeightAgrees`
  (`notes/model-design.md`, Section 10.3).
- **L15. Evaluation** (fixed in Stage 0; tested by the trial definitions of Stage 2). Examples are
  evaluated by one table evaluator, `tableValue F bot xs x`: a table of values filled over a list
  `xs` of states in which successors come after their predecessors. Its agreement lemma
  `tableValue_eq` says that, if `F` reads at each listed state only states listed later and of lower
  rank (`ReadsBelow`), the table value is the value `rankFix rank F bot x` of L12. `ReadsBelow` is
  discharged by a Boolean check on the listed states only: `linClosedB` for a linear system given by
  a list kernel (`linTable_eq` gives the value of `linSolve`), and `EventGameForm.closedB` for every
  local staged recursion of a game form (`Staged.table_eq`; one check per model, for every profile
  and metric). No rank law on unlisted states and no enumeration of the state type are needed. The
  metrics have the instances `gac_eq_table`, `gacMinOver_eq_table`, `gacMaxOver_eq_table` and
  `seqCap_eq_table`. Definitions of the reference layer do not evaluate. *Reason.* Measured in
  Stage 0: the recursion on a fuel costs the number of paths (no result at 16 levels of a ladder
  with two successors per state), while the table evaluated a ladder with 1,026 states in 2.36 s.
  *Rejected.* The recursion on a fuel as the evaluator; an agreement lemma under a global rank law,
  which cannot be checked on a state type without an enumeration. *Test.* A generated model of
  Stage 2 with at least 2,000 states, each move reaching two or three of them, for which the list
  `xs` cannot be produced at acceptable cost, or the lookup in the table, whose cost is quadratic in
  the number of listed states, dominates; the remedy to test then is a table indexed by rank layers
  or a search tree.
  Open (Stage 1): a function that lists the reachable states in an order the table accepts, with a
  proof that its output passes `closedB`. Answered by ruling 76: `reachableStates` lists by rank,
  and `closedB_reachableStates` proves the check.
  Result (task 2.17, 12 December 2026): the test applies on both counts. On a grid with 2,440 states
  the lookups take about 35 of the 60 s of the table, and `reachableStates` does not evaluate in the
  kernel (its sort is defined by well-founded recursion). Remedy tried (14 December 2026;
  `Trial/Examples/EvalRemedy.lean`, `notes/design-examples.md`, Section 8.1): a listing by rounds of
  decreasing rank, with the seen states in a binary trie, evaluates in the kernel (2,440 states in
  26 to 50 s), lists each reachable state once and passes `closedB` under the rank law (proved); a
  table on such a trie agrees with `tableValue` for every key (proved). With a search tree the
  lookups take 23 to 37 s against 61 to 73 s, and the table of GAC 50 to 73 s against 85 to 118 s
  (two or three runs each, on a machine whose speed drifted); rank layers gain little. The test is
  passed by the listing and the search tree; both are in `Core/Eval.lean` and `Core/Fin.lean`
  since ruling 76 (`rankSearch`, `tableValueT`, `reachableStates`).
- **L16. Views and bridges** (fixed in Stage 0; tested by the trial definitions of Stage 2). Views
  are rooted functions above the core. The tree view `treeView` unfolds a game form from a start
  state, for a set of opened movers and a profile, into the responsibility library's tree type
  `GTree`. Since the sketch does not depend on that library, it targets a structural copy of the
  type; the same unfolding was also compiled in Stage 0 against the library itself, where the tree
  of the toy model satisfies the library's `GTree.WF`. That the view is well formed and that its
  leaves are the complete histories is stated (`TreeViewWF`, under the label condition of L7, and
  `TreeViewLeaves`) and holds for the toy model. The bridges into `Convexity.StdSimplex` and, for
  weights in ℝ≥0, into `PMF` (`Meas.toStdSimplex`, `FinDist.toStdSimplex`, `Meas.toPMF`) are above
  the core (task 1.11). The bridge to GameTheory is so far data on the side of the core. *Reason.*
  Views and bridges need a start state and the kind of each mover, and above the core they keep
  `Core/` free of both libraries (L8; question D5). *Rejected.* A dependency of the core on the
  responsibility library. *Test.* With the library as a dependency, the proof that the view is well
  formed needs a hypothesis that the core cannot state, for example on the labels of closed players,
  or the likelihoods of the view and the masses of the path law disagree on the toy model
  (task 2.3).
  Open (Stage 2, trial of task 2.3): the proofs of `TreeViewWF` and `TreeViewLeaves`, which need
  the library. The design would prove them in Stage 1; the plan keeps them in task 2.3, although
  the library is in this repository since the answer to question A1.
  Result (task 2.3, 13 December 2026; `notes/responsibility-bridge.md`, Section 10): both are proved in
  `SafeAgents/Resp/Unfold.lean` against the library's own `GTree`, for every model and every
  linearly ordered field, together with the statements on terminal leaves, unary nodes and branches
  of probability zero. The embedding of a tree (`Trial/Resp/Embed.lean`) is well formed; that the
  round trip is a renaming of the tree under the hypotheses of D7 is proved since 24 December 2026
  (`roundTrip_renaming`, `Trial/Resp/EmbedRoundTrip.lean`), and so is their necessity.
  Degrees agree by the kernel on four
  embedded library examples (`Trial/Resp/Examples.lean`). L13, L15 and L16 pass with no change
  to the core or the library.
  Done (task 2.14, 3 December 2026): the data of the bridge type-check against GameTheory at its
  release tag, with three changes (`Trial/GameTheoryBridge.lean`, header).
  Amendment (approved in rulings 4 and 12; recorded with the batch of 9 and 10 December 2026): the
  views and bridges are about profiles. That the believed behaviour is uncorrelated becomes a
  hypothesis of every bridge, and "discount rate 0" becomes "the weight 1 on every move" (decision
  8; tasks 2.14 and 3.9; `notes/model-design.md`, Section 3.5).
  Open (`notes/model-design.md`, Section 11.1, item 19): where "uncorrelated" is asked of an
  interpreted product. Working default: at the draws of the form (`UncorrelatedAtDraws`).
- **L17. File format.** All framework files are ordinary Lean files, without a `module` header, and
  the framework's libraries set `allowNonModules = true` in the lakefile; files that import the
  responsibility library stay ordinary in any case (default; question D4). *Reason.* A measured
  fact: a file with a `module` header cannot import an ordinary file, while an ordinary file can
  import both kinds. The responsibility library consists of ordinary files; all files of GameTheory
  are module files, and Mathlib and GameTheory accept only module files as contributions.
  *Rejected.* A core of module files from the start: its effect on kernel evaluation, on the
  declaration browser and on single-file checks has not been measured in this project. *Test.* The
  choice is revisited when a contribution to Mathlib is prepared (question B8): since `Core/`
  imports neither the responsibility library nor GameTheory (L8), it can then be converted in one
  mechanical batch.

---

## 7. Workplan: stages and checkpoints

### 7.1 Principles behind the order of work

1. **Keep the core small.** The core knows only states, movers, event types and their owners,
   actions, kernels, the laws of the durations of moves (ruling 7; Section 5.3), information maps,
   rank, waypoint flags and values. Goals, power, AI players,
   beliefs and hierarchies live in modules above it. Every addition to the core needs a reason that
   is written down.
2. **Attach new theories at extension points, not by editing the core** (Section 5.11).
3. **Decisions stay provisional until they are used.** A decision freezes when the first stage that
   relies on it passes its checkpoint. Until then, changing it is cheap.
4. **Test the core with trial definitions before freezing it.** Changing the core is cheap only
   while no proofs depend on it. Stage 2 therefore writes the key definitions of every intended use
   against the unchanged core, without proofs, except the counterexamples of task 2.12 and the
   tree-view statements of task 2.3. The batch that applies the rulings of 3 to 10 December 2026 is
   the exception that they require: it changed the core first, in its steps 2 and 3, and then
   carried the trial definitions over (Section 1.6; `notes/model-design.md`, Section 10.4). This is
   how this project avoids the kind of late, project-wide refactoring that the switch from ℚ to a
   generic field caused in `responsibility_theory` (about 300 files and several days of work).
5. **Reuse, do not re-implement.** Existing Lean code is reused directly wherever possible:
   `responsibility_theory` by import with aliases, changing as little as possible (Section 8.6).
   Where direct reuse is impossible (elazarg/GameTheory with its different scalars, the EMPO paper's
   equations), the connection is a bridge theorem. Amendment (approved at Checkpoint 0, 3 December
   2026; register DR-4): GameTheory is a Lake dependency that only a separate bridge library imports
   (Section 7.3); a bridge theorem into its types holds for real scalars, discount rate 0 (with the
   batch: the weight 1 on every move), a fixed start state and resolved ambiguity; `Core/` imports
   neither GameTheory nor the responsibility
   library. Of the responsibility library's generic-field set-up the framework reuses the scheme (a
   strictly monotone ring homomorphism between ordered fields; the cast from ℚ) and proves its own
   transfer lemmas in `Core/` (task 1.7); the library's own cast lemmas are imported only by the
   responsibility part (default; question D5).
6. **One owner for the core until the freeze.** Afterwards, Stages 3, 4 and 5 can run in parallel
   (by different people or agents), each owning its own files. Changes to shared upstream files are
   serialised and batched.
7. **Prove in the finite layer.** The measurable layer mainly carries agreement theorems (the finite
   layer is its discrete case) and approximation bounds.
8. **Every stage ends with a checkpoint.** The checkpoint has written criteria, a short note
   (Section 9.2) and the user's approval. The criteria of every checkpoint include a claims audit
   (rule 34 of Section 8.4): for every claim that a document makes about the library, the scope of
   the claim is compared with the Lean statement it cites. Work stops at a checkpoint until the
   user has approved. A pull request is opened only at a checkpoint; between checkpoints the work
   is pushed to the working branch. With each checkpoint this plan, which is a living document,
   is brought up to date. Each stage also gets a time box, set by the user (Stage 0: 12 hours); a
   stage that takes twice its time box stops for a review even if it is not finished.
9. **Axioms before formulas** (decision 16). In every strand the axioms and their domain are stated
   before any formula of a metric; a formula is a candidate until a characterisation selects it.
10. **Small steps** (Section 8.7). Specification before code, statements before proofs, one step at
    a time. No stage or task starts earlier than this section and Section 7.2 say.

### 7.2 Overview

| Stage | Purpose | Main results | Freezes | Checkpoint (in short) |
|---|---|---|---|---|
| 0 Set-up | Make the choices that every file depends on; check the plan against its sources | Repository builds with the chosen versions; notes on the two libraries and on the materials; the plan corrected from the register of discrepancies | Decisions 7, 8; L1–L8 and L10–L17 recorded | Builds; single-file checks work; user answers the questions of class A and approves the version plan |
| 1 Finite core | Single-level finite model and linear machinery | Unique solution of V = c + KV; the generic recursion on the rank; the table evaluator with its agreement lemma; elimination and its transitivity; two aggregation lemmas; bounds for the event cut; transfer lemmas | Decisions 3, 12 (decision 1: postponed to Stage 3 at Checkpoint 1) | No `sorry`; generic field (the bridges into Mathlib's types excepted); examples over ℚ checked |
| 2 Trial definitions | Test the core against every intended use | All trial files typecheck; the design counterexamples of task 2.12 proved; the axioms of the power strand stated on their Round domain (task 2.1); the files in the layout of Section 7.3 (task 2.18) | Core interface v0.1; decision 17; the representation of domains (decision 16) | No core change needed, or one batched change; user reviews the statements of task 2.1 and approves freeze |
| 3 EMPO | Power metrics end to end: axioms first, formulas later | Phase A, from the axioms stated in Stage 2: characterisations or impossibility theorems, the weight theorem; Phase B: the selected forms, the embedding of the paper's setting, LP recursion, invariance under relabelling | Decisions 6, 10, 13, 16; decision 1 once the count is characterised (Checkpoint 3) | Phase A before Phase B; proved without core change |
| 4 Responsibility, steerability | Reuse the responsibility library; add steerability | Unfolding into its tree type; its theorems applied directly; invariance of the waypoint chain and of the linear metrics that read the model at its waypoints only, under reordering hidden sub-moves (not of responsibility, for which the order is data of the model); prevention capabilities, with the recursion R_e as a bound | Decisions 5, 9 | Existing theorems applied, not re-proved or copied |
| 5 Beliefs, assistance games | Exact beliefs, learning, several AI players | Bayes filter = posterior; assistance game as a POMDP; model codes; sharing examples | Decision 4; L9; the representation of codes (default, to be confirmed; register HX-4) | Filter theorem over the generic field |
| 6 Hierarchies | Levels and maps between models | Exactness of macro models; aggregation; error bounds; brackets for the likelihood of the undesired outcome set, under stated hypotheses (default; question C24) | Decision 14 (levels, maps) | Exactness theorem and one bound |
| 7 Measurable layer | Continuous time and "reality" | Path law; agreement with the finite layer; flows; truncation bounds; LP in continuous time | Decisions 2, 11 | Agreement theorem |
| 8 Analyst and embedded AI players | Reality with AI players inside | Interpretation maps; misspecification bound; several AI players | Decision 14 (interpretation maps) (frozen at Checkpoint 8, default for objection; register HX-4) | One misspecification bound |
| 9 Extensions | Active inference and aspiration-based rules | EFE results; feasibility sets; aspiration propagation; satisficing active inference | — | Proved through extension points, no core change |

**Dependencies between stages.** Stage 1 needs Stage 0; Stage 2 needs Stage 1; Stages 3, 4 and 5
need Stage 2 and can run in parallel; Stage 6 needs Stages 3 and 4; Stage 7 needs Stages 1 and 2 and
profits from Stage 6; Stage 8 needs Stages 5, 6 and 7; Stage 9 needs Stage 2 (and Stage 5 for active
inference with learning). No part of a stage is exempt: Phase A of Stage 3 also starts after
Checkpoint 2 (Section 1.6). The answers to questions A1 and A2 (3 December 2026) unblock the files
that import the responsibility library (first the trial file of task 2.3, then Stage 4) and
GameTheory (first the trial bridge of task 2.14).

### 7.3 Module layout

**The folders of the library since merge batch 75** (26 December 2026). They keep the names that
their files had in `Trial/`. Where the table further below, the layout suggested in Version 3 of
this plan, differs, this one holds; the last column names the modules there that a folder stands
for.

| Folder of `SafeAgents/` | Files | Layer | Content | In the table below |
|---|---|---|---|---|
| `Core/` | 7 | core | finite distributions, laws of waiting times, systems solved by backward induction, the event game form with policies and path laws, exact evaluation | imports only Mathlib |
| `Axiomatics/` | 13 | base | classical theorems as named hypotheses, with their proofs; lotteries |  |
| `Models/` | 30 | base | what is recorded of the world, of people and of goals; the Round, Tick and SemiMarkov domains; two plays side by side | `Models/` |
| `Bridges/` | 1 | base | finite distributions in Mathlib's simplex and as `PMF` | `Bridges/Mathlib` |
| `Aspiration/` | 7 | base | sets of expected values to aim at, handed on from choice to choice | `Rules/`, `Core/Sets` |
| `Resp/` | 11 | base | models unfolded into the trees of the responsibility library, and its degrees of responsibility there | `Models/EFG` |
| `Mind/` | 20 | players | memories, beliefs, models that contain models, active inference | `Models/Agents`, `ActiveInference` |
| `Power/` | 348 | players | the power metrics of the EMPO paper with their axioms (`Power/Axioms`), and the weighted metric of the public note on hierarchies of models | `Power` |
| `Steer/` | 31 | further | steerability of one robot and of a fleet | `Steerability` |
| `AxiomPool/` | 18 | further | further axioms on power metrics, with verdicts | `Power` |
| `Measurable/` | 13 | further | models with continuous states and times, and their agreement with the finite ones | `Core/Measurable`, `Core/Agree`, `Models/Flows` |
| `Analyst/` | 7 | further | how far values computed with a wrong model can be from the true ones | `Bridges/` |
| `GoalFree/` | 78 | top | power without goals: what a person can bring about; Klyubin's empowerment; goal predictability | `Power`, `Bridges/RevealingGoals` |
| `Levels/` | 13 | top | options as long actions, coarse states, families of models of partial scope, time in steps | `Models/Macro`, `Models/Hierarchy` |
| `CIRL/` | 8 | top | assistance games | `CIRL` |
| `Rules/` | 62 | top | rules for the robot: soft long-term power, limits on it, assistance, harm, steerability | `Rules/` |
| `Examples/` | 2 | examples | two examples of the core | `Examples/` |

Imports go downwards only: core, base, players, further, top, examples, in this order. A file
imports its own folder and folders of lower layers, never another folder of its own layer
(`scripts/check_sources.py` enforces it). `MAP.md` lists all modules of the library and of the trial
layer by topic. The library imports single modules of the two copied libraries: 20 of
`Responsibility` (in `Resp/` and `Rules/`) and 14 of `RevealingGoals` (in `GoalFree/`), and
Brouwer's theorem from the package `fixed-point-theorems` (in `Rules/`). The default build compiles
these modules and nothing else of those libraries, and nothing of GameTheory.

**The layout suggested in Version 3.** Names are suggestions; the root namespace is `SafeAgents`.
The layout follows the design document's module table, extended by the layers of decision 17.

| Module | Content | Depends on |
|---|---|---|
| `Core/Dist` | Finite distributions over a generic field (L1): the reference layer of finitely supported measures and kernels; the weighted lists of the data, with their agreement lemmas | Mathlib |
| `Core/Linear` | Systems V = c + KV over a rank, solved by backward induction (for the scalars see L5); elimination; lumping | `Core/Dist`, Mathlib |
| `Core/Eval` | The table evaluator and its agreement lemma (L15) | `Core/Linear` |
| `Core/Wait` | The laws of waiting times (rulings 20 and 38): pieces (a fixed duration, a clock, a cut clock), laws as finite mixtures of finite sequences of pieces, their well-formedness with a Boolean checker, the weight of a law under a weight of its pieces | `Core/Dist` |
| `Core/Fin` | Finite event game form, with the law of the waiting time of every move; policies (profiles, state policies, believed joint policies); closing a model; path laws; boundary values as arguments; the generic recursion on the rank over the stages of a move | `Core/Linear`, `Core/Eval`, `Core/Wait` |
| `Core/Sets` | Extension point B: convex sets of value vectors, the Minkowski recursion with explicit stages (state; drawn event type and pre-event state; action), set-valued elimination, inner and outer approximations, self-supporting families | `Core/Linear`, `Core/Fin` (the stages of a move), Mathlib convexity |
| `Core/Measurable` | Measurable event game form on standard Borel spaces with a law of the wait per whole move (ruling 87); the pre-event kernels into ℝ≥0 × E × X and the occupation kernel without a rate derived from it, with their named properties (ruling 34); landing kernels; rank-bounded termination; path law by finite kernel composition | Mathlib probability |
| `Core/Agree` | The finite layer as the discrete case of the measurable one, by sums of point masses of the finite denotation with the same laws of the waiting times | `Core/Fin`, `Core/Measurable` |
| `Models/Flows` | Flows with hazard and threshold events: piecewise-deterministic Markov processes with players, the only class built (ruling 34). Diffusions are admitted as assumed kernels from task 7.1 on; their construction via Feynman–Kac gets a module of its own, `Models/Diffusions`, when task 7.6 reaches it | `Core/Measurable`; for `Models/Diffusions` also what task 7.6 finds in the pinned Mathlib or in packages for stochastic calculus |
| `Models/EFG` | The extensive-form view: unfolding from a start state, for a given set of opened movers; truncation into `GTree`; labels (event type, information state) from the information maps; the label condition and the recall predicates | `Core/Fin`, single modules of `responsibility_theory` |
| `responsibility_theory` (reused) | Its Lean sources, copied unchanged into this repository as the Lake library `Responsibility` (outside the default build) and imported module by module; aliases connect its names to the framework's (Section 8.6) | the framework's own pins |
| `Models/Macro` | The macro view: options; elimination; aggregation; groups of actors; the inputs that metrics take at its blind spots (ruling 16); reduction structures with proof obligations | `Core/Linear`, `Core/Fin` |
| `Models/Hierarchy` | Families of models of partial scope, with links and partial maps (rulings 11, 13 and 15; decision 14), designed anew at Stage 6; the levels, maps and priors of Section 5.9 are overtaken | `Models/Macro` |
| `Models/Agents` | Memories and filters of AI players; model codes (extension point A); interpretation maps; in two parts, a finite one, which Stage 5 uses, and a measurable one | finite part: `Core/Fin` only; measurable part: `Core/Fin`, `Core/Measurable` |
| `Models/Goals` | Goal labels and meaning maps (L6), for reach goals and waypoint-sequence goals: goal families, and goal sets with volumes (rulings 3, 8 and 21); the modeller's record of the other players (decision 6): the believed joint behaviours for each aim and without a goal; shared by the strand libraries | `Core/Fin` |
| `Models/Domains` | Domains (decision 16): classes of event game forms with their goal and policy data, each with the statements that the named operations do not lead out of it; the operations on models that axioms speak about (products, prepending, adding a human, a goal or a final state, splitting and merging) | `Core/Fin`, `Models/Goals`, `Models/Round` (amended by the move of Phase A, 15 December 2026: the operations and the Tick and SemiMarkov types are built on `RoundModel`; `notes/phase-a-move.md`) |
| `Models/Round` | The Round domain: synchronous rounds of equal length, a state that everyone observes at each step, one robot; the EMPO paper's stochastic game form (terminating) and its interpretation as an event game form | `Core/Fin`, `Models/Goals` (amended 15 December 2026: the order with `Models/Domains` is reversed) |
| `Axiomatics/` | `Axiomatics/Classical`: established theorems as named hypotheses (rule 8a), each with its source, shared by all strands; the representation results Q1 to Q3 (task 3.8) | Mathlib |
| `Power` | The power metrics of EMPO (GAC, IP, PP, TP, LP, the trajectory count). `Power/Axioms`: the abstract objects of the levels and of the count; the paper's axioms as predicates on a domain; necessity, independence and impossibility theorems (Phase A of Stage 3). `Power/Metrics`: formulas, as rows of the verdict matrix or as the forms the axioms select, with their sufficiency proofs and consequences (Phase B). `Power/` itself holds the files of Phase B beside these two folders: the embedding, the trajectory count, the Bellman equation of the level L, relabelling and the policy model | `Power/Axioms`: `Models/`, `Axiomatics/Classical`, and for now `Power/Metrics` (`Power/Axioms/Capability` reads `gac` and `seqCap`, through which weak coverage and the admissible pairs of the Tick and SemiMarkov domains are defined; until those move to `Models/`; no cycle of modules, 15 December 2026); `Power/Metrics`: `Core/Fin`, `Models/`, and `Power/Axioms` from Phase A on |
| `Steerability` | The same two parts for steerability (Stage 4): `Steerability/Axioms` (for example the characterisation of the fleet aggregate F, question C14), `Steerability/Metrics` | `Models/`, `Axiomatics/Classical` |
| `CIRL` | Assistance games (CIRL is their technical name), with the same two parts: `CIRL/Axioms`, `CIRL/Metrics` (Stage 5) | `Models/` (with `Models/Agents`), `Axiomatics/Classical` |
| `ActiveInference` | Expected free energy and the results of Stage 9 on it, with the same two parts; set up when Stage 9 begins | `Models/` (with `Models/Agents` and the views) |
| `Rules/` | Power-law policy; constrained assistance-game policy (the soft rule of ruling 90 with its candidate axioms; the secondary constraint on steerability of ruling 91); aspiration propagation; softmax of expected free energy | `Power/Metrics`, `CIRL/Metrics`, `ActiveInference/Metrics`, `Core/Sets` |
| `Bridges/Mathlib` | Bridges of finite distributions into Mathlib's `Convexity.StdSimplex` and, for real scalars, into `PMF` (task 1.11); part of the main library, outside `Core/` | `Core/Dist`, Mathlib |
| `RevealingGoals` (copied) | The goal-revelation paper's Lean development, copied from its repository at commit 56efe0f (MIT licence) as a Lake library outside the default build; it compiles unchanged under this project's versions; later it may be renamed or rebased on the core, each change recorded in its README (task 3.10) | Mathlib |
| `Bridges/RevealingGoals` | Planned (task 3.10): bridge theorems into `RevealingGoals` (its `Game`, capability, individual power, `KlyubinEmpowerment`); a Lake library of its own, outside the default build; a first one, on `KlyubinEmpowerment`, is in the trial (`SafeAgents/GoalFree/RevealingGame.lean`) | `Power/Metrics`, `RevealingGoals` |
| `Bridges/GameTheory` | Bridge theorems into GameTheory's types, for real scalars, discount rate 0 (with the batch: the weight 1 on every move, and uncorrelated behaviour), a fixed start state and resolved ambiguity; the target for sequential models is `FOSG.Game`, never `Stochastic.Game`; a Lake library of its own, outside the default build (question A2, answered) | `Core/Fin`, `Models/Round`, `Bridges/Mathlib`, GameTheory at a pinned release tag |
| `Examples/` | Exact examples: the EMPO paper's situations, small economies on finite grids, the Heitzig–Hiller figures (they exist in the responsibility library and are reused from there) | all |
| `Trial/` | Trial definitions (Stage 2), and since merge batch 75 what no main theorem needs: other versions, links, verdicts, counterexamples, examples; a Lake library of its own, outside the default build; not imported by the root file or by any file of the main library (checked by script, task 0.6) | all |

**Libraries, file format and imports.** All framework files are ordinary Lean files, without a
`module` header (L17) (default; question D4). The reason is a measured fact: a file with a `module`
header cannot import an ordinary file, while an ordinary file can import both kinds; the
responsibility library consists of ordinary files, and all files of GameTheory are module files.
`Core/` imports only Mathlib and other files of `Core/`, so that it can be converted to module files
when a part of it is offered to Mathlib (default; question D5). The bridge to GameTheory is a file
of the trial layer, so that the default build compiles nothing of GameTheory. Files that import
single modules of the responsibility library or of `RevealingGoals` belong to the main library since
merge batch 75 (first planned: Lake libraries of their own; but the statements of main theorems on
the proposed rule and on responsibility speak of the library's trees). Of the responsibility
library, single modules are imported, never its root file. The copied libraries `Responsibility` and
`RevealingGoals` are Lake libraries outside the default build, each with an axiom audit of its own
(`AuditResponsibility`, `AuditRevealingGoals`).

The compiled sketch of the finite core made in Stage 0 (Appendix A; since Stage 1 in `SafeAgents/`,
nine files; L1 to L7, L10 to L16) is the starting point of Stage 1. Its reference layer goes to
`Core/Dist`, its table evaluator to `Core/Eval`, its game form, profiles, path law and staged
recursion to `Core/Fin`, its goal labels and first metrics to `Metrics/` (split by task 2.18
between `Models/Goals` and `Power/Metrics`), and its tree view and its bridges of distributions to
`Models/EFG` and `Bridges/Mathlib`; the module names of the sketch are
not kept. The tree view stayed in `Trial/CoreSketch/Views.lean` until task 2.3
(`SafeAgents/Resp/Unfold.lean`; the sketch was deleted on 26 December 2026), because it was
compiled against a structural copy of the library's tree type, which the main library should not
carry. Working default for Stage 1: the core files are built in the design's order, the reference
layer, `Core/Dist`, `Core/Linear`, `Core/Eval`, `Core/Fin` and the first metrics, with views and
bridges above the core. The design's working names map to this table as stated here: its reference
layer (`Meas`, the type of L1) goes to `Core/Dist`, and its file of first metrics (`Core/Metric`) to
`Metrics/`, above the core (principle 1). The measurable layer is `Core/Measurable`, so that the
name `Meas` stays free for the finite reference layer type of L1. The design also wants the
responsibility library as a dependency and the data of the GameTheory bridge typechecked in Stage 1;
this plan keeps both in Stage 2 (tasks 2.3 and 2.14).

**Layers and libraries** (decision 17). The table has three layers: the core (`Core/`), the library
`Models/`, and one library per strand, `Power`, `Steerability` and `CIRL`, next to the reused
`Responsibility`, each with the parts `Axioms` and `Metrics`; `ActiveInference` is set up in the
same form when Stage 9 begins. The second part is called `Metrics`, not `Candidates` (the user) and
not `Measures`, which would collide with measure theory (Mathlib's `MeasureTheory.Measure`, the
layer `Core/Measurable` and the reference type `Meas`). A formula in `Metrics` is a candidate until
a characterisation selects it, and its docstring says which it is.

`Models/` holds every type of model other than the event game form, with the constructions that
relate it to the event game form, and the model-like data that metrics read (the user, 3 December
2026; question 12 of Section 10). Which modules this covers is this plan's reading (default): the
special cases and classes of models (`Models/Round`, `Models/Flows`), the views (`Models/EFG`,
`Models/Macro`), the hierarchies (`Models/Hierarchy`), the models of the players (`Models/Goals` for
the humans, `Models/Agents` for the AI players), and the domains with the operations on models
(`Models/Domains`). Earlier versions of this plan and the Stage 0 notes call these modules
`Views/SG`, `Instances/`, `Views/EFG`, `Views/Macro`, `Hierarchy/`, `Goals/` and `Agents/`;
`Models/Flows` was `Models/Instances` until the user's ruling of 3 December 2026 on the word
"instance" (Section 4.7). The event game form stays in the core: the finite one in `Core/Fin`, the
measurable one, when Stage 7 writes it, in `Core/Measurable`.

`scripts/check_sources.py` enforces from task 2.18 on that imports go downwards only. Each library
is a folder of the one Lake library `SafeAgents`, with a root file of its own, for example
`SafeAgents/Power.lean` (the user, 3 December 2026; question 11 of Section 10). The paths of the
table are therefore relative to `SafeAgents/`, except those of `Trial/`, of the two copied libraries
and of the libraries named in the paragraph on imports above. The default build and the gate cover
all folders of the library.

**Existing files and the batch move** (task 2.18). Of the modules of the table, these exist since
Stage 1: `Core/Dist` (three files), `Core/Linear`, `Core/Eval`, `Core/Fin`, `Bridges/Mathlib`,
`Examples/` (two files) and the file `Metrics/Goals.lean`, which held goal labels, meaning maps,
the humans' policy models and the first quantities of the linear machinery (discounted first-hit
probabilities, sequence capabilities). Only this last file moved: task 2.18 (14 December 2026)
split it between `Models/Goals.lean` and `Power/Metrics.lean`, with the root files
`SafeAgents/Models.lean` and `SafeAgents/Power.lean`, and the folder `Metrics/` of Stage 1 ceased
to exist. The declarations kept their names, so those of `Power/Metrics.lean` are in the namespace
`SafeAgents.EventGameForm`, not in `SafeAgents.Power`. A text that names `Metrics/`, as the
paragraph above on the compiled sketch does and as the registers do, means this file.

Answered (question A1, 3 December 2026; register DR-2): the responsibility library is the Lake
library `Responsibility` of this repository, outside the default build (Section 8.6); the first
framework file that imports it is the trial file of task 2.3.

Answered (question A2, 3 December 2026): the package requires GameTheory and only the bridge library
imports it, provided this does not slow builds down much; otherwise the bridge library moves into a
sub-package with its own lakefile, so that the main package does not even fetch GameTheory. Lake
fetches a required package but compiles only what is imported, so the default build does not compile
GameTheory; the cost is the fetch of GameTheory and its dependencies at set-up and Lake's loading of
their configuration on each call. Test, when the requirement is added (task 2.14): if it makes a
no-op `lake build` of the default target more than a few seconds slower, or the set-up from a fresh
clone more than a few minutes slower, use the sub-package. Moving to the sub-package changes no Lean
file.

Measured (task 2.14, 3 December 2026; Lake 5.0.0): a `lake build` of the default target with nothing
to do takes about 7.5 s without the requirement and about 7.7 s with it; the fetch of GameTheory and
of its dependency took 19 s; the 23 modules of GameTheory that the trial bridge imports compile in
about 30 s. The requirement therefore stays in the main package.

### 7.4 The stages in detail

#### Stage 0: set-up and representation choices

*Purpose.* Make the choices that every later file depends on, and check the plan against its
sources, before writing any mathematics.

*Time box.* 12 hours, set by the user. Work stops at Checkpoint 0 until the user has approved.

*Tasks.*

- 0.1 Dropped, because it is answered. The user has decided: the repository is
  `mensch72/lean_safe_agent_design`, public, under the Apache 2.0 licence, with the root namespace
  `SafeAgents`; there is no continuous integration; pull requests are opened only at checkpoints
  (questions 1 and 2 of Section 10).
- 0.2 Inspect elazarg/GameTheory: what it formalises; how it represents games, probabilities,
  information, strategies and policies; its Lean and Mathlib versions; its licence; how actively it
  is maintained. Write `notes/gametheory.md`: what to reuse, what to bridge to, what to leave alone;
  the figures (files, modules, sizes of builds) belong there.
  What the inspection found, at commit `8aab006e`, one documentation commit after the release tag
  `v4.36.0`: Lean `v4.36.0` and Mathlib `v4.36.0`; Apache 2.0 licence; one author; every file uses
  Lean's module system. Its probability laws are Mathlib `PMF`s, possibly with countably infinite
  support, and its utilities and values are real; it has no generic field, no ambiguity, no time
  and no discounting inside kernels. It has two layers: a static game form, and a sequential pair
  of an execution protocol and an information model (`ExecutionProtocol`, `InformationModel`) into
  which its game languages compile. It is developed with AI agents under an `AGENTS.md` whose
  method resembles this plan (architecture document, provisional decisions that must survive
  end-to-end tests, a delivery ledger; see `docs/GameTheory2Design.md`). It has no `CONTRIBUTING`
  file, but contribution rules exist and a script enforces them (module files only; no `sorry`,
  no added axioms, no `native_decide`). Risks: a single maintainer, and a design whose public
  semantics still changed in November 2026.
  Before `Core/Fin` is written (task 1.2), read GameTheory's protocol semantics and align the
  framework's encodings of policies and information with it where they fit. Since the user is
  considering contributing to GameTheory, note where its design and ours meet, and propose an
  interface to discuss with its maintainer before writing code that depends on it. The interface
  has two parts: (i) mathematics that is free of probability, or stated over a generic field,
  with imports from Mathlib only, offered as module files; (ii) theorems about our models, stated
  over GameTheory's `PMF` and protocol types, in our own bridge library (Section 7.3). When and by
  whom the maintainer is contacted is question B7 (answered: after the trial of task 2.14).
- 0.3 Inspect `responsibility_theory` and make the inventory of Section 8.6: for each unit (the
  top-level files `Tree`, `InfoModel`, `Values`, `Likelihood`, `ListMinMax` and `RF`; the folders
  `Transform/`, `Axioms/`, `Results/` and `Examples/`, of which two example files are needed,
  because the example axioms are stated on them; and one further top-level folder, with member
  contributions, aggregation functions on lists and composite measures), whether it can be reused
  as it is, reused with aliases, needs renames, or is not needed; its index shapes (`Ix`), which
  appear in the framework only in the extensive-form view, where invariance under relabelling can
  draw on the library's invariance results; its generic-field set-up and transfer lemmas; its
  version pins. Write `notes/responsibility_theory.md` with this inventory and the proposed way of
  reuse (a dependency at a fixed commit, or the code moved with only import changes); the choice
  between the ways is the user's (question A1, answered: the code moved unchanged; Section 8.6).
- 0.4 Decide the version plan (L8). Can both libraries be used with one Mathlib version? The Stage 0
  check says yes. GameTheory and the framework are on Lean `v4.36.0` and Mathlib `v4.36.0`.
  `responsibility_theory` is pinned to a release candidate of the previous version (`v4.35.0-rc3`),
  and in a trial build every module that its root file imports compiled unchanged with `v4.36.0`.
  The adaptation that Section 8.6 foresees for differing versions is therefore not needed for the
  framework to build: no file and no proof breaks. About 430 uses of deprecated names in the library
  compile with warnings and must be replaced before a later release removes those names. Report
  these findings to the user and ask for approval of the version plan: `v4.36.0` throughout, and no
  change in the library's repository now; whether and when its own pins and deprecated names are
  changed is the user's decision (question A3, approved). Still to test once, before the plan relies
  on it: that Lake builds the library at its present commit, with its own pin files, under the
  framework's toolchain. The version plan also fixes which files may import which library (Section
  7.3; L17), since a file with a `module` header cannot import an ordinary file, while an ordinary
  file can import both kinds (measured). Later upgrades follow rule 13a (Section 8.2); writing down
  its procedure is part of this task.
- 0.5 Fix L1 to L7 (Section 6.2), each with a short justification, and record them in the register.
  Fix with them the representation choices that Section 6.2 did not name at first: L10 kinds of
  movers (player, chance or ambiguity agent; default, to be confirmed; register CO-4), L11 policies
  and profiles, L12 the recursion on the rank and the stages of a move, L13 enumerations, L14
  histories and the path law, L15 evaluation (the table evaluator), L16 views and bridges, and L17
  the file format: ordinary Lean files, not files with a `module` header (default; question D4).
  Their wording is that of Section 6.2. Test them together in a compiled sketch of the finite core
  (Appendix A; since Stage 1 in `SafeAgents/`). Give each choice a condition that could refute it,
  and name the slice that tests it (an example of Stage 1 or a trial file of Stage 2). For L1,
  compare at least two carriers on one slice before Stage 1 builds on the choice.
- 0.6 Tooling.
  - A lakefile with the pinned versions, with `autoImplicit = false`, and with
    `allowNonModules = true` on the framework's libraries (they consist of ordinary files;
    L17). `autoImplicit = false` belongs on the library `SafeAgents`; at present it is set for
    the whole package: move it, or record why the package level is kept. Warnings are reviewed at
    checkpoints; `warningAsError`, if the user wants it, is set on that library only, and
    `lake build --wfail` is not used, because it fails on the warnings of dependencies
    (default; question D20).
  - A root import file.
  - A script for checking a single file (`scripts/check.sh`). `lake env lean <file>` does not read
    the options of the lakefile (measured), so the script passes them explicitly, and its list
    of options is kept in step with the lakefile; the alternative is `lake lean <file>`, which
    applies them itself. The check reads the compiled files of the imports as they are, and
    these are stale after an upstream edit; no file is edited during a build
    (default, to be confirmed; register RU-2).
  - The `Trial/` folder as a Lake library of its own, outside the root import and outside the
    default build; and a decision whether a `wip/` folder is needed besides it.
  - An audit of the definition of done (Section 9.1). Its main part is a semantic axiom audit: a
    Lake library outside the default build whose one file imports `SafeAgents` and collects the
    axioms of every constant of the library, allowing only `propext`, `Classical.choice` and
    `Quot.sound`. The textual search for `sorry` and added axioms (`scripts/audit.sh`) stays as a
    fast pre-check; alone it cannot see axioms that enter through imported code.
  - Two source checks: no file under `SafeAgents/` imports `Trial.` or `wip.`; every file under
    `SafeAgents/` is reachable from the root file (a file that is not reachable is never built).
    A third check enforces the import rule of Section 7.3: no file of `Core/` imports GameTheory,
    the responsibility library or `RevealingGoals` (default; question D5).
  - A plan for a declaration browser generated from the compiled library (as in
    `responsibility_theory`).
  - A checker for citations of Lean declarations in documents (`scripts/check_cites.py`) that
    works on the declaration dump: it checks full names, the exact line of the declaration and
    bare names, and it ends with a non-zero exit code when a citation is wrong.
  - No continuous integration (the user's decision). The local checks of this task and the build
    discipline of Section 8.2 take its place.
- 0.7 Documentation skeleton: `README.md` (purpose, build instructions), `DECISIONS.md` (the
  register of Section 6, kept up to date), `NAMES.md` (a map between names from the literature
  and Lean names), `LICENSE` (Apache 2.0), `NOTICE` (as soon as third-party code is copied),
  `HANDOVER.md` (what a new session needs in order to continue), and a short instruction file
  for new sessions that points to Section 8 and to `HANDOVER.md`.
- 0.8 Inspect the background materials against the plan (a task added during Stage 0). One report
  per material, each checked by a second reader; from the reports, a register of the
  discrepancies between the plan and the sources (`notes/discrepancies.md`), a list of questions
  for the user, classed by the stage that needs the answer (`notes/questions.md`), and an
  overview of how the materials fit together (`notes/materials.md`). The rule of maturity is the
  user's: the responsibility material and the designated mature version of the EMPO paper win
  over everything else; among the other materials, this plan included, the most coherent reading
  is chosen and the reason is recorded. Then correct the plan from the register.

*Checkpoint 0.* The project builds with the chosen versions; single-file checks work; both notes on
the libraries exist, and so do the register of discrepancies, the list of questions and the
overview of the materials; the plan is corrected from the register; L1 to L8 and L10 to L17 are
recorded with reasons and with the test that could refute each; a claims audit (rule 34). The
user has answered the questions of class A (A1 to A4: how the framework obtains the
responsibility library, the reading of decision 8, the version plan, what public files may say),
has approved the version plan, and has decided on the proposed amendments; a default to which the
user does not object stands.

*Pitfalls.* ℚ or ℝ entering any type of the core; a dependency silently forcing an old Mathlib;
starting on mathematics before the version plan is settled; a single-file check that runs under
other options than the build; a file of the main library that the root file does not import and
that is therefore never built; a `module` header in a file that has to import the responsibility
library; building on a representation choice before the test that could refute it has run.

#### Stage 1: the finite core

*Purpose.* Implement the finite single-level model, the generic recursion on the rank, and the
linear backward-induction machinery that every linear metric will use.

*Tasks.*

- 1.1 Finite distributions (L1): one carrier of raw weights, with the laws as predicates, which
  serves probability, sub-probability and count kernels alike; expectation with values in a
  module over the scalars; a computable support; basic lemmas (associativity of bind, linearity
  of expectation, support). Nothing is built on Mathlib's deprecated function-valued
  `stdSimplex`. The design has two layers (L1). The reference is the finitely supported function
  (`Meas`, Mathlib's `α →₀ K`), with kernels into it; every statement about measures, kernels,
  the solver, lumping and elimination is made there, and equality is `=`. The data of a model
  are weighted lists (`FinDist`), whose denotation in the reference layer commutes with each
  operation (one agreement lemma each: pure, bind, map, reweight, filter, sum, change of
  scalars) and has the same expectation and mass. Laws of the data are stated with the
  proposition that a point is listed with a non-zero weight (`Charges`), which needs no decidable
  equality.
- 1.2 The finite event game form, starting from the sketch in Appendix A and from the compiled
  sketch (Appendix A; since Stage 1 in `SafeAgents/`): states; movers, each
  with a kind (player, chance or ambiguity agent) (default, to be confirmed; register CO-4);
  event types and owners; information maps; one action type and the menu; the undiscounted
  pre-event kernel R⁰ and, per rate, discount weights d^ω, so that R^ω = R⁰ · d^ω, and
  occupation kernels; rate-free landing kernels (default; question D12); waypoint flags; rank.
  The ambiguity agent is an ordinary mover with finitely many actions, each of which selects one
  distribution. In the design the signature (`GameSig`) holds the movers with their kinds, the
  event types with their owners, one type of information states, one type of actions and the
  menu; the game form (`EventGameForm`) holds the information maps, R⁰, the discount weights, the
  occupation kernels, the landing kernels, the waypoint flags and the rank (L2 to L4, L10). Its
  well-formedness (`EventGameForm.WF`) has the eight clauses below, each about draws of non-zero
  weight only, and is not part of the type (L7).
  - The kernel laws: non-negative weights of R⁰ and of the occupation kernels; total mass one of
    R⁰ at every state that is not terminal; discount weights in [0, 1], so that every discounted
    pre-event kernel is pointwise at most R⁰; at every action of the menu a landing kernel that
    is a probability distribution.
  - The rank law, which is the only law on the rank: r(x′) < r(x) for the state x′ after a move
    from x, on transitions of non-zero weight of the undiscounted kernels. Pre-event states need
    no rank.
  - Availability: the menu is a function of the event type and the owner's information state,
    stored in the signature, so that no law has to tie it to information (L3)
    (default; question D3).
  - At every draw of non-zero weight the menu is not empty and has no repetitions, and chance has
    a single action.
  - Terminal states: the states at which R⁰ has no draw (L4).
  Amended by the batch (rulings 1, 7 and 20; step 2 of the batch): the discount weights and the
  occupation kernels go, and the game form holds, for every move, the law of its waiting time
  (`hold`); well-formedness loses the clauses on discount weights and on occupation weights and
  gains one on `hold` (L4, L7).
- 1.3 Policies, policy profiles and resolutions of ambiguity; closing a model,
  Q^ω = R^ω ∘ π ∘ L; path laws as finite compositions. A policy reads the label, that is the event
  type and the owner's information state; a profile is a policy (`Profile.IsPolicy`) if at every
  label it puts weight only on the menu and, where the menu is not empty, is a probability
  distribution (L11) (default; question D3). A
  resolution of ambiguity is a policy of the ambiguity agent on its information states; the
  extensive-form view resolves ambiguity per history instead (default; question B6). Histories
  record the actions taken, so that path laws and goals can refer to them (Section 5.1).
  Amended by the batch (rulings 4, 12 and 24; step 3 of the batch): profiles stay for individual
  policies; believed joint policies are added, the machinery reads state policies, and a model is
  closed with the own policy and the believed behaviour and, where a metric's rule takes one, a
  resolution of ambiguity (Section 4.3); the discounted law of a move is its undiscounted law
  reweighted by the metric's weight of the move (Section 5.3).
- 1.4 The linear system V = c + KV for kernels that lower the rank: existence and uniqueness by
  backward induction, for values in a module over the field (L5); monotonicity in the constant c,
  which the compiled sketch proves (`linSolve_mono`); monotonicity in the kernel K and
  non-negativity of the solution (non-negative c and K give non-negative V), which the sketch does
  not have yet (Open (Stage 1); L5) and which is why the linear core works with positive
  quantities, such as 2^(−L(s)) for LP, and the paper's form is a corollary (Section 3.3). Record
  which scalars each statement needs: the solution, its uniqueness and the elimination formulas need
  no subtraction and are stated for a semiring, with values in a module over it, where that costs
  nothing; the agreement of the staged linear instance with the linear system needs commutative
  scalars; order assumptions enter only in the laws and in monotonicity; the generic ordered field
  stays the standing setting (default, to be confirmed; register DR-11).
  Open (question B3; register CO-2): the worked example of the trajectory-power note and two
  propositions of the EMPO paper are cyclic, which the rank excludes. The alternatives are (a) to
  keep requirement R11 and state such examples with an event cut and the bounds of task 1.10,
  (b) in addition a uniqueness certificate for fixed policies, outside the rank-based core, and
  (c) to admit cyclic models in the core; the working default is (a), with (b) as an option.
- 1.5 Elimination: the definitions of c̃ and K̃; correctness (values on the retained states do not
  change); transitivity; truncation as elimination, with continuation values (the bounds for the
  event cut are task 1.10).
- 1.6 Aggregation (lumping), in two lemmas with the hypotheses of the trajectory-power note.
  (a) Under *unresolvability* (for every state x and every target cell s′, the kernel K(x, ·)
  restricted to s′ is proportional to the weights; the note's Assumption C states this for the
  discounted hitting function), the weighted cell averages of the solution solve the aggregated
  system (its Lemma 14). (b) Under *strong lumpability* (in addition, the discounted hitting
  function q^ω(s′ | x) does not depend on x within a source cell), the values agree pointwise
  (its Proposition 33). Further, at least in the form Stage 3 needs: the one-sided bound of its
  Proposition 20, under that proposition's hypothesis that no part of a cell is harder to aim at
  than the cell as a whole, and the one-event bounds of its Proposition 18, under its
  Assumptions A and B. Build an acyclic counterexample in which lumping overstates the count
  because the hypothesis of the one-sided bound fails (the note's own example, its Remark 19, is
  cyclic).
- 1.7 Transfer lemmas: every definition that produces values commutes with embeddings of ordered
  fields. The scheme is that of the responsibility library (a strictly monotone ring
  homomorphism between ordered fields; the cast from ℚ); the lemmas are the framework's own and
  are proved in `Core/`, which does not import that library (default; question D5).
- 1.8 Exact examples over ℚ, including a tiny model with two movers, chance and an ambiguity move.
  The route for checking them is `decide +kernel`, as in the responsibility library. Values are
  computed by the table evaluator of L15, after one Boolean check on the listed states; the compiled
  sketch confirmed the route on the framework's own types (Appendix A; since Stage 1 in
  `SafeAgents/`).
- 1.9 The generic recursion on the rank over the stages of a move: the state; the drawn event
  type and pre-event state; the owner's action; the landing state. The linear solver of task 1.4
  is one instance. The other instances that are planned are a minimum or maximum over a mover's
  actions, which is the value of an optimiser who observes the state (default; question D11),
  and the set-valued operator of extension point B. Immediate contributions may depend on the
  whole move: the event type, the action (including the ambiguity agent's selection) and the
  landing state.
  In the design (L12) the recursion (`rankFix`) has its defining equation and exactly one
  solution wherever the one-step operator reads values only at states of lower rank. Its staged
  form (`Staged`) has one rule per stage and three value types (states; the owner's actions after
  a draw; the pending moves after the draw), and its equation follows from the rank law alone
  when each rule reads its arguments only at points of non-zero weight. That locality is proved
  for each instance: the linear one, which needs a profile that puts weight only on the menu at
  every label (L11) and equals the linear metric for commutative scalars; the minimum or maximum
  over the actions of chosen movers; the set-valued one.
- 1.10 Bounds for the event cut (Section 5.3; decision 11). For bounded metrics whose
  continuation values lie in their range, a cut after n events changes a value by at most the
  range times q^(n+1), where q < 1 is the largest probability that another event comes before
  the end. This geometric form needs no intensities; the forms with intensities and with the
  Poisson distribution are derived from it in the measurable layer (task 7.4). Counts are not
  bounded, since their kernel can have more than unit mass. For the count system V = 1 + KV with
  a non-negative kernel K, let V_N = Σ_{n ≤ N} K^n 1 be the count of the model cut after N
  events. If Ku ≤ θu for some vector u ≥ 1 and some factor θ < 1, then
  V_M − V_N ≤ θ^(N+1) u/(1 − θ) for M > N; and if a solution V is known, then
  V − V_N = K^(N+1) V. The two statements on counts are derivations made in Stage 0 and are
  still to be proved. The cyclic examples of the sources are stated with such a cut and these
  bounds (task 1.4).
- 1.11 Bridges of finite distributions into Mathlib's types, as results outside `Core/`
  (`Bridges/Mathlib`, Section 7.3): into `Convexity.StdSimplex K α` over the generic field and,
  for real scalars, into `PMF`. A kernel whose rows have mass at most one maps to a `PMF` kernel
  with one added absorbing state; count kernels and occupation kernels have no image
  (question A2, answered).
  Amended by the batch (rulings 1 and 7): "rate 0" becomes the weight 1 on every move, and
  occupation kernels are no longer data of a model; the bridge to `PMF` takes the weight of each
  move, under the hypothesis that the weights lie in [0, 1], and a state policy
  (`notes/model-design.md`, Section 2.12).
- 1.12 The list of states for the table evaluator (L15): a function that lists the states
  reachable from a start state in an order that the table accepts (every state before the states
  it moves to), with a proof that its output passes the check of the table.

*Checkpoint 1.* No `sorry` and no added axioms in the main build, checked by the semantic axiom
audit of task 0.6; every statement is over a generic ordered field, except the bridges of task
1.11 (question A2, answered); the examples over ℚ check, by the route of task 1.8; the transfer
lemmas are proved; a claims audit (rule 34); a checkpoint note. Questions B3,
B4 and B6 are needed during this stage (tasks 1.4 and 1.3; the freeze of decision 1 was postponed
to Stage 3 at Checkpoint 1), and question
B8, on offering general lemmas to Mathlib, at its end.

*Pitfalls.* Dependent types creeping in; statements that hold only for a particular encoding (index
shapes, label names, branch orders) rather than invariantly; generality that no planned use needs;
values of the landing kernel at unavailable actions entering a metric; transitions of weight zero
counted as successors, in the rank law or later in the extensive-form view.

#### Stage 2: trial definitions and design counterexamples

*Purpose.* Test the shape of the core against every intended use, cheaply, while changing the core
is still cheap.

*Tasks.* One file in `Trial/` per item (a folder for task 2.1), containing definitions and theorem
statements; `sorry` is
allowed in this folder only. The files of tasks 2.3 and 2.14 are the first that import the
responsibility library and GameTheory (questions A1 and A2, answered; Section 7.3). Order of work:
task 2.14 at the start, for the reason it gives; then task 2.1; then the other trials; task 2.18
last, before the checkpoint. Each trial is a step in the sense of Section 8.7.

- 2.1 The power strand: statements only, and no metric formula (decision 16). The files, in
  `Trial/Power/`, contain, in this order:
  (a) The data that the power metrics read: goal labels and meaning maps for both kinds of goal that
  are supported from the start, reach goals (sets of states, attained at the first visit) and
  waypoint-sequence goals; goal weights as a general function into the scalar field (1 per label in
  the flat case); the goal-averaging measure of Section 5.5, as an object separate from the goal
  weights (default; question C1); the weight w on the states of Section 5.5 and the named predicate
  that the landing probability of a target is at most its weight (Assumption A of the
  trajectory-power note), which the compiled sketch does not have (L6, L7); the humans' policy
  models, goal-conditioned policies and aiming maps (question B5); the policy model of the AI
  players as a parameter (decision 13), kept apart from the policy that generates the path law
  (Section 5.6).
  Done (3 December 2026): `Trial/Power/Data.lean`, specified in Section 6.1 of
  `notes/power-axiomatics.md`. The aiming map and the policy model of the AI players are arguments
  of the objects of (c), of the existing types, not stored data.
  Amended by the batch (rulings 3, 4, 8, 12, 19, 21, 22 and 25; its steps 5 to 7): the data of (a)
  become the world model with its importance measure Ψ, goal families and goal
  sets with volumes, and the modeller's record of the other players with the relevant humans and the
  believed joint behaviours for each aim and without a goal; the goal weights, the goal-averaging
  measure and `PowerData.stateWeight` go (`notes/model-design.md`, Sections 4 to 6).
  (b) The Round domain (decision 16), the EMPO paper's setting under its coverage condition (G1),
  written in both representations: as a predicate on event game forms with the goal and policy data
  of (a), and as a type of its own, the paper's stochastic game form built on the core's
  distributions, with its interpretation map into event game forms and the statement that the map
  carries policy profiles to policy profiles and path laws to path laws at the level of the waypoint
  chain (task 3.1 (f), without proof). The trial reports, for each representation, the code that (c)
  to (e) need beyond the mathematical statement (casts, transport lemmas, auxiliary definitions);
  the choice is made on that basis at Checkpoint 2 (question 13 of Section 10).
  Done (3 December 2026): `Trial/Power/Waypoints.lean` and `Trial/Power/Round.lean`, specified in
  Section 6.2 of `notes/power-axiomatics.md`: the type `RoundModel` with its interpretation, the
  predicate `IsRound`, and the correspondence as the statement `RoundForm.toGame_nextWaypointAt`.
  Amended with (c) (3 December 2026; Section 6.3 of the note): the paper's game form as a type
  carries no time data. Amended by the user's ruling of the same day: a discount factor is a
  parameter that may or may not occur in a power metric, neither a datum of a model nor a parameter
  of the domain; the same holds for the occupation mass of one step. The predicate is `IsRound G D r
  stage`, without a clause on discount weights or occupation, and the interpretation map takes the
  time model of its image as two arguments.
  Amended by the batch (rulings 2, 12, 20 and 38; its step 7): a model of the Round domain carries
  durations (the law `fixed 1` on the move that ends a round, `none` before it) and is given
  directly with π_H(g_h) and π⁰_H, and the interpretation map takes no time data as arguments
  (`toGame F`; `notes/model-design.md`, Sections 2.11 and 8.2).
  (c) The abstract objects (task 3.8 (b)): each level of the power metrics, and the trajectory
  count, as a function on the models of the domain of (b), without a formula. Their signatures are
  also written for event game forms in general, so that the core is known to carry them when the
  domain widens.
  Done (3 December 2026; now `SafeAgents/Power/Axioms/Objects.lean`), specified in Section 6.3 of
  `notes/power-axiomatics.md`: six types on the models of the Round domain as a type, and six on
  event game forms with data, which serve as the general signatures and as the objects of the Round
  domain as a predicate.
  Amended by the batch (rulings 12, 27, 30 and 36; its step 8): an object is a function of a world
  model, the modeller's record of the other players, the metric's discount rule (`DiscountRule`) and
  the own policy, stated for models without exits and without blind spots; `GACObjectAt` is the form
  of a candidate that takes data at blind spots. For the other orders of aggregation four objects
  per human are added, `ITPObject` and `ILPObject` with their versions of the Round domain
  (`notes/model-design.md`, Sections 6.7 and 8.1).
  Amended by rulings 57 and 58 (13 December 2026, the user's review of the statements of (b) to
  (d)), not yet applied to the trial files: the discount rule is a component of each general
  object (for each model, its rule), no longer an input; the weight of a counted player is in the
  modeller's record of the players (default 1), and the general objects of the levels P, T and L
  read it; the objects of the Round domain stay unweighted.
  (d) The operations on models that the axioms speak about (task 3.8 (b)), each with the statement
  that it does not lead out of the domain; for the product of (I7) and its analogues, each reading
  (question E2).
  Done (3 December 2026): `Trial/Power/Operations.lean`, specified in Section 6.4 of
  `notes/power-axiomatics.md`: adding a goal, adding a human, a delay (proved to lead out of the
  Round domain) and the synchronous product. The product is a partial operation (the user's ruling,
  3 December 2026, on question E2: products are considered only for components with the same time
  horizon): the definitions are total, a time horizon is a predicate in both representations
  (`RoundForm.HasHorizon`, `EventGameForm.HasHorizon`), and it is proved in both that the product of
  two models with horizons has the smaller horizon and that equal horizons are kept along a play.
  Two other readings of the product are named and not defined. The operations on value profiles are
  left to (e).
  Amended by the batch (rulings 4, 12 and 19; its step 8): the operations act on the record. Adding
  a goal (`HumanModel.addGoal`) is proved to stay in the Round domain as a predicate
  (`IsRound.addGoal`). The synchronous product of two records is defined (`HumanModel.prod`, with
  `WorldModel.syncProd`). Found there: the product of two members of the Round domain as a
  predicate, as first defined, need not be a member. The user chose the repair (ruling 39, 10
  December 2026; decision 16): the product is formed along a matching of the movers. Done on the
  same day: Sections 8.3 and 8.4 of the specification are revised for it (rule 35), and the product
  of the general layer in `Trial/Power/Operations.lean` is formed along a matching, with the proof
  that it does not lead out of the Round domain as a predicate (`IsRound.prod`, with
  `IsRound.prod_hidden`). Still without proof: that the kernel of a round of the product is the
  product of the two kernels (`IsRound.prod_nextWaypointAt`; task 3.8 (b)). The product on the Round
  domain as a type was not affected (`notes/model-design.md`, Sections 8.3 and 8.4). *Result (17
  December 2026, wave 9):* the other open statements of the domain trial files are settled (24
  proved and moved to the library, `gacMinOver_le_profile` false with a repair beside it;
  `DECISIONS.md`); `IsRound.prod_nextWaypointAt` stays open, expected to fail over a semiring that
  is not commutative. *Result (18 December 2026, wave 10):* it is false as stated, now the
  proposition `IsRound.ProdNextWaypointAt` with its disproof `IsRound.not_prodNextWaypointAt`
  (counter-model over the 2 × 2 matrices over `ZMod 2`, whose order is not compatible with the
  addition), and the same statement over a commutative semiring is proved
  (`IsRound.prod_nextWaypointAt_comm`, `SafeAgents/Models/Domains/OperationsProd.lean`); so every
  statement of the domain trial files is settled except those of `Trial/Parallel/Product.lean` and
  `Trial/Power/LevelCSelection.lean`.
  (e) The paper's 35 axioms as predicates on the abstract objects and the domain (task 3.8 (c)); the
  representation results Q1 to Q3 as named hypotheses (rule 8a); and the statements of the first
  theorems of Phase A: the form of GAC that (C1) to (C6) imply, the necessity statement of the IP
  level, and the conflict between (C3) and (I7).
  The axioms are stated first for models without exits (ruling 12). Axiom (C1) is formalised without
  its clause on averaging, and every other axiom as printed (ruling 22). Part (e) is specified on
  the types of the batch, which is complete (`notes/model-design.md`, Section 10.4). The product
  along a matching of the movers (ruling 39; decision 16) is in the trial since 10 December 2026,
  so the axioms about products can be stated on the Round domain as a predicate as well as on the
  type.
  Draft (private `drafts/part-e/`, 11 and 12 December 2026, after ruling 46 and the user's "all
  these findings should of course be formalised in lean"): every reading of an axiom is a
  predicate of its own and none is a default (87 readings, 9 neighbouring statements, and the
  alternatives of two rules of reading); the findings are 37 statements `def … : Prop` in
  `Findings.lean`, to be proved in Phase A; the eight files compile against the library. Not
  stated, for want of an operation or object in the library: (T4b), (T4c), the collective power of
  the footnote of (P0), and (I7) on the independent parallel evolution (task 2.19).
  Result (phase 2, 13 and 14 December 2026): the readings, neighbouring statements, corrected forms
  and findings of the draft in public trial files under `Trial/Power/Axioms/` (thirteen files), with
  (I7p) and (I7-Z) on `parA`, readings for weighted counted players (ruling 58) and
  duration-weighted readings of levels T and L; the robot-policy bases of rulings 63 and 69 in
  `Trial/Power/Bases.lean` (specification `notes/robot-policy-bases.md`); 35 `sorry` (33 of them
  findings stated as theorems); through the gate. Still not stateable: (T4b), (T4c) and the
  collective power of (P0)'s footnote. Finding: the implication (I1b) ⇒ (I1a) holds on the Round
  domain (proved, `ReadingRelationsIFirst`); where an empty profile is realised it can fail (by
  hand, not stated). The open points (least values,
  switching during a random wait, complementary groups, unequal weights, (T3) with durations,
  durations in L) are settled by ruling 75. Rulings 57 and 58 are applied (14 December 2026;
  `notes/model-design.md`, Sections 6.8 and 8.1a): each general object has a component
  `rule : RuleFamily K`, a discount rule for every world model, and its value takes no rule; "the
  same rates in all models of one modeller" is `RuleFamily.SameAlong` along a correspondence of
  players and states; `HumanModel` has a weight per counted player, with `UnitWeights` for the
  default 1 and `PosWeights` as a hypothesis where positivity is needed; the Round and the Tick
  domain ask unit weights (`IsRound`, `IsTick`), and so does (P8-Z) on the general layer; the
  weighted readings of `Weighted.lean` are linked to the record's weights and have general-layer
  forms. Check of Q1 to Q3 against their sources (14 December 2026; rule 8a): the five named
  hypotheses of `FirstTheorems.lean` are true. `QuasiArithRepSeq` and `QuasiArithRepLottery` follow
  from Debreu's theorem (1960) and from Herstein and Milnor's (1953; seen in secondary accounts
  only) but drop the uniqueness of the representation, which the necessity proof of the IP level
  uses (one generator f for all lengths and goals, f(0) = 0); the `OrdConnected` hypothesis of
  `QuasiArithRepLottery` is not needed and excludes the realised values [0, γ] ∪ {1}.
  `InvariantGeneratorScale` (invariance on (0, 1] under factors in (0, 1)) is stronger than its
  sources (Nagumo 1930; Hardy, Littlewood and Pólya 1934, Theorem 84), which assume invariance on
  (0, ∞) under all factors; it is true (by hand). `InvariantGeneratorShift` is Nagumo's theorem;
  `AdditiveOuter` follows from Cauchy's equation by an elementary step (a monotone additive map is
  linear). As stated, none of the five is met on the Round domain. The forms the domain delivers are
  theorems to prove rather than named hypotheses: uniqueness of an additive generator (two variables
  suffice), scaling invariance with factors in (0, b) on [0, a], and the logarithm from multipliers
  whose logarithms generate a dense submonoid. In Phase A they are to replace the present
  hypotheses. Since 25 December 2026 all five are theorems
  (`SafeAgents/Axiomatics/ClassicalProofs*.lean`; names under rule 8a, Section 8.1).
  (f) The tests of the core's shape that Section 6.2 assigns to this task: holding times under L4,
  the recursion for ρ = 1 under L5, path-dependent cells under L6, policies under full observation
  and joint goal-conditioned policies under L11, the joint recursion of decision 13 under L12. They
  use recursions of the paper's kind as *shape tests*, named as such; they are not definitions of
  metrics, and Phase A of Stage 3 does not use them.
  The test of joint goal-conditioned policies under L11 is overtaken: the believed behaviour is a
  joint policy on the tuple of the information states (rulings 4 and 12).
  Done (12 December 2026; specification and result in `notes/power-axiomatics.md`, Section 6.5):
  `Trial/Power/Shape.lean`, five shape tests, all passed against the core as it is; the joint
  recursion of decision 13 is local under two hypotheses on the rule and believed behaviour on the
  menu, and what depends on the
  source state of a move is the induced rule. The comparison of the two representations: applied
  as worded, the criterion of question 13 gives the type (Section 10, question 13). On the Tick
  domain two counts disagreed; ruling 78 (Checkpoint 2) keeps the type, and the checkpoint note
  states both counts.
  GAC, the trajectory count, IP, PP, TP, LP, the exact layer and the power-law policy are not
  defined here (the user, 3 December 2026). They enter in Stage 3 after the axioms of their level
  (Phase B), as the forms the axioms select or as candidates in a verdict matrix; the questions
  about them (the exact layer and general ρ, register EM-9; the scales, questions B1 and B2,
  register S3-1) are with task 3.2. The user reviews the statements of (b) to (e) before Checkpoint
  2; Phase A of Stage 3 proves them and does not reword them (rule 37).
- 2.2 Steerability, in two parts. (A) On any finite model, in the strategic setting of the
  steerability note: behaviour maps and partitions into cells, the capabilities p and q, S_r⁺
  and S_r, and the fleet aggregates F, which is the default, and F⁰, a named variant, each with
  its additive quantity (default; question C14). (B) For one robot in a sequential model:
  trajectory prevention goals; the capabilities C^g(s) with S_r(s); and the recursion R_e,
  together with R_0 = |G(s)|, through which S_r(s) is bounded from below (R_e is not the
  steerability). The greedy variants of the capabilities and the worst-path product M(s), a
  non-linear instance, are added to (B) (default; question C12).
  Open (question C11; register ST-2): a prevention goal constrains the robot's actions, and
  equation (11) of the steerability note is the probability of the goal event only if the
  robot's action is a function of the state or does not influence the successor. The readings
  are (i) robot actions that are a function of the state, (ii) a state that records the action
  the robot has just drawn, and (iii) the note's simultaneous step, with (11) under the
  hypothesis that the successor does not depend on the robot's current action; the working
  default is (iii), and in every reading histories record the actions taken.
  Open (question C16; register ST-17): whether the strand stops at the definitions and the
  note's Propositions 2, 3, 7, 9(a) and equation (16), or also takes in the results that tie
  steerability to human power (its Theorem 1 and Propositions 10 to 13). Working default: the
  narrow scope; the links to human power are a later, optional task.
  Done (12 December 2026; specification and result in `notes/steerability.md`):
  `SafeAgents/Steer/Strategic.lean` and `SafeAgents/Steer/Sequential.lean`; the tests of L6 (goals
  that read actions, by an automaton) and L12 (the prevention capability and the worst-path product
  are local) pass without a core change; the strand reads nothing of `Metrics/Goals.lean` (task
  2.18; since then `Models/Goals.lean` and `Power/Metrics.lean`);
  the statements of the note were left for task 4.5 (21 of 28 proved since 25 December 2026, see
  there); questions C30 and C31 have no working default.
- 2.3 Responsibility: the unfolding into the tree type of `responsibility_theory`, from a start
  state and for a given set of opened movers (default; question C5). It assumes the label
  condition, that no label occurs twice among the decision moves of the opened players on a
  history from the start state (default; question D8), and it follows the library's conventions:
  successors of positive weight only, and no node with a single successor (default; question
  D7). The labels are the pairs (event type, owner's information state), which also fix the
  menu (task 1.2); resolutions of ambiguity are per history, as in the library
  (default; question B6). The compiled sketch has the unfolding (L16): it takes the model, the
  opened movers, a profile for the others and the start state; its labels are those that occur
  from the start state, so the label type needs no enumeration; that its output is well formed
  is stated under the well-formedness of the model, the condition that the profile is a policy and
  the label condition (`TreeViewWF`), and so is that its leaves are histories (`TreeViewLeaves`).
  The trial file uses the library's own tree type, and the two statements are proved here, once the
  library is a dependency (Open (Stage 2, trial of task 2.3)).
  Further: one of the library's responsibility degrees applied, unchanged, to an unfolded model,
  with an example over ℚ that the kernel evaluates, as a test of the evaluation route (L15) and
  of the enumerations (L13) (default; question D6); the aliases needed to connect its names to
  the framework's.
  Open (question C4; register WP-5): which measure the framework applies first: one of the
  variants 0 to 4 of Heitzig and Hiller (2020) (the lightest import), a further measure of the
  library, or the library's working main measure. Working default: one of the five variants in
  this file; in Stage 4 the five variants first and the main measure second, with every claim
  stated per measure.
  Added (12 December 2026; ruling 49, the user's answer "yes, add the wrapper"): the embedding of
  the library's trees into event game forms, as Section 5.7 describes it. The states are the nodes
  of the tree (its histories), ambiguity nodes are owned by the ambiguity agent, an agent's
  information state is the label of the node's information set where the agent moves and a dummy
  value elsewhere, and wp = 1 at the moves that land in an outcome node (default; question C6).
  Its statements: the image is a well-formed model; and, for trees that satisfy the library's
  `GTree.WF`, `GTree.PosProb` and `GTree.NoUnary`, the unfolding of the image from its root, with
  the tree's agents opened, gives back the tree up to the renaming of labels and nodes
  (default; question D7). With it the library's examples are models of the framework without
  being rewritten: one or two of them are embedded and unfolded again, and the degree of
  responsibility of the measure of question C4 is evaluated over ℚ on one of them. The trial file
  imports the library (read and built, never edited) in place of the structural copy `TreeTarget`
  of `Trial/CoreSketch/Views.lean`, and `TreeViewWF` and `TreeViewLeaves` are stated against the
  library's own tree type.
  Result (13 December 2026): under L16 (Section 6.2, "Result (task 2.3 …)") and in
  `notes/responsibility-bridge.md`, Section 10; `SafeAgents/Resp/Unfold.lean`,
  `Trial/Resp/Embed.lean` (one `sorry`, `roundTrip_renaming`, proved on 24 December 2026 in
  `EmbedRoundTrip.lean`) and `Examples.lean`. The superseded copy `TreeTarget` in
  `Trial/CoreSketch/Views.lean` was deleted on 26 December 2026 (batch 73).
- 2.4 Assistance games: the optional utility label; the AI player's belief as a conditional
  probability; the value as an expected discounted sum. Utility goals are a goal family without a
  volume, the prior over them is a probability that belongs to `CIRL`, and the human's own
  discounting is part of the utility goal (ruling 21).
  Done (14 December 2026; specification and result in `notes/assistance-games.md`; ruling 86):
  `SafeAgents/CIRL/Utility.lean`, `Belief.lean` and `Kitchen.lean`; the two statements then left
  open, `cirlStep_exact` and the reduction of the belief value to the mean value,
  `beliefValue_eq_mean`, are proved since 25 December 2026 (`BeliefPost.lean`, `BeliefMean.lean`;
  task 5.3). `utilValue_eq_pathLaw` is proved for `CommSemiring`
  (22 December 2026); its Fubini step requires commutative scalars. The task's halves of the
  tests of L1 and L3 are passed by the bars of ruling 86 (c).
- 2.5 World-model updating in the sense of belief updating (Section 5.7): an AI player's memory
  and Bayes filter; model hypotheses ϑ chosen by an initial chance or ambiguity move.
  Ruling 54: updating rules are candidates, studied axiomatically like metrics and decision
  rules; the Bayes filter is one candidate, with candidate axioms on updating rules beside it.
  Catalogue of candidate axioms (14 December 2026): `notes/updating-axioms.md`, with rulings 92
  (ruling 88 concerns decision rules only), 93 (lexicographic beliefs are the first device for
  readings of probability zero), 94 (two readings of dynamic consistency for soft rules) and 95
  (belief states as dependency graphs: a memory with a meaning).
- 2.6 Extension point A: a model code with a meaning map into finite models, inside a mental state;
  a learning update of the code (for example Dirichlet counts).
- 2.7 Active inference: expected free energy (risk plus ambiguity) of a policy in an agent's own
  model; the sophisticated-inference recursion on reachable beliefs.
  Done (19 December 2026, for any updating rule; put off at Checkpoint 2, ruling 77, then asked for
  by the user; specification and result in `notes/active-inference.md`, Section 10):
  `SafeAgents/Mind/Inference.lean`, and two statements left open there, settled since (below). The
  expected free energy for any updating rule: the observation of an action is the reading of
  r's own move, the cost is risk plus ambiguity with a logarithm as a parameter, and the
  sophisticated recursion runs on beliefs with the rule's update. Value consistency in r's own
  predictive law and the rule as a policy of the form with a mind hold for every rule; a horizon
  that covers the play exists under the new candidate axiom `BelievesSuccessors` (`bayes`,
  `predictOnly`, `partialBayes λ` satisfy it, `resetAt` and `noUpdate` fail it). The linear form
  of a fixed procedure needs that axiom besides memories that are beliefs given the memory: without
  it the example has 3 against 111/64. Since 25 December 2026 it is proved with one small further
  condition, in three variants (`Trial/Mind/InferenceFixed.lean`); without any it is false
  (`not_sophFixedEqLinear`). Under `bayes` with the own action as an input it is proved as stated
  (`sophFixed_eq_linear_bayes`, `InferenceBayes.lean`), and for decision rules that read the action
  values on the menu, soft rules among them (`sophV_eq_linear_bayes`, `InferenceRule.lean`). The
  two-doors example by the kernel; one number of the specification differs (the classical EFE of
  "look, open the door shown" is 1, not 2: the reading shows the action). Questions C38 to C40 have
  no working default.
- 2.8 Extension point B: the set-valued recursion with explicit stages (state; drawn event type
  and pre-event state; action), as an instance of the generic recursion of task 1.9;
  self-supporting families; how an aspiration crosses the events of other players (signatures
  only).
  Done (12 December 2026; specification and result in `notes/aspiration.md`):
  `SafeAgents/Aspiration/SetValued.lean`; the set-valued recursion is local, with its defining
  equation and uniqueness, and `hullStaged` is its special case (the test of L12 passes); the
  feasibility sets are convex when the continuation sets are, not empty when those and the free
  movers' menus at charged draws are, and sound; self-supporting families lie inside them, and the
  reference hulls of any finite list of policies are self-supporting without an assumption of
  nondegeneracy; five statements (Lemma 1 of the aspiration paper, the converse of
  `mix_subset_convexHull`, the existence of the three propagation steps) are left for task 9.2;
  all are proved since 25 December 2026 (`SafeAgents/Aspiration/SetValuedSplit.lean`,
  `Trial/Aspiration/SetValuedLemma1.lean`).
  Question C32 (how an aspiration crosses events the AI player does not observe) has no working
  default.
- 2.9 Hierarchy: a two-level model with a state map, an action refinement into options, and the
  statement that the composed maps commute.
  Result (tasks 2.9 and 2.13, 13 December 2026; `notes/two-level-models.md`, Section 9):
  `SafeAgents/Levels/Hierarchy.lean` and `Trial/Levels/Entity.lean`, through the gate. Elimination
  in two orders, the commuting square with lumping (for landing laws; a clause on laws of waits
  would fail in the example, by hand), the eliminated model as an event game form, an example with
  two rounds checked by the
  kernel (one well-formedness evaluation exceeds 15 GB, so the check is split in two); the coarse
  player for two members, realisability readings (j) and (u) separated by the coin example. As
  specified, `macroForm_wf` is false (counterexample `LiveExample.not_wf`, a landing law of mass
  0); it now has the hypothesis `hlive`. Since 25 December 2026 no `sorry` remains:
  `macroForm_weight` and `macroForm_wf` are proved (`Trial/Levels/HierarchyWeight.lean`,
  `HierarchyWF.lean`).
- 2.10 An embedded AI player: a toy reality in which an AI player's sensor reading, memory and model
  code are state components and its decision procedure is plugged in as its policy; reopening its
  choice for a counterfactual.
  Result (tasks 2.5, 2.6 and 2.10, 13 December 2026; `notes/mind.md`, Result section):
  `SafeAgents/Mind/Belief.lean`, `Code.lean` and `Trial/Mind/Embedded.lean`, through the gate. The
  memory augmented by a belief and its forward update, the posterior as a normalised forward mass,
  the history filter and a grid filter proved Bayes (`gridFilter_isBayes`); after ruling 54 an
  updating rule is a parameter (`UpdateRule`), with the candidates `bayes`, `noUpdate`,
  `predictOnly`, `resetAt` and `partialBayes`, five candidate axioms and a table of which candidate
  satisfies which (all entries proved since 25 December 2026; for non-negative data AgreesAtPositive
  and ProductForm are equivalent). Model
  codes with meanings,
  `Refers` by reachability (a code read at its own start state refers to itself, so every count
  of the urn code does). The embedded player of `Reality`: 1 label at the AI player's move on the
  route through the mind, 4 on the route through the information. The seven statements that
  remained open in `SafeAgents/Mind/Belief.lean` are proved since 25 December 2026 (task 5.2).
- 2.11 The measurable layer: type signatures of the same core objects with Mathlib's Markov kernels,
  to check early that the two layers can share their vocabulary.
  Done (14 December 2026; specification and result in `notes/measurable-layer.md`; ruling 87):
  `SafeAgents/Measurable/Form.lean`, `Embed.lean` and `Clock.lean` without `sorry`, and
  `SafeAgents/Measurable/Stated.lean` with ten statements then left with `sorry`, all proved since
  25 December 2026 (`Measurable/Proofs*.lean` in `SafeAgents/` and `Trial/`); the law of the waiting
  time is one per whole move. The second half of the test of L4 is passed, with the qualifications
  of ruling 87.
- 2.12 The design counterexamples over ℚ, *with proofs* (they are cheap; (a) to (c) justify
  decision 1, and (d) bears on decision 13): (a) options do not determine counts: two models
  whose macro processes on the retained states have the same attainable joint laws of return
  time and return state have different constants c and kernels K̃ (Proposition 21 of the
  trajectory-power note; the example is that of its Remark 22, which is acyclic, with ζ = 2 and
  rational data); (b) treating sub-moves as waypoints changes counts; (c) at a fixed horizon,
  shrinking the time step without waypoint flags makes counts grow without bound; (d) Tree 1 of
  the dynamic-consistency note: the state-wise power-law rule with β_r = ∞ plays (A, A′),
  although (A, B′) has the lower cost at the root (1237/950 against the rule's 47/36, in an
  exact variant recomputed in Stage 0), so that the rule does not maximise L
  (default; question C3; with η = 1 on the rescaled scale the values are recomputed, ruling 73).
  Three pitfalls named in the design document belong with these examples: the count of a human
  who cannot act has a closed form, which is the reference value for (c); uniformisation
  preserves expected discounted values but adds waypoints, and so changes counts; events that
  coincide are resolved by a fixed order plus hidden information.
  Done (12 December 2026; specification and result in `notes/design-examples.md`):
  `Trial/Examples/Design.lean`, all proved, no core change. (a) With an example of this step (the
  note's remark is not public): equal return laws under every policy, counts 21/16 against
  173/128, constants 5/4 against 41/32, kernels 1/16 against 9/128. (b) 5/4 against 7/4 with every
  move a waypoint. (c) The closed form for every n, unbounded without flags, 1 + (gⁿ)² with them
  (n ≥ 1).
  The pitfalls: uniformisation keeps GAC (the Laplace identity at every rate) and changes the count
  from 5/4 to 11/8; both orders of coincident events with hidden information give GAC 1/2, 1 if
  the human observes. (d) The rule plays (A, A′) with cost 47/36; (A, B′) has 1237/950, the least
  of the four pure policies, so the rule does not maximise L.
- 2.13 An entity as a player (Section 5.1): a two-level example in which one coarse player stands
  for two finer players (two humans in a household, or a fleet of two robots); the condition that
  the coarse player's behaviour is realisable by its members; the members' additive quantity as an
  input of the metric's formula at that blind spot, held next to the metric (ruling 16), which is
  the powerlessness mass for humans and, for a fleet, the additive quantity of the fleet aggregate F
  (default; question C14).
- 2.14 A trial bridge into GameTheory, statements only: the tiny model of task 1.8 compiled into
  GameTheory's `FOSG.Game`, for real scalars, discount rate 0 (with the batch: the weight 1 on every
  move), a fixed start state and resolved ambiguity. It is written at the start of Stage 2, because
  the bridge constrains L3, L4 and L7, and it is the first file that needs GameTheory as a Lake
  dependency (question A2, answered).
  The dependency is added pinned at GameTheory's release tag. The maintainer is contacted after
  the trial, when a bridge theorem is planned, with a text that the user approves then (question
  B7, answered 3 December 2026). The specification of the trial is in `notes/gametheory.md`
  (Addendum 2).
  Done (3 December 2026): `Trial/GameTheoryBridge.lean`. The compilation exists for every
  well-formed real game form, with every proof field of GameTheory's structures proved; one
  statement, on the law of the state, is left without proof. L3, L4 and L7 need no change; the
  file's header lists the findings and the awkward spots.
  Amended by the batch (rulings 4 and 12): the bridge is about profiles, so the behaviour it
  compiles is uncorrelated by its type; no hypothesis `Uncorrelated` is taken (L16).
- 2.15 World-model updating in the sense of model revision (Section 5.7): one coarse state–action
  pair delegated to a sub-model, with its guarantee and ceiling, that is the lower and the upper
  bound over the unresolved choices, computed from the sub-model and not stored: inputs of the
  metric's formula at that blind spot of the coarse model (ruling 16). How nested models enter was
  open (question C22); question C22 is overtaken by rulings 11 and 13 to 16, and models of partial
  scope are designed anew at Stage 6 (Section 5.9).
  Done (18 December 2026 on the other branch of `notes/branch-merge-2026-12-19.md`, ported to
  `main` on 19 December 2026; specification and result in `notes/model-revision.md`):
  `SafeAgents/Levels/Revision.lean`, all proved, in the audit; no change of the core or of
  `SafeAgents/Power/Inputs.lean`. A sub-model beneath one coarse (state, draw, action) is given by
  an entry law, an exit map and the unresolved movers (question D25). For one resolution its value
  at the pair is one input of the replacement form (`subValue_eq_input`), so the refined value is
  `linValueRepl` with that input (`refined_eq_repl`). The guarantee and the ceiling are the
  state-wise minimum and maximum over the unresolved choices (`subGuar`, `subCeil`, by the core's
  `withChoice`); the coarse value read with them bounds the refined value for every resolution
  that gives a policy at the draws (`readValue_bracket`), and is exact when nothing is unresolved
  (`readValue_exact`). They are not affine in the continuation values, so they are not inputs of
  the replacement form and are valid for one vector only (question C21; `guar_not_input`,
  `one_vector_only`); a pair of inputs as a range is valid but loose; for responsibility the
  bracket bounds the likelihood (`likelihood_bracket`; question D26). The ends are state-wise: they
  are attained by state resolutions where every draw comes from one state (`OneSource`), and need
  not be otherwise (`guar_not_attained`), since `withChoice` reads the source state of a move; for
  optima on information states they are bounds (ruling 65; question D11).
- 2.16 The aspiration rule as a decision rule with memory, next to task 2.8: a policy together
  with a memory update, on a model augmented by a memory type. First with the aspiration as a
  function of the AI player's history of states and own actions, stored as a finite label with a
  meaning map into sets (L6). The file also checks that a rule which writes memory as part of
  its action can be written against the unchanged core, with the signature whose actions carry
  the memory state to be written (L3) (default; question C26).
  Done (12 December 2026; `notes/aspiration.md`): `SafeAgents/Aspiration/Rule.lean`; the form
  augmented by a memory type, the rule with its value and the invariant theorem (the paper's
  Algorithm 1), the history as the label with a meaning map (the test of L6 passes), and the
  guarantee from a statement left for task 9.2 (`feas_eq_values_hist`; also `exists_rule`; both
  proved since, see task 9.2); the
  test of L3 is recorded there (the core's `withMemory` needs a restriction to a set of movers).
- 2.17 A large model for the table evaluator (L15): a generated grid model with at least 2,000
  reachable states, each move reaching two or three of them. It tests whether the list of states
  of task 1.12 can be produced at acceptable cost and whether the lookup in the table, whose cost
  grows with the square of the number of listed states, dominates; if it does, a table indexed by
  layers of the rank or by a search tree is tried.
  Measured (12 December 2026; `notes/design-examples.md`, Section 8): `Trial/Examples/Grid.lean`,
  a grid with 2,440 states, all proved; the file takes 117 s, of which `closedB` 39 s and the table
  of GAC 60 s, about 35 s of it the lookups, so the lookup dominates. `reachableStates` (task 1.12)
  does not evaluate in the kernel: its sort `List.mergeSort` is defined by well-founded recursion,
  and the search alone took 65 s on 185 states; the file uses a generated list, whose check holds by
  the general theorem. Remedy (14 December 2026): `Trial/Examples/EvalRemedy.lean`, in the core
  since ruling 76; the listing by rank evaluates in the kernel, and the search tree halves the
  table's lookups (L15).
- 2.18 The batch move into the layout of Section 7.3 (decision 17), after the trials of tasks 2.1
  and 2.2 and before the checkpoint (questions 11 and 12 of Section 10 are answered). One existing
  file moves: `Metrics/Goals.lean` is split. Goal labels, meaning maps, goal specifications and the
  humans' policy models go to `Models/Goals`. The discounted first-hit probabilities, the sequence
  capabilities and `capability`, with their variants over the others' choices, go to `Power/Metrics`
  as candidates, or to `Models/` under a name that belongs to no strand, if the trial of task 2.2
  shows that steerability reads them (decision 17). Every lemma, the transfer lemmas included,
  follows the definition it is about. No statement changes, and declarations keep their names; a
  rename that the move into `Models/` calls for is listed in `NAMES.md` in the same batch. The batch
  also contains: the import lines and root import files; the layer rules of
  `scripts/check_sources.py` (the core, then `Models/`, then the strand libraries); the import lines
  of the trial files; and every citation of a moved declaration in the documents, the checkpoint
  notes included, each of which gets a dated line saying that its paths were updated. It is made as
  one commit through the gate, with `scripts/check_cites.py` passing (rules 10, 19 and 30).
  Done (14 December 2026): `SafeAgents/Metrics/Goals.lean` is split into
  `SafeAgents/Models/Goals.lean` (`Meaning`, `GoalSpec`, `GoalPolicy`, `AimPolicy`) and
  `SafeAgents/Power/Metrics.lean` (`hit`; `gac` with `gacBelow`, `gacKernel`, `gacStaged`,
  `gacTable`, `gacMinOver`, `gacMaxOver`, `gacChoiceTable`; `Leg`, `seqKernel`, `seqConst`,
  `seqCap`; `capability`; every lemma with its definition, the transfer lemmas included), under
  the root files `SafeAgents/Models.lean` and `SafeAgents/Power.lean`. No statement and no name
  changed, so nothing is added to `NAMES.md` as a rename; the trial of task 2.2 found that
  steerability reads none of the quantities, so they are candidates of `Power`. Check 4 of
  `scripts/check_sources.py` enforces the layers (the core; `Models/` and `Axiomatics/`; the strand
  libraries; `Rules/` and `Bridges/`; `Examples/`). The import lines of `Examples/Toy.lean` and of
  six trial files, and the paths of the documents, were updated on the same day, each document
  with a dated line. The same batch applied ruling 61: `Profile.Legal`, `legalB` and `exists_legal`
  are `Profile.IsPolicy`, `isPolicyB` and `exists_isPolicy`, with `StatePolicy.IsPolicy`,
  `StatePolicy.IsPolicyAtDraws`, `InfoPolicy.IsPolicyOn`, the trial's `Profile.IsPolicyFor` and
  every lemma whose name contained `legal`, in the core, the trial files and the documents; the
  docstrings say "a policy" or "on the menu"; `NAMES.md` lists each rename. No statement changed.
- 2.19 The independent parallel evolution (ruling 47). The user: "two models evolving on the same
  continuous time axis independently side by side, with a race between their decision points
  determining who moves next and in which of the two models." It is the product that the user's
  world model calls for: the times at which a human can decide are set by nature (a threshold of a
  dynamical variable, or an event rate that depends on the state). The synchronous product of the
  Round domain is its special case with common steps of one duration; the sequential composition and
  the serial product are not products in this sense (ruling 47). Not yet defined anywhere. (a) *A
  general type of duration law (ruling 48).* The user: "the framework must use a fully general type
  of duration law. the current world time can easily be assumed part of the state since models are
  acyclic anyway." So the core does not restrict the laws of waiting times to a family: the type of
  duration laws is a parameter of the event game form, a metric reads a law only through its weight
  function (Section 2.7 of `notes/model-design.md`), and the finite family of pieces
  (`SafeAgents/Core/Wait.lean`) is one instance, for exact arithmetic over a field. Done before
  Checkpoint 2, since it changes the core: specified in Section 2.14 of `notes/model-design.md` (the
  type `D` of laws a parameter with the finite family as default; the classes `NoWait` and `WaitWF`,
  which are all that the core asks of `D`; the named predicate `TimeInState`; the instance of
  probability measures on [0, ∞) over the real numbers with the Laplace transform as the standard
  weight), checked independently on 12 December 2026 (one error: `TimeInState` with a fixed duration
  on every move excluded every form with a sub-move; it now puts the duration on the moves that end
  an event and keeps the time along sub-moves), and in the library since 12 December 2026 as the
  core batch of the checkpoint, with no trial file changed. The race of two laws is not asked of
  `D`: the product of (b) is defined on forms with the time in the state. Results that stay about
  the finite family as an instance (by hand; checked independently on 11 December 2026 in the
  private check of the review of weaker forms, and corrected): the race of two clocks is a clock,
  and that of a clock with a fixed duration is the mixture of Section 2.2, so the waits of two
  states that are one race each race to one race, within the family; the race of a cut clock, as a
  law, with a clock or with a cut clock is not in the family (the density of the minimum continues
  to negative values, which no finite mixture of finite sequences of the pieces does); since a law
  is attached to a move, a product that races the laws of drawn moves leaves the family even for
  single pieces; only clocks are memoryless; the laws whose densities are, on finitely many
  intervals, sums of polynomials times exponentials, with finitely many atoms, are closed under
  sums, mixtures, and minima and maxima of independent laws, and over a field without an exponential
  need a table of numbers E(r, d) for e^(−r·d) with E(r + r′, d) = E(r, d) E(r′, d) and E(r,
  d + d′) = E(r, d) E(r, d′), and the non-negativity of densities, as named properties. (b) *Define
  the product* on the event game form: states, with the world time in the state (ruling 48 (b): the
  age of a pending wait is the current time minus the time at which it began); the race; the
  information of the movers; simultaneous events (events of duration 0, ties): an order of the
  components or one joint sub-move; goals g¹ × g²; goal-wise product policies. (c) *State:* on
  models of the Round domain with equal horizons it is the synchronous product; sampled at common
  ticks under product policies, its law at the ticks is the product of the sampled components
  (ruling 47 (d); the private review of weaker forms, Section 2.10, by hand and checked by
  computation). (d) *The composition axioms on it* (private review of weaker forms, Section 2.10; by
  hand, checked by computation and independently): (I7) fails for (1) and (2) at every rate above 0
  (persistent goals: a pair's capability E e^(−ω max(τ₁, τ₂)) is at least C¹ · C², with equality
  only where one goal holds now); for a component decided at once (one event of duration 0, then
  static) capabilities multiply exactly, and with the first claim of Proposition 2 that form of (I7)
  forces equation (2) on (G1) models, without a delay axiom. Status: added under ruling 47 (11
  December 2026); (a) and the states of (b) before Checkpoint 2, since the general type of duration
  law changes the core (ruling 48); the rest before task 3.8 (d) uses a product other than the
  synchronous one.
  Result ((b) to (d), 13 December 2026; `notes/parallel-evolution.md`, Section 10):
  `Trial/Parallel/Product.lean`, `Clocks.lean`, `Relations.lean` and `Examples.lean`, through the
  gate. The product `EventGameForm.parA` stores the pending draw in its state and makes
  simultaneous events one joint event (ruling 55); the clock product `parC` has joint instants.
  With the joint event, (c) is stated as above: one event of the product is one round of the
  synchronous product, for pair goals of every reach kind (`parA_sync_round`, `parA_sync_gac`;
  without proof). The proviso of (PE2) is still needed (evaluated). Findings: the tie is known at
  the race, so a pending draw across time is not needed (a variant to revisit); `InstantSubmoves`
  fails for `parA` (by hand); the rank law needs the actions on the components' menus (by hand;
  `parA_rankLaw` takes `ParMatched`). 18 statements are left as `sorry`. The user's review of the
  statements
  of part (e) adds a reading of (I7) on `parA` (13 December 2026).
- 2.20 The Tick domain (ruling 56): discrete times with events of duration 0. *Not the primary
  domain since ruling 82 (14 December 2026); by ruling 83 it is the part of the SemiMarkov domain
  with integer times and durations 0 or 1.* A predicate on event
  game forms with the time in the state and waits fixed at 0 or 1, the goal and policy data of the
  Round domain, and weak coverage in place of coverage (ruling 59: at every state every counted
  human has a goal of positive capability); goal persistence as a named axiom (ruling 59); the
  statements that `parA` (task 2.19), adding a goal and adding a human do not lead out of it, and
  that the Round domain is contained in it (ruling 62); the axioms of part (e) whose wording says
  "one step later" read in time; the levels T and L weighted by time; the candidate axiom of time
  refinement (inserting an event of duration 0 that changes nothing else, or splitting a wait,
  leaves the metrics unchanged). Open, by hand: that capability depending only on the law of the
  hitting time forces f ∘ F affine in Proposition 1; that Proposition Z2 holds on the domain.
  Status: added under ruling 56 (13 December 2026); before Checkpoint 2, since the statements of
  part (e) are stated on both domains.
  Phase 1 (13 December 2026): specification `notes/tick-domain.md`. Findings (by hand): without the
  round clauses the Round domain is a strict part of the Tick domain (ruling 56's "its part without
  events of duration 0" needs the round clauses and coverage, under which `parA` leads out:
  question QM1); durations are fixed when an event starts; dependence on the law of the hitting
  time ((C1c)) with continuity forces C to be a strictly increasing transform of formula (1);
  splitting a wait cannot leave power unchanged under the reading of T per event (question QM2);
  under weak coverage `parA` is partial, and goal persistence restores closure; under weak coverage
  (I6a) forces f = αx^ζ; the conflicts of (I7) remain.
  Ruling 62: QM2 in the instant reading (T reads P at every instant, the time waited in the state);
  QM1 by the default, no round clauses; the Round domain is contained in the Tick domain.
  Phase 2 (13 and 14 December 2026; `notes/tick-domain.md`, Section 8): five trial files,
  `Trial/Power/TickDomain.lean` (all proved, among them the inclusion of the members of the Round
  domain with a time horizon, `IsRound.toTick`),
  `TickModel.lean`, `Trial/Parallel/TickProduct.lean`, `Trial/Power/TickReadings.lean` (for the
  planned basis of ruling 63) and `TickExamples.lean`; 15 `sorry`; through the gate. Findings:
  coverage gives weak coverage only if the goal sets satisfy their laws (corrected form proved); a
  pair of persistent goals is not persistent in `parA`, and goal persistence restores the closure of
  weak coverage only at fresh start states (counterexamples by the kernel; corrected forms stated);
  under the instant reading a split wait leaves the value unchanged (an example).
  The SemiMarkov domain (rulings 82 to 85; specification `notes/semi-markov-domain.md`). Phase 2
  (14 December 2026; Section 11 of the note): `Trial/Power/SemiMarkovDomain.lean`,
  `SemiMarkovModel.lean`, `SemiMarkovReadings.lean`, `SemiMarkovExamples.lean`,
  `Trial/Parallel/SemiMarkovProduct.lean` and `Trial/Power/RoundCopy.lean`; the record generic in
  the type of laws (ruling 85 (a)); positive weights (85 (b)); both readings of T and L (85 (c));
  the inclusions and the copying by round count of ruling 84 proved without `sorry`; 16 new
  statements left with `sorry`; through the gate.

*Checkpoint 2 (freeze of the core interface, version 0.1).* Every trial file typechecks against the
unchanged core, or the core was changed once, in one batch, and everything was checked again (the
batch of ruling 48 was made on 12 December 2026, before the trials of tasks 2.2 to 2.17; Section
1.6); the user has reviewed the statements of task 2.1 (b) to (e); the representation of domains is
fixed by the criterion of question 13 of Section 10, and the checkpoint note states the comparison;
the batch move of task 2.18 is made; a claims audit (rule 34). The checkpoint note lists every
awkward spot (encoding overhead) and how it was resolved, reports the result of the test that task
0.5 named for each representation choice, and proposes options for L9. The questions of class B are
answered before the freeze, except those that have moved: B1 and B2 (to task 3.2) and B4 (to the
axiomatics of Stage 3, with the freeze of decision 1). The user approves the freeze.
Passed (14 December 2026; ruling 96; `checkpoints/CHECKPOINT-2.md`): the core interface version
0.1 is the library `SafeAgents` as at commit `1cf89b5`.

*What to look for.* Universe levels when models are stored in states (codes avoid this); beliefs
after histories of probability zero (L9); dependent action types, and casts between action types;
information maps under which the label condition fails (such models are outside the
extensive-form view), and uses that need one of the two recall predicates; the label condition
and these predicates take the place of "perfect recall" as a single notion
(default; question D8); enumerations that block kernel evaluation; a view or bridge that needs a
law which the core does not state; anything that forces ℚ or ℝ into the core.

#### Stage 3: EMPO end to end (finite layer): axioms first, formulas later

*Purpose.* Characterise the EMPO power metrics from axioms, then state the formulas the axioms
select inside the framework and prove the main structural results. The axioms come first; formulas
come later (the user, 3 December 2026). Task numbers are identifiers (they are cited in the
notes); the order of work is the order below.

*Tasks.*

*Phase A: axioms (tasks 3.8, 3.4, 3.5 and 3.11, in this order).* It starts from the statements of
the trial of task 2.1, which the user has reviewed at Checkpoint 2, and proves them. A definition
(the domain in the representation fixed at Checkpoint 2, an abstract object, an operation, an axiom
as a predicate) moves from `Trial/` into `Models/` or `Power/Axioms` at the start of the phase; a
theorem moves when it is proved, since the library admits no `sorry`. Neither is reworded on the way
(rule 37). Like the whole stage, the phase starts after Checkpoint 2 (Section 7.2).

- 3.8 The axiomatic characterisations of the power metrics (GAC, IP, PP, TP, LP, and the trajectory
  count), as a main task (decisions 15 and 16; the user's decisions of 3 December 2026), each split
  into necessity, independence and sufficiency. The source is the paper itself: its setting, axioms
  and propositions are stated in Lean directly from the paper, without an intermediate write-up.
  Files: `Power/Axioms`, and `Models/` for the domain and the operations (Section 7.3). Scalars as
  decision 15 fixes them: everything over the generic field where possible (domain, abstract
  objects, operations, axioms, sufficiency, algebraic steps), necessity over ℝ. Steps, in this
  order; the statements of (a) to (c) are those of the trial of task 2.1:
  (a) The Round domain (decision 16): the paper's setting S-ADT under its coverage condition, that
  is, discrete time, steps of equal length, a state that everyone observes at each step, many humans
  and one robot, a finite acyclic stochastic game form with terminal states, goal sets with coverage
  (G1). No discount factor belongs to the domain (the user's ruling, 3 December 2026; Section 4.7):
  "steps of equal length" says that time is discrete and every step counts alike. It is a class of
  event game forms with their goal and policy data, in the representation fixed at Checkpoint 2, not
  a model type beside the core. That the paper's metrics on it agree with the framework's is task
  3.1 (Phase B).
  Amended by the batch (rulings 2, 12, 22 and 28; decision 16): a domain is a set of pairs of a
  world model and the modeller's record; the models of the Round domain are given directly with
  π_H(g_h) and π⁰_H, every goal has the volume 1, the move that ends a step has the law `fixed 1`,
  and the paper's candidate is defined on the models with a constant population.
  Amended at Checkpoint 2 (rulings 82 to 85): the framework's own results, characterisations
  included, are stated on the SemiMarkov domain; the paper's claims are checked on the Round
  domain, and results that differ are stated on both (ruling 82 (c)). A statement on the Tick
  domain reaches every member of the Round domain through the copying by round count (ruling 84;
  for the abstract objects under the candidate axiom `AxiomRoundCopy`). The SemiMarkov domain asks
  positive weights; unweighted statements take unit weights as a hypothesis, and T and L have two
  readings, per event and per instant (ruling 85). Step (d)'s order of work follows (6) of the
  workflow below: the paper's setting first, then the SemiMarkov domain.
  On the Round domain (I1) to (I4) do not give the separable form; the finding is recorded, and with
  (I7-S) added they do (`firstTheoremIP7S`, from Q1 for sequences, which is proved; ruling 97;
  `notes/phase-a-gac-ip.md`, Section 4).
  The second part concludes there strict convexity on `[0, c]` for every capability `c < 1` that
  occurs, the printed form on the SemiMarkov domain (ruling 98).
  *Done, step 1 of Phase A (15 December 2026):* the move of the reviewed definitions of the power
  strand into the library, unchanged (rule 37): 914 declarations in 37 modules of
  `Axiomatics/Classical`, `Models/`, `Models/Domains/` and `Power/Axioms/`; claims, statements with
  `sorry`, the paper's formulas, examples and tests stay in `Trial/` (`notes/phase-a-move.md`).
  The steps F1 to F3 and F7 of `notes/phase-a-gac-ip.md` are in `Axiomatics/Steps`.
  (b) The abstract objects: each level as a function on the models of the domain, with no formula
  (task 2.1 (c)); that a level reads only what the level below delivers is an axiom ((I1), (P0),
  (T1), (L1)), not part of its type. And the operations on models that the axioms speak about
  (adding an unreachable goal, discounting all capabilities alike, transfers, adding an all-powerful
  human or a final state, prepending, swapping, products of game forms), each defined precisely and
  with the statement that it does not lead out of the domain; an operation that does is reported
  (decision 16 (b)). Where the paper leaves an operation open (the product of (I7) and its
  analogues; question E2), each reading is defined and named. The product is a partial operation:
  it is considered only for components with the same time horizon (the user's ruling, 3 December
  2026; Section 6.4 of `notes/power-axiomatics.md`).
  (c) The axioms as printed, as Lean predicates on the abstract objects and the domain, with the
  paper's codes (C1)–(C6), (I1)–(I7), (P0)–(P8), (T1)–(T8), (L1)–(L5); an axiom under another
  reading of an operation, a modified axiom and a new one (for example those that select the GAC
  level's f and F) get new codes, recorded in Section 2 of `notes/power-axiomatics.md`.
  The axioms are stated first for models without exits (ruling 12). Axiom (C1) is formalised without
  its clause that the others' policy "is averaged over all possible goals": the capability depends
  only on the probabilities of trajectories under π_r and π_H(g_h) (ruling 22 (i)); every other
  axiom is formalised as printed.
  (d) Necessity and consistency: what the axioms imply, level by level in the order of the chain,
  GAC, IP, PP, TP, LP (the user, 3 December 2026): GAC with the further axioms that fix f and F,
  then each level on the forms below it, through the reductions to Q1–Q3 (below). The
  functional-equation steps are stated once, on value profiles and without models; each result on
  models names its domain and the realisation lemmas through which those steps apply (decision 16
  (c)). A set of axioms without a model is an impossibility theorem.
  (e) Independence: for each axiom, a model of the others that violates it, over ℚ and lifted
  to every field. Such models are counterexamples, not candidates.
  (f) Sufficiency of the forms that (d) delivers, over the generic field in log-free form, with each
  axiom checked (rule 34). Only here does a formula become an adopted metric; until then the
  formulas in `Power/Metrics` are candidates.
  (g) The bridge G0 and the generalisation steps G1 to G6 (`notes/power-axiomatics.md`): on
  tree-shaped games with singleton goals, the axioms restated for the trajectory count as an
  abstract object, and its form derived; then one kind of data at a time, each step with a
  compatibility axiom. The count's treatment of unequal step lengths, of weights of states, humans
  and actions, and which events enter a trajectory goal's event sequence (question B4) are
  consequences of stated axioms, not choices. G0 narrows the domain and replaces GAC and IP by one
  abstract object, the count, which a compatibility axiom ties to IP; each of G1 to G6 widens the
  domain. Every step states its domain, and on a new domain a characterisation is proved anew, not
  inherited (decision 16 (a)). Result (18 December 2026, wave 11): G0 is proved in Lean
  (`notes/phase-a-g-semimarkov.md`, Section 4; `SafeAgents/Power/Axioms/CountTree*.lean`), with one
  claim of the note corrected (the second example of 4.5). G1 is proved in Lean on acyclic graphs,
  the compatibility with the unfolding read as (CN1) on the larger domain (`firstTheoremCountGraph`,
  `firstTheoremCountGraphN2`, `CountGraph.lean`), and B4 with it: the count of goals as states meets
  (CN1) there only for `ζ = 1` (`stateGoalCountFailsREC`, `CountGraphB4.lean`). G2 is proved with
  the shape in which (W2) is stated taken as an axiom (`firstTheoremCountWeighted`,
  `CountWeighted.lean`); without the shape, from count axioms read on triples, it is false
  (`not_firstTheoremCountWeightedAx`, `CountWeightedAx.lean`), and with the compatibility at every
  mass it is proved, without (CW4) and (CW6) (`firstTheoremCountWeightedAll`,
  `CountWeightedAll.lean`). G3 is proved on the rule of a state (`firstTheoremCountDuration`,
  `CountDuration.lean`). Result (25 December 2026): G3 is proved on SemiMarkov models with
  durations, the shape taken as a premise: the count is D-t, and D-t meets the axioms
  (`firstTheoremCountSMFull`, `dtCount_axioms`, `Power/CountSM*.lean` in `SafeAgents/` and
  `Trial/`), while the per-state count fails the split of a wait and (R0)
  (`not_perStateCount_split`). The random waits of G5 are settled on the rule of a state
  (`Trial/Power/CountRand*.lean`), and G6 for the weights of actions on the kernel of one
  contribution (`Trial/Power/CountAct.lean`) and on trees whose actions have volumes
  (`CountActTree.lean`, `CountActLink.lean`). Open: G4, and G5 and G6 on models and with several
  robots. (h) Started on 25 December 2026 (ruling 121; first asked for by the user on 3 December):
  axioms that state properties of IP directly, on models and without reference to goals, to find
  which of them distinguish the power metrics from metrics based on channel capacity, in particular
  `KlyubinEmpowerment` (`notes/power-axiomatics.md`). *State (25 December 2026, first round;
  `notes/goal-free.md`, `Trial/GoalFree/`):* five axioms on situations (plans with laws on outcomes,
  volumes, delays) hold exactly for the IP of the published note, `ζ ≥ 1`, `r ≥ 0` (`goalFree_iff`),
  also over several rounds (`goalFree_rounds`); none can be left out; `KlyubinEmpowerment` meets
  four and fails the fifth, "a fair lot in the place of the choice between two separate situations
  costs exactly one bit", and so does every metric that orders the situations as it does
  (`not_lotLoss_of_order`); on nine more axioms the two differ. *Second round (25 December 2026,
  ruling 122):* six axioms hold exactly for `KlyubinEmpowerment` (`klyubin_iff`). Its
  entropy-regularised version `E^ζ` (`regKlyubin`, with volumes and delays) is at most `ζ` times IP
  for every `ζ > 0` (`regKlyubin_le`), also over several rounds and with a discount for each round
  (`roundsCapacity_le`), and the two are equal without chance. Five common axioms and the arithmetic
  mean of the numbers of options `2^X` after a lot that is seen hold exactly for `ζ` times IP
  (`optionsMean_iff`), with the geometric mean exactly for `E^ζ` (`regAxioms_iff`). How well the
  outcome predicts a person's goal lies between a floor in terms of the chances to attain the goals
  and `KlyubinEmpowerment` (`floor_le_goalInfo`, `goalInfo_le`), and `E^ζ` has a lower bound in
  terms of IP (`regKlyubinEmpowerment_between`). Between the two lies a family with one more number
  `β` between 0 and 1, the order of the mean after a seen lot (`betweenPower_axioms`); it grows with
  `β` and tends to `E^ζ` for `β → 0` and to `ζ` times IP for `β → 1` (`betweenPower_zero`,
  `tendsto_betweenPower_one`). If the number of options does not rise on average when a lot is drawn,
  only `ζ` times IP is left (`options_noGain_iff`). Each metric of the family is the greatest `E^ζ`
  over all worlds with other chances if each bit of change costs `ζ − 1 + 1/β` bits
  (`familyPower_bent`), and the axioms allow no price below `ζ` (`price_iff`). The five common
  axioms, some mean after a seen lot, and no gain on average through such a lot hold exactly for the
  family with its two ends (`family_iff`, `betweenPower_unique`). *Several persons and power over
  time (25 December 2026):* four axioms on groups name no goal either, and neither do the axioms on
  the rule for one move. Together with the five axioms for one human alone they hold exactly for the
  complete metric of the published note (`people_iff`, `complete_iff`); the same works with the
  lists for `E^ζ` and for the family. An axiom that treats chance for one human and inequality
  between humans alike excludes "no compensation" (`people_veil_iff`, `not_veil_of_noComp`), and a
  lot that everybody sees is no gain on average for all if it is none for one human
  (`groupPower_lotNoGain`). *Random times (26 December 2026; Section 15 of the note):* the same
  five axioms, asked of prospects, in which the time to an outcome is random with any law, a plan
  may come to nothing and there may be any number of plans, hold exactly for the metric of the
  published note with its mean discount (`prospectAxioms_iff`); so do the axioms on groups and on
  the rule for one move for its complete metric (`prospect_complete_iff`), and its count over
  several rounds is the published recursion (`prospect_journeys`). That every plan comes to nothing
  with the chance `1 − p` costs `log₂ (1/p)` bits (`HasNumbers.loss`). There no metric that meets
  the first four axioms takes the mean in bits after a seen lot, if a choice between two outcomes
  is worth more than one outcome of the same total volume; so `E^ζ` has no counterpart
  (`ProspectShared.not_bits`, `not_regProspect`). On hierarchies of
  models, with hand-overs and an edge, the same axioms hold exactly for the complete metric of the
  published note with a free unit of long-term power, with exactly one choice of the six numbers
  (`hier_iff_unique`, `HierComplete.lean`); of its twenty conditions three follow from the others,
  and none of the other seventeen can be left out (`hier_needed`, `HierNeeded.lean`). Where plays
  may never end, one axiom more, that the values are the limits of those for cut plays, gives the
  same result (`hierEndless_iff_unique`). With any number of outcomes the metric is an integral,
  `(1/ζ) log₂ ∫ m^ζ dv`, and the five axioms with one more, that power is what finite descriptions
  show, hold exactly for it (`wideAxioms_iff`, `WideForm.lean`). Where the volume is finite and the
  densities are bounded, the five axioms suffice if finitely many outcomes give a real number
  (`bounded_iff`, `WideIff.lean`), and neither condition on volume and densities can be dropped
  (`WideBeyond.lean`). On situations the five axioms with any increasing scale after a seen lot
  hold, where the chances of the outcomes matter, exactly for one metric for each order `β ≤ 1` of
  the mean and each admissible pair of the two other numbers, orders below 0 among them
  (`everyOrder_iff`, `Trial/GoalFree/EveryOrderIff.lean`); where only counts which outcomes are
  possible, every such metric lies between a least and a greatest one with the same two numbers
  (`onlyPossible_range`, `Trial/GoalFree/OnlyPossibleIff.lean`), and in each situation all values
  between them are taken (`onlyPossible_values`, `OnlyPossibleValues.lean`). For prospects the
  family between the two has a list of its own, for exactly one choice of its three numbers
  (`prospectOptionAxioms_existsUnique`, `ProspectsFamilyIff.lean`); its axiom on seen lots follows
  from the other five
  (`noLotAxioms_iff`, `NoLotsFamily.lean`). If neither volumes nor delays matter and a free choice
  between two sure outcomes gives one bit, the four axioms that IP and `KlyubinEmpowerment` share
  hold exactly for the capacities of all orders `0 < α < ∞` and, as the case `α = ∞`, IP with
  `ζ = 1` (`menuAxioms_iff`, `Trial/GoalFree/AllOrders.lean`).
  The goal-revelation paper (Ruiz-Serra, Gavenčiak and
  Heitzig 2026) proves a chain from a floor of IP through goal revelation to `KlyubinEmpowerment`,
  and its Propositions 2 and 3 are test cases for such axioms (`notes/revealing-goals.md`).

  *Workflow for characterisations* (provisional, 3 December 2026; modelled on the responsibility
  work, whose prompt log is in private storage; may change). (1) Axioms first: a level's work starts
  from its axioms and the operations they use, never from a candidate formula. (2) An axiom
  glossary: code, informal statement, source (as printed, modified, new, a draft of the user), Lean
  statement; a code keeps its meaning, and the entry for (C1) notes the one clause that is left out
  (ruling 22). (3) A loop driven by the user's questions, proposed axioms,
  constructions and small test cases: a precise version with its ambiguities named; a quick
  prototype check, reported as p✓ or p✗ (rule 7); Lean proofs and counterexamples by agents in the
  background, one Lean step at a time (rule 39), so the user can go on asking. (4) Candidate
  formulas (the paper's pragmatic choices, the count of the trajectory-power note, the variants of
  the user's draft) come later: after the axioms of their level are stated in Lean, as rows of a
  verdict matrix that records which axioms each satisfies; they are test objects, not proposals. (5)
  The user decides plausibility, weakenings and trade-offs; the report states what each choice
  costs. (6) Special cases first: the paper's own setting and characterisations first (the user, 3
  December 2026), then the trajectory-goal form on trees with singleton goals, derived from the same
  axioms and generalised first, since it has one level of aggregation less; the general goal-set
  version is generalised afterwards; each generalisation satisfies a compatibility axiom and may
  take the role of axioms of the special case (for example a symmetry among states by consistent
  weighting), which stay as candidates: no axiom replaces another.
  (7) The goal is a characterisation; if it is not reached, the result is the impossibility theorems
  and the Pareto front of the candidates over the axioms and their weakenings. No formula is
  adopted as the metric; the paper discusses the variants (ruling 109). The discounted first-hit probabilities
  and sequence capabilities of `Power/Metrics.lean` (Stage 1, in `Metrics/Goals.lean` until task
  2.18) are quantities of the linear machinery; in Stage 3 they are candidates like any other, not
  the adopted GAC.

  The necessity proofs share three representation results, used as named hypotheses (rule 8a): (Q1)
  the quasi-arithmetic representation, Φ = F(Σ f(xᵢ)) on finite lists (additive separability) and
  Φ(ℓ) = F(E_ℓ f) on lotteries; (Q2) invariance under scaling or translation forces f to be a power,
  a logarithm, an exponential or affine (functional equations of Cauchy and Pexider type under
  monotonicity); (Q3) composition additivity forces F to be a multiple of log₂. Each
  characterisation is then an algebraic reduction of the level's axioms to the hypotheses of Q1 to
  Q3. Since 25 December 2026 all of them are proved in the library: Q1 for sequences and for
  lotteries (`quasiArithRepSeq_holds`, `quasiArithRepLottery_holds`), Q2 for shifts and for factors
  (`invariantGeneratorShift_holds`, `invariantGeneratorScale_holds`) and Q3
  (`additiveOuter_holds`). The statements keep them as named arguments; the main theorem of each
  level without any of them is in `SafeAgents/Power/Axioms/UncondQ1.lean`.
  Q1 to Q3 are stated in the trial of task 2.1 (e); the first step of Phase A carries out the
  reduction for the first levels of the chain, GAC and then IP. The characterisations have the form
  "the axioms imply the functional form"; the paper does not claim the converse, which the
  sufficiency part adds. No theorem "the metrics satisfy their axioms" is stated without a check of
  each axiom, and results of the kind of paper axiom (I7), composition additivity, are stated with
  their exact hypotheses: by a counterexample found in Stage 0, paper axiom (I7) fails for the
  paper's equations (1) and (2) with γ_h < 1 under a synchronous product (for the user to confirm;
  question E2); with within-step multiplicativity at the GAC level this becomes a conflict between
  (C3) and (I7) on one-shot synchronous products, to be stated as an impossibility theorem under
  step (d).
- 3.4 The weight theorem, a characterisation in the sense of task 3.8 for step G2: if a weight W ≥ 0
  satisfies (W1) and (W2) for all masses in (0, 1], then W(p) = (p/p₀)^(1−ζ) (Proposition 2 of the
  trajectory-power note). The hypothesis W ≥ 0 and the interval (0, 1] of the masses are part of the
  statement. It is stated over ℝ, which the proof needs for its Archimedean step and not only for
  real powers (there is a non-Archimedean counterexample); a version for natural ζ over Archimedean
  ordered fields may be possible. In text that mixes strands, (W1) and (W2) are called the weight
  axioms (default, to be confirmed; register GL-3). The note is in the literature folder; whether
  that copy is the current version is to be confirmed with the user (question D16).
  *Result (17 December 2026):* `weightTheorem` (`SafeAgents/Power/Axioms/Weight.lean`), standard
  axioms, for every real ζ, p₀ ∈ (0, 1] and discounted probabilities q ∈ (0, 1]; p₀ ≤ 1 is needed
  (`weightTheorem_counter_gt_one`). With it: necessity, the independence of (W1), (W2) and W ≥ 0
  (the last by a Hamel-type projection), and the binary reading of (W2), equivalent. Over ordered
  fields with integer ζ the statement holds exactly for the Archimedean fields
  (`SafeAgents/Power/Axioms/WeightField.lean`, `weightTheoremInt_iff_archimedean`).
- 3.5 Goals, in `Models/Goals`, needed by steps G1 to G6. The labels and meaning maps of Stage 1,
  for reach goals and for waypoint-sequence goals, are there since task 2.18; this task adds the
  library version of what task 2.1 (a) tried beyond them, as the batch has replaced it: goal
  families and goal sets with volumes in place of the goal weights, without a goal-averaging measure
  (rulings 3 and 21), and the landing bound with Assumption A; an example of a goal about goals, and
  the predicates for the special goal types of Section 5.5.
  *Result (17 December 2026):* specification `notes/goals.md`. Goal families and goal sets with
  volumes were in the library already. The special goal types, read through a map from the states
  to the labels (decision 6), the liar and the landing bound for the cells of a trajectory goal set
  are in `SafeAgents/Models/GoalTypes.lean`; under the landing bound the capability of every
  sequence of cells is at most its volume, at every resolution (`WorldModel.seqCap_le_volume`,
  `SafeAgents/Power/Axioms/GoalLanding.lean`), with an example that attains the bound
  (`Trial/Models/GoalExamples.lean`). Question B5 and register GO-4 are unchanged.
- 3.11 Limit theorems for the composition axioms (ruling 44; statements to prove later). Ruling 44
  asks when the full forms of the composition axioms that fail as printed, (I7), (P8), (T8) and
  (L5), hold in the limit γ_h → 1 under special conditions. A private review of 10 December 2026
  proposes the statements (a) to (e) below; an independent check re-derived its proofs by hand
  and corrected two statements and several gaps (both private). Their conclusions are checked on
  random examples in exact arithmetic; none is a theorem yet (rule 7). Setting, for all of them:
  two finite acyclic models of the Round domain with one human; their synchronous product, in
  which a component that has ended stays at its last state and the human's policy for a pair of
  goals is the product of the two component policies (one reading of the product, task 3.8 (b));
  equation (1) with one γ_h in (0, 1]; equation (2) with ζ ≥ 1. Δ_I = I(s¹, s²) − I(s¹) − I(s²) is
  the defect of (I7), and Δ_P, Δ_T, Δ_L are those of (P8), (T8), (L5). τ_i is the first time at
  which the goal gⁱ holds under the policy for it (∞ if never), H_i the height of sⁱ, N the number
  of pairs of goals. The limits are over ℝ; the exact identities, in log-free form, over the
  generic field.
  (a) Persistent goals (every goal closed under successors), under (G1):
  0 ≤ Δ_I ≤ log₂(1 + ζ(1 − γ_h) · N · min(H₁, H₂)). So (I7) holds in the limit γ_h → 1, and
  exactly at γ_h = 1, where the strict part of (C3) fails. The limit is not uniform: for every
  γ_h < 1 a fan of k sure branches of suitable length has 2^Δ_I ≥ (1 + kγ_h^ζ)/4. Without (G1) the
  bound fails (the chain of two states s → t with the one goal {t}). A second bound holds with or
  without (G1) and does not grow with N: 0 ≤ Δ_I ≤ ζ · min(H₁, H₂) · log₂(1/γ_h), attained in that
  chain, so the limit is uniform over the models of bounded height (the fans have heights that
  grow with k); it follows from max(τ₁, τ₂) = τ₁ + τ₂ − min(τ₁, τ₂) and min(τ₁, τ₂) ≤ min(H₁, H₂)
  (notes of the replaced session, 10 December 2026, private; re-derived by the main session;
  checked by computation). A proof of the first bound needs: C = E[γ_h^τ;
  τ < ∞] under (1); the capability of a pair of goals is E[γ_h^max(τ₁,τ₂); τ₁, τ₂ < ∞], at least
  E[γ_h^(τ₁+τ₂); τ₁, τ₂ < ∞] = C¹ · C² by the independence of the two plays; 1 − γ^m ≤ m(1 − γ);
  a^ζ − b^ζ ≤ ζ(a − b) for 0 ≤ b ≤ a ≤ 1. The first-order term in 1 − γ_h is a second statement.
  (b) Goals that are sets of terminal states, every play from sⁱ of the same length T_i:
  2^I(s¹,s²) · γ_h^(ζ min(T₁, T₂)) = 2^I(s¹) · 2^I(s²) for every γ_h, so
  Δ_I = ζ · min(T₁, T₂) · log₂(1/γ_h) → 0; with this correction (I7) holds exactly. The same holds
  for trajectory goals that are the complete plays, on trees whose leaves all lie at one height.
  (c) Trajectory goals on trees (step G0 of task 3.8 (g)): the limit holds for prefix events (the
  goal "the play passes through x"; persistent, so (a) applies) and for complete plays of one length
  ((b)). It fails for singleton goals (a goal holds at one state only): at γ_h = 1 the product's
  count is less than the product of the two counts whenever both trees have height at least 1; on
  trees whose leaves all lie at one height it is Σ_n A¹_n A²_n, with A_n the ζ-weighted number of
  paths of n steps. In the chain s → t with the goals {s} and {t}, Δ_I = −log₂(1 + γ_h^ζ) → −1.
  (d) Level P: with one human P = ξ·I, so (a) to (c) carry over to Δ_P = ξ·Δ_I. With several humans
  there is no analogue: even where every I_h adds exactly, equation (3) does not (two humans with
  2^I_h equal to (1, 2) in one component and (2, 1) in the other, ξ = 1). Exact for every number of
  humans is only the shift form of (P5) with a static component in which every human has the same
  number of goals.
  (e) Levels T and L: no limit in γ_h. In the chain s → t with the one goal {s, t}, P = 0 at every
  state for every γ_h, and Δ_T = log₂(1 + γ_r), so (T8) and (L5) fail in the limit γ_h → 1 even
  with persistent goals. Where P adds exactly ((a) at γ_h = 1, or (b) after its correction), the
  defect of the third form of equation (4) at the level T is a covariance term: for plays of one
  length with values of P in [0, M] it is O(η²) as η → 0, and the uncorrected defect is O(γ_r) as
  γ_r → 0; as η → 0 the level T, rescaled, tends to the normalised first form, which (T4) excludes
  as the review reads it. The level L adds no defect of its own when T adds, and inherits that of
  T; the limit ρ → 0 does not remove it.
  *Result (17 December 2026), parts (a) to (c):* proved, standard axioms
  (`SafeAgents/Power/Axioms/LimitI.lean`; `Trial/Power/LimitI.lean` for the paper's I), on the
  product of the setting above, in which a component that has ended stays at its last state
  (`RoundModel.prodStay`, new; `RoundModel.prod` ends when either component ends). (a) the first
  bound under (G1), the limit (`limitI_persistent_bound`, `limitI_persistent_limit`), the fans
  (`limitI_fan`), the chain without (G1) (`limitI_chain_noG1`) and the second bound
  (`limitI_persistent_height`); (b) the identity over an ordered field with natural ζ
  (`limitICount_prodStay_terminal`); (c) prefix events and the chain with the goals {s} and {t}
  (`limitI_chain_singletons`). False as stated: that at γ_h = 1 the product's count is less than
  the product of the counts whenever both trees have height at least 1 (`limitI_swap`: equality
  where the believed behaviours avoid their goals); it is at most that product for any goals
  (`limitICount_prodStay_one_le`), and less under a condition beside it
  (`limitICount_prodStay_one_lt`). The count is Σ_n A¹_n A²_n when the two trees have one common
  height (`limitICount_prodStay_layers`), not for the heights 1 and 2 (`limitI_chains_unequal`).
  Added hypotheses: the sums of the counts positive (log₂ 0 is 0 in Lean); the heights read as
  bounds on the lengths of the plays.
  *Result (17 December 2026), parts (d) and (e):* proved, standard axioms
  (`SafeAgents/Power/Axioms/LimitPTL.lean` on sequences; `Trial/Power/LimitPTL.lean` for the
  paper's formulas). (d) with one human P = ξ·I and Δ_P = ξ·Δ_I, bounds and limits in γ_h carrying
  over; with two or more humans, wherever every I_h adds, P is strictly superadditive
  (`limitPTL_paperP_several`), so equation (3) adds at no such pair, not only in the example (which
  has Δ_P = 2 log₂(3/2)). (e) the chain gives Δ_T = log₂(1 + γ_r) and Δ_L = ρ·log₂(1 + γ_r) for
  every γ_h; where P adds, the defect of the third form is log₂ Σ_u γ_r^u plus a covariance term,
  bounded by 2M² ln 2 · (2^M)⁴ · η² for |η| ≤ 1, uniformly in γ_r and the plays, and the
  uncorrected defect is O(γ_r); T, rescaled, tends to the normalised first form; L inherits a
  constant defect c of T as ρc. For the paper's T, the conclusion of (a) or (b) is a hypothesis.
  That (T4) excludes the normalised first form is proved in wave 10 for every γ_r ∈ (0, 1), in the
  reading (T4a) of `FindingT4aForms` (`FindingT4aNormFirst`,
  `SafeAgents/Power/Axioms/LimitT4.lean`); at γ_r = 0 the form ignores an appended entry (`limitT4Mean_zero`). So task 3.11 is done.
  Status: candidate statements. The task is scheduled after the necessity results for GAC and IP
  of task 3.8 (d), whose operations (the product of (I7) and its readings) it uses. The weaker
  forms of the failing axioms that the same review examines (which formulas satisfy each, what
  each forces, which are incompatible) are axioms of their own, stated under step (c) of task 3.8
  with new codes (ruling 46: none is required); the parameters and functions their forms leave
  free are in `notes/normative-parameters.md`. Ruling 47 (11 December 2026) removed two kinds of
  form: those for the sequential composition of models (attaching a model at terminal states
  refines boundary data, the subject of the truncation and refinement axioms) and those for the
  serial product of the replaced session's notes (the human chooses which component moves). The
  synchronous product is examined as the independent parallel evolution sampled at common ticks
  (task 2.19); (a) to (e) above are about it, and (a) holds on the parallel evolution in continuous
  time too, without the bound in H (the private review of weaker forms, Section 2.10).

*Phase B: formulas and their consequences (tasks 3.1, 3.2, 3.3, 3.6, 3.7, 3.9 and 3.10).* For each
level it begins once Phase A has delivered that level's form, or its impossibility theorems and the
user's choice among the candidates. Until then a formula appears here only as a candidate.

- 3.1 The embedding theorem, with the forms that Phase A selected (the correspondence of its part
  (f) is stated in task 2.1 (b)): the paper's finite acyclic stochastic game form is the synchronous
  special case; GAC, IP and PP agree; LP agrees under per-event aggregation (ρ = 1). The paper's
  goals are reach goals (sets of states, attained at the first visit). The statement fixes six
  points (Section 5.6). (a) The rank is derived from the paper's acyclicity; in examples over ℚ it
  is supplied explicitly. (b) The models of the Round domain are given directly with π_H(g_h) and
  π⁰_H; the paper's setting is the special case `PaperSetting`: the believed behaviour is
  uncorrelated at the draws, and the players other than h do not react to the aim of h (rulings 4,
  12 and 22; Section 5.6). The earlier point (b), the product hypothesis with a chance sub-move for
  correlated behaviour, is overtaken. (c) There is no goal-averaging measure (ruling 3); the weight
  of a goal is its volume, 1 for every goal of the Round domain (ruling 12). (d) The continuation
  value of GAC at a terminal state s is 1[s ∈ g], and those of the LP sum are derived from it; under
  the time integral of decision 2 the theorem reads "occupation form = κ · per-event form", with κ =
  (1 − γ_r)/ω_r. (e) The paper's results are stated for one discount factor γ_h common to all
  humans; a metric's rate rule may give each human a rate of its own (ruling 27). (f) The
  policy profiles of the two models correspond at the level of the waypoint chain (one composed
  kernel per event); the correspondence is stated explicitly, and this part of the task has a time
  box.
  State (25 December 2026): proved at every level (`Trial/Power/Embedding*.lean`,
  `notes/phase-b-embedding.md`), with the points (a) to (f): C, I and P; T and L per event, for
  ρ = 1 with the Bellman equation (7); the time integral as κ times the form per event. The paper's
  acyclic form (`Trial/Power/Embedding.lean`) and the occupation sum over a field
  (`Trial/Power/EmbeddingOcc.lean`) are definitions. Equation (2) with ζ ≠ 1 is covered
  as a form only. Open: the converse of point (b).
- 3.2 GAC as a linear metric. Individual power in its two definitions (Section 5.6): (a) the paper's
  I_h for any goal set, computed pointwise from the GAC values, in the exact layer as the
  count-level quantity Σ_g C^ζ with natural ζ and over ℝ through logarithms; (b) the weighted
  trajectory count, defined by its count kernel, with the recursion V = 1 + K_h V under Assumption T
  (ruling 19). The count reads the believed behaviour for each aim from the modeller's record; it
  takes no aiming map as an argument (ruling 19). That it is the integral, over the trajectory goal
  set at the finest resolution, of the contributions μ(g)^(1−ζ)·C(g)^ζ of its goals is the agreement
  theorem, under Assumption T, with boundary values 0 and with K = 0 at the states of Ψ-measure 0
  (Section 5.5; `notes/model-design.md`, Section 5.4). Its special case: the goal set of all
  trajectories on a tree, under Assumption T and with volume 1 (a sufficient condition). A statement
  of which of the paper's axioms the weighted count satisfies (it replaces paper axiom (I1)). The
  Bellman equation of LP for ρ = 1, proved for the positive sum of the linear core, with the paper's
  form as a corollary. General ρ only as a definition for natural ρ in the synchronous case with
  deterministic holding times, or deferred to the measurable layer (default, to be confirmed;
  register EM-9; moved here from task 2.1, like question B1).
  Amendment (ruling 41, 10 December 2026, on question 1 of `notes/model-design.md`, Section 11.3):
  ρ = 1 is accepted for the candidates that are to satisfy the truncation axiom (rulings 29 and 31),
  and ρ ≠ 1 is kept as a candidate that is known to fail it.
  Decided (ruling 70; question B1; register S3-1): the rescaled scales, each level built on the
  rescaled level below, with 1/η on T as well; the exact layer is stated on count-level quantities
  with natural exponents, which cover both scales, and the paper's symbols keep the paper's meaning,
  the rescaled quantities carrying a mark. The robot's policy on the rescaled scale is not fixed
  (ruling 71; question B2): the forms (a) to (c) of question B2 are candidates, with candidate
  axioms on decision rules and theorems on which axioms force which form.
  State (25 December 2026): the Bellman equation for
  ρ = 1 proved on the Round domain, also for the paper's own objects (`paperLP_bellman`,
  `notes/phase-b-ip-lp.md`); (a) stated for any goal set (`GoalSet.IsPowerCount`,
  `GoalSet.IsIndividualPower`); (b) the count, its recursion, the agreement theorem for natural and
  real exponents and the special case of a tree proved (`notes/phase-b-trajectory-count.md`), so of
  (b) only the last sentence is missing: which of the paper's axioms the count satisfies (in work).
  Ruling 71: the candidate axioms and the forms that they force are proved
  (`notes/phase-b-decision-rules.md`); they leave the forms (b) and (c) of question B2 side by side,
  and none is chosen. Open also: LP on the general layer.
- 3.3 Invariance of all metrics under relabelling of states, events and goal labels.
  State (25 December 2026): proved. Invariance is one
  candidate axiom per level. It is proved for all five levels from the axioms that say what each
  level depends on, on the Round domain (`roundAxiomRelabel_chain`), the timed part of the
  SemiMarkov domain (`smAxiomRelabel_chain`) and the Tick domain (`tickAxiomRelabel_chain`), and for
  the library's forms on the general layer (`paperForms_axiomRelabel`); for the counts on the Round
  domain, and for the weighted trajectory count on every finite model
  (`HumanModel.RelabelledAlong.trajCount_eq`). Files: `Trial/Power/Relabel*.lean`.
- 3.6 Decision 13: power under a policy model of the AI player that depends on the metrics, actual
  and hypothetical, computed by one backward induction. Two parameters are kept apart: the policy
  model under which power is evaluated, and the policy that generates the path law. Commitments are
  state components that restrict availability (L3), a device separate from hypothetical policies.
  Candidate theorem (an inference of Stage 0, checked on one example and still to be proved): with
  ρ = 1 and β_r = ∞, binding the AI player's later choices gains nothing when power is evaluated
  under a policy model that does not depend on the metrics; Tree 1 of the dynamic-consistency note
  is the counterexample for the actual policy.
  Amendment (approved at Checkpoint 0, 3 December 2026; register EM-6): a decision rule is a total,
  single-valued map from the values of the available actions to a distribution over them, and its
  tie rule is a parameter of the rule. For β_r = ∞ the default is the uniform distribution on the
  optimal actions. Uniqueness of the joint backward induction is stated under this hypothesis
  (question D10).
  Settled (ruling 74 (c); question E4; register EM-1): the hypothetical policy model "one that might
  turn harmful" is the switching basis of rulings 63 and 69 and is part of the task; the sign-flip
  forms are not defined.
  State (25 December 2026; `Power/PolicyModel*.lean` in `SafeAgents/` and `Trial/`,
  `notes/phase-b-policy-model.md`): defined and proved for ρ = 1: exactly one solution
  (`jointStaged_existsUnique`), the candidate theorem (`bindingGainsNothing_of_ignoresMetrics`),
  its counterexample for the actual policy (`not_bindingGainsNothingActual`), the switching basis
  and commitments. The switching basis agrees with that of the Round domain,
  `RoundModel.withSwitch`, in the form and in the laws of a round (`RoundModel.withSwitch_toGame`,
  `RoundModel.withSwitch_lawAfter`), and for policies of the states in the values of all five
  levels (`RoundModel.switchValue_perTime_paper`, `RoundModel.switchValue_perTime_paper_evil`). At
  the level L these are the values along the planned path: the change enters L through the
  capabilities only; with the change on the path as well L is another number
  (`not_levelLOnFlaggedModel`). Open: which of the two is meant (for the user), ρ ≠ 1, AI players
  that do not observe the state (ruling 65), rules with a memory update.
- 3.7 Selected results of the paper that are within reach. Start with two. (a) The corollary that
  protects a person's last bit of power (Corollary 1: if k ≤ 2^ξ − 1, reducing one person's power
  from 1 bit to 0 cannot be made up by raising k others' powers from 1 bit each to any values). (b)
  Proposition 7 (the optimal menu size), for a bounded k and with the parameter b = e^(β_h), for
  which Σ_g C^ζ = k (γ_h b/(b + k − 1))^ζ is computed exactly (the factor γ_h follows from the
  paper's equation (1); question E8); as stated, the robot chooses any integer k ≥ 1, so the model
  is not finite, and e^(β_h) is irrational for rational β_h ≠ 0. Propositions 8 and 10 are cyclic
  and contain infinite sums: they are treated as truncations with continuation values or as closed
  forms (question B3), Proposition 10 with the corrected per-step term −2^(αy) and its proof's
  approximations redone (ruling 74 (a); question E1) (default; question E5). Proposition 9 is not
  scheduled before the user has fixed the reading of its proof, and the framework never states that
  the power-law policy maximises L (default; question E3). Choose the further results and examples
  with the user (question C3).
  Decided (ruling 72; question C2; register S3-1): Corollary 1 is stated for any initial level x of
  individual power (by hand, the bound k ≤ 2^(ξx) − 1; a binary choice and one rescaled unit are the
  cases x = 1/ζ and x = 1); "bit" means a binary choice. The examples of the dynamic-consistency
  note are recomputed with η = 1 on the rescaled scale and stated over ℝ (ruling 73; question C3).
  State (25 December 2026): (a) proved for any initial level, on the
  log-sum and the log-mean form, with the exact bound (`Trial/Power/PaperResultsCor1.lean`). (b) The
  function of the menu size is studied (`SafeAgents/Power/PaperResultsMenu.lean`); an optimal size
  is its peak rounded down or up, not always to the nearest integer (`not_menuNearestInteger`).
  Open: the model of (b).
- 3.9 Bridges to GameTheory, in the separate bridge library (decision 8; Section 7.3): the path law
  and the expected values at the weight 1 on every move (before the batch: at rate 0) of an embedded
  EMPO model agree with those of its image in GameTheory, with `FOSG.Game` as the target and
  `runRandomizedFor` for the path law. A bridge holds for real scalars, the weight 1 on every move,
  uncorrelated behaviour (L16), a fixed start state and resolved ambiguity. These bridges are
  cross-checks with a time box (question A2, answered; question C17).
- 3.10 The goal-revelation paper (`notes/revealing-goals.md`). (a) Done (the user's decision of 3
  December 2026, option (ii) of the note): the paper's Lean development is copied into this
  repository as the Lake library `RevealingGoals`, from branch `lean-v2` at commit 56efe0f, with its
  MIT licence and attribution, outside the default build. It compiles unchanged under this project's
  versions, and `lake build AuditRevealingGoals` checks its axioms. Unlike `Responsibility`, the
  copy may be adapted later (renaming, for example `empow` to `KlyubinEmpowerment`; rebasing on the
  core); each change is recorded in the copy's README. (b) Planned, in a library
  `Bridges/RevealingGoals` outside the default build: bridge theorems. For one human, a Markov robot
  policy and first-outcome reach goals, the project's GAC and IP (as selected in Phase B) equal the
  paper's `Game.capability` and individual power, so that its chain (Fano floor ≤ goal revelation ≤
  directed information ≤ `KlyubinEmpowerment`) applies to the project's IP. Part (b) starts after
  task 3.8 (h) has begun, with its statements put to the user first (rule 37). *State (25 December
  2026, the user's question of that day):* the chain is proved for situations in
  `Trial/GoalFree/Revelation.lean` and `SafeAgents/GoalFree/Floor.lean`, for the metrics of task 3.8
  (h) (`notes/goal-free.md`, Section 11). The first bridge theorem to the copy is in the file
  `SafeAgents/GoalFree/RevealingGame.lean`, which imports it: its closed-loop capacity `empow` is
  `klyubin` of the whole play (`empow_eq_klyubin`), so its chain ends in the metrics of task 3.8 (h)
  (`game_chain`). Its individual power, for the best way to pursue each goal, is `ζ` times the
  metric of task 3.8 (h) with random times, for the outcome "which goal is attained, and when this
  is certain" (`exists_indPower_eq`, `Trial/GoalFree/RevealingPower.lean`), so the chain can start
  from that metric (`power_chain`). Open: a theorem that links its capabilities with the project's
  GAC for the goals of the EMPO paper.

- 3.12 One list of axioms for the complete weighted metric (added 25 December 2026, on the user's
  question whether the weighted metric of the published note is characterised by formalised axioms;
  after Checkpoint 3, not a criterion). The parts are characterised on different kinds of models:
  the state weights of path goals on acyclic Round models, the weights of players and the time
  weights on the SemiMarkov domain for goals that are sets of states, the action weights for one
  term of the sum. Wanted is one theorem on the hierarchies of `SafeAgents/Power/Compound.lean`,
  where the metric is defined: objects that meet one list of axioms are `metricV`, `metricP` and
  `metricL` for some values of the parameters, and the metric meets the list. Parts: the count, with
  state and action weights and random waits; the aggregate over players; long-term power by its
  recursion, where the exponent ρ = 1 has to come out; the assembly. The version of the count that
  does not change when a wait is cut in two is characterised beside it, with a verdict table.
  State (25 December 2026): proved (`notes/weighted-metric.md`). A power metric
  on hierarchies meets the list exactly if it is that metric for exactly one choice of its six
  numbers (`metricAxiomsUnit_iff_unique`, `Power/WholeMetric*.lean` in `SafeAgents/` and `Trial/`);
  ρ = 1 comes out. Within the count, the aggregate and long-term power each axiom is independent of
  the others, and none of the 31 axioms can be left out of the complete list
  (`WholeMetric.exists_onlyBreaks`). Which human lives which life does not matter, the numbers of
  humans of the players included (`MetricAxiomsUnit.lives`, `Trial/Power/WeightedLives*.lean`). An
  edge after which nothing comes, long-term power `∞`, is included, with no further number
  (`metricAxiomsTop_iff_unique`, `Trial/Power/WholeMetricTop.lean`). Births and deaths: four
  versions at one moment and three rules over time stand side by side with verdict tables
  (`Trial/Power/Births*.lean`; the note, Section 6). At one moment the axioms that do not compare
  different numbers of humans leave exactly one function of this number, by which the sum over
  humans is divided, and each further axiom on births is a condition on this function
  (`Births.numbers_iff`; for the critical level `Births.critical_iff`). Over time, for metrics that
  see who lives now and there or that may look at whole lives, each two of three axioms leave
  exactly one of the three rules, and all three contradict each other (`Births.all_iff`,
  `.there_iff`, `.now_iff`, `.not_all_three`; `.whole_needed`). Waits with any law, exponential
  clocks included (`RandTime`): the theorem holds there too, again for exactly one choice of the six
  numbers (`timeMetricAxioms_iff_unique`, `Power/Rand*.lean` in `SafeAgents/` and `Trial/`); of its
  28 conditions, (L2) counted by its clauses, three follow from the others there, and each of the
  other 25 is needed (`time_needed`, `Trial/Power/RandNeeded*.lean`). For SemiMarkov models it gives
  the four levels in recursive form (`timeMetricAxioms_semiMarkov`, `SemiMarkovMetric.lean`). Plays
  that may never end, and situations that recur: with one axiom more, that the values are the limits
  of those for plays that are cut after more and more steps, the theorem holds there too
  (`endless_iff_unique`, `Power/Endless*.lean` in `SafeAgents/` and `Trial/`); the count may be
  infinite, and long-term power is asked where time runs on. The note's rule for the robot where
  situations recur: some policy is consistent with it, and there may be several (`steady_exists`,
  `EndlessExample.steady_iff`, `Rules/EndlessRule*.lean` in `SafeAgents/` and `Trial/`; the note,
  Section 7.1). With infinitely many situations some policy is consistent if the numbers of goals
  grow slowly, or if `ζ < 1` and they have a ceiling (`OpenHier.steady_slow`, `.steady_ceiling`);
  for every `ζ ≥ 1` there is a world with a ceiling and no consistent policy
  (`OpenHier.Garden.ceiling_not_enough`, `Trial/Rules/VersionsMany*.lean`).
  If it is uncertain which of finitely many models holds: three versions, which of four demands each
  of them meets, which demands exclude each other, and which version a mere look leaves unchanged on
  average (`Uncertain.eachModel_eachPerson_iff`, `.sameInEach_onlyChances_iff`, `.look_iff`,
  `Trial/Power/Uncertain*.lean`; the note, Section 7.2). Left: landings with infinitely many values.
  Weaker versions of single axioms and what they leave: `Trial/Power/Versions*.lean`,
  `Trial/GoalFree/Versions*.lean`.
- 3.13 The pool of candidate axioms (added 25 December 2026, on the user's question; ruling 120).
  Further axioms from the literature on social choice, on time and risk, on freedom of choice and on
  information, stated in Lean (those that add up over humans for players that stand for several
  humans), each with its verdict for the metric of the published note and, where the proof is short,
  for other metrics. State: the
  common setting for adding up over humans, time and chance in three orders, with the proof that the
  first order is the recursion of the note (`Trial/AxiomPool/Orders.lean`); the setting for what one
  person can bring about, by one choice (`SafeAgents/AxiomPool/Menus.lean`) or by several in a row
  (`Trees.lean`), with the proof that the note's count over several rounds is a count of goals on
  the menu of plans. Done: births, deaths and trades with those who come later
  (`Trial/Power/Births*.lean`, `Trial/AxiomPool/Newborn.lean`); volumes of goals behind a channel
  (`SafeAgents/AxiomPool/Volumes.lean`); rounds with a second player and the power of groups
  (`Others.lean`, `OthersGames.lean`); humans and goals without influence, links and delays
  (`OthersGoals.lean`); rewriting a game and symmetric positions (`Rewriting.lean`); options kept
  open (`Trial/AxiomPool/KeepOpen.lean`); trades and transfers between humans
  (`Trial/AxiomPool/Trades*.lean`, `OwnTrade.lean`, `Trial/AxiomPool/Transfers*.lean`,
  `AcrossHumans.lean`, `LaterLives.lean`); chance and time (`Trial/AxiomPool/Chance*.lean`,
  `Trial/AxiomPool/Recursion*.lean`, `OverTime.lean`, `Stretches.lean`, `FutureRates.lean`). All
  verdicts: `notes/axiom-pool.md`. Freedom of choice (`Trial/AxiomPool/Options*.lean`) and the
  axioms without goals on one round (`AxiomPool/Channels*.lean` in `SafeAgents/` and `Trial/`) are
  done too, and so are those on several rounds (`AxiomPool/Rounds*.lean` in `SafeAgents/` and
  `Trial/`) and the verdicts for goals that read the own act (`Trial/AxiomPool/OptionsNamed*.lean`,
  `OptionsApart.lean`). An independent claims audit is done (25 December 2026). Numbers of humans
  where players join or are taken over (`OthersJoined.lean`), two short lists of axioms that single
  out the note's formula for one round and its ranking of menus (`Trial/AxiomPool/ShortList*.lean`),
  and twelve axioms of the pool for games of any number of rounds (`AxiomPool/GeneralRounds*.lean`
  in `SafeAgents/` and `Trial/`) are done. So are the axioms on several humans and on time for
  worlds with chance, and on births that are still to come (`GeneralLives.lean`,
  `GeneralTimes.lean`, `GeneralStretches.lean`, `GeneralStretchLaws.lean`, `GeneralBirths.lean`).
  Open points: `notes/axiom-pool.md`, Section 9.

*Checkpoint 3.* Phase A: the Round domain, the abstract objects, the operations and the paper's
axioms in the library, as reviewed at Checkpoint 2; the necessity results for the levels GAC, IP and
PP, each with its domain and its realisation lemmas; question E2 settled by a theorem (an
impossibility, or a corrected axiom with its proof); tasks 3.4 and 3.5; the user's choices recorded.
Decision 1 freezes at this checkpoint only if step (g) of task 3.8 has characterised the count on
its first domains and question B4 is settled by it; otherwise its freeze stays postponed, and the
checkpoint note says so. Phase B, for the levels whose form Phase A has delivered: tasks 3.1, 3.2,
3.3 and 3.6 proved without changes to the core (or with one batched change, explained in the note),
task 3.6 with the harmful policy model as the switching basis (ruling 74); one worked example over ℚ
with exact numbers. For the stage: a claims audit, which compares the scope of every claim in the
stage's documents with the Lean statement cited for it; a checkpoint note. Tasks 3.7, 3.9, 3.10
and 3.11 are not criteria (for task 3.9: question A2, answered).
State of Phase B (25 December 2026): tasks 3.1 and 3.3 are proved. Task 3.6 is proved for ρ = 1,
with the harmful policy model as the switching basis, which agrees with that of the Round domain in
its form, in the law of a round and in the values (at the level L along the planned path). Task
3.2 (b) is proved, with the verdicts on (I1) to (I7) for the power of the trajectory count; LP on
the general layer is open. No file of `SafeAgents/Core` has changed since 15 December 2026. No
definition waits for the user's review any more (ruling 123), and what the main theorems need is in
the library since merge batch 75. The claims audit is done and corrected in five passes; decision 1
is frozen on the domains that the theorems cover (ruling 116). *Checkpoint 3 is complete (25
December 2026; `checkpoints/CHECKPOINT-3.md`): all its criteria are met.*
State of the worked example (25 December 2026): `Trial/Examples/PowerRound.lean` and
`PowerPolicyModel.lean` have two models of the Round domain over ℚ with two humans, one robot and
three rounds; that they lie in the domain is proved (`model_wf`, `model_inRoundDomain`). On the
second, `PowerPolicy.lean` proves by the kernel exact numbers for the capability, the individual
power, the aggregate, the long-term sum and the robot's action values, that the robot's policy
solves the paper's equation (5) (`policy_solves`), and equation (7) (`bellman_eq7`), all at count
level (natural exponents, no logarithms, ρ = 1). Still missing: the review of the definitions it
uses, and the move to `Examples/`. The paper's logarithmic quantities are not in it; whether the
count level suffices is for the user.
State of step (g) (25 December 2026): the count is characterised on trees and on acyclic graphs,
and, with the shape as a premise, with weights and with durations (task 3.8 (g)). On B4 the count of
goals as states is excluded on acyclic graphs unless `ζ = 1` (`stateGoalCountFailsREC`). Events that
a human does not observe (G4) and events of different kinds within one model are now covered in the
trial (`firstTheoremCountInfo`, `firstTheoremCountKinds`). Not covered: robots that act one after
the other; kinds together with weights, random waits or partial observation; observed states with
durations. B4 is answered by theorems on the covered domains (`checkpoints/CHECKPOINT-3.md`,
Section 4), and decision 1 is frozen there (ruling 116).

#### Stage 4: responsibility, steerability, ambiguity and groups

*Purpose.* Reuse `responsibility_theory`, add the steerability strand, and settle ambiguity and
groups.

The responsibility library is the Lake library `Responsibility` of this repository (answer to
question A1, 3 December 2026; register DR-2); the rules for importing it are in Section 8.6.

*Tasks.*

- 4.1 The unfolding of a finite model into `responsibility_theory`'s own tree type (the
  extensive-form view of Section 5.7), and its correctness. Its arguments are the model, a start
  state x₀ (or an initial chance or ambiguity move) and the set of opened movers: the moves of the
  opened movers become decision nodes, and the other movers are closed into chance nodes by their
  policies (default; question C5). Its hypothesis is the label condition: no label (event type,
  owner's information state) recurs among the decision moves of the opened players on a history from
  x₀ (default; question D8). It follows the library's recorded conventions: it lists successors of
  positive weight only, creates no node with a single successor, and proves `GTree.PosProb` and
  `GTree.NoUnary` for its output (default; question D7). It relies on the menu, which is a function
  of the label (L3), so that a label fixes the set of actions (default; question D3). In the tree,
  ambiguity is resolved per history, as in the library, and correctness is stated for that notion;
  it can differ from resolution per state where several histories reach one state (default; question
  B6). Correctness: for every pure profile of the opened movers, the tree's likelihood (`like`) of
  every outcome set and its probabilities of reaching each node from the root equal the
  corresponding probabilities of the closed model from x₀. "The same path law, outcomes and
  information structure" is not the criterion, because it does not fix the degrees of
  responsibility. Since the tree type is reused, its responsibility degrees apply to unfolded models
  without any further bridge. The compiled sketch (L16) fixes the arguments (the model, the opened
  movers, a profile for the closed movers, the start state) and states the first two results under
  the well-formedness of the model, the condition that the profile is a policy and the label
  condition: the output satisfies `GTree.WF` (`TreeViewWF`), and every leaf is a history from x₀
  (`TreeViewLeaves`). Both are proved in the trial (`treeView_wf`, `treeView_leaves`,
  `SafeAgents/Resp/Unfold.lean`). This task adds the correctness of likelihoods and reach
  probabilities; for the latter
  the core defines the probability of a history prefix under the path law (L14).
  Done (25 December 2026): the likelihoods agree with the
  closed model (`like_treeView`, and `range_like_treeView` for the resolutions of ambiguity), and so
  do the probabilities of reaching each node (`nodeProb_treeView`): `Resp/Unfold*.lean` in
  `SafeAgents/` and `Trial/`. Ambiguity is resolved per history there; with a resolution per state
  the likelihoods can differ (`not_PerDrawAttains`, question B6), except on tree-shaped models.
- 4.2 Apply existing theorems of `responsibility_theory` to unfolded models directly, without
  re-proving or copying them. Nearly all of them assume the library's well-formedness `GTree.WF`,
  whose structural part is the label condition of task 4.1, not perfect recall
  (default; question D8). Where a theorem needs more (for example perfect group recall), derive the
  hypothesis from the predicates of task 4.3. Choose theorems that are stated for the generic field
  `K`: positive statements that are proved over ℚ only cannot be lifted to other fields by transfer.
  Open (question C4; register WP-5): which measure is applied first: the responsibility paper's
  variants 0 to 4, a further measure of the library, or its working main measure, whose final
  choice is postponed in the library. Working default: the variants 0 to 4 first and the working
  main measure second, with every claim stated per measure; this task is reworded after the user's
  choice.
  State (25 December 2026): `Resp/Apply*.lean` in `SafeAgents/` and `Trial/` for the variants 0 to
  4, among them that a group without an own decision in a play bears no backward responsibility for
  it (`viewRb_eq_zero_of_no_decision`), and that under the variants 2 and 4 a group can avoid
  backward responsibility (`avoidable_quwods`, `avoidable_odquwns`).
- 4.3 The recall predicates, characterised by the information maps together with the histories from
  a start state x₀: no absent-mindedness (the label condition), complete information, and perfect
  group recall, which for a group of one member is the perfect recall of that agent. Recall is
  defined through the agent's own record of (label, action) pairs, in two named strengths with
  the implication between them (at the agent's decision points, which the compiled sketch states;
  at all histories), and each statement uses the weakest that suffices (default; question D8).
  Done (24 December 2026): `Trial/Resp/Recall.lean`, `RecallCheck.lean`. The complete information
  that the library's theorems use also fixes the chance draw of the move
  (`CompleteInformationAtDraws`, `Trial/Resp/ApplyRecall.lean`); the history alone is not enough for
  them (`not_CompleteInformationCounts`).
- 4.4 Invariance of the waypoint chain, and of the linear metrics, under reordering hidden sub-moves
  within an event. The statement gives the correspondence of policy profiles explicitly, at the
  level of the waypoint chain (one composed kernel per event), and has a time box; the bridge to
  GameTheory's corresponding theorem is a cross-check. No such invariance is claimed for
  responsibility, where it is false for some measures. In the rock-throwing example of the
  responsibility paper, at the outcome in which both throw, the library proves for strict causation
  (variant 0 of Heitzig and Hiller) the backward degree 1 for the thrower who moves first and 0 for
  the other, who moves without seeing the first throw; by the symmetry of the example, exchanging
  the two moves exchanges the values (an inference, not yet a Lean theorem). For responsibility,
  reordering is a property per measure, group and group-information model, to be stated as an axiom
  in the library's own repository, and the order of sub-moves is data of a responsibility model.
  State (25 December 2026): proved in the trial for profiles (`Trial/Models/Reorder*.lean`): the
  waypoint chain is the same under every reordering of the moves of a simultaneous event, for every
  profile (`GroupEvents.isModelReordering`, `PlayedForm.IsReordering.waypointChain_eq`). For the
  linear metrics the statement is false as written, since one may pay for a hidden sub-move
  (`PlayedForm.not_LinValueReorderInvariant`); it holds for those that read the model at its
  waypoints only, with GAC and the capability of every goal. A swap of two sub-moves also covers
  hidden chance moves and correlated joint policies (`EventGameForm.IsHiddenSwapAt`). Open: a
  permutation of three or more sub-moves in models of another form, that the rounds of the library
  have the form `GroupEvents`, and the comparison with GameTheory; the time box is used up.
  Decided by ruling 53 (questions C6 and C33; register ST-16): by default every decision node of an
  embedded tree is its own event (every move is a waypoint); the modeller may declare a group of
  decisions simultaneous, which makes the group one event. "Within an event" therefore covers a
  declared simultaneous group, so the order dependence of some responsibility measures concerns
  declared groups only; between events the order is part of the model.
  The statement stands for profiles. For a believed joint policy a reordering of the hidden
  sub-moves permutes the conditional laws of the joint law, so the statement is extended to believed
  joint policies or kept for profiles (rulings 4 and 12; `notes/model-design.md`, Section 3.3). The
  properties of the record that speak of what the players other than h do are stated event by event
  and do not depend on the order (Section 6.3 there).
- 4.5 Steerability, in the two settings of the steerability note (Section 5.7; task 2.2). (A)
  Behaviour cells, on any finite model: the capabilities p and q, S_r⁺ and S_r, and the fleet
  aggregates, F as the default and F⁰ as a named variant, each with its additive quantity; the
  note's axiomatic characterisation of F is proved under decision 15, split into sufficiency,
  independence and necessity, with the shared representation results of task 3.8 (the user's
  decision, 3 December 2026; question C14). (B) Trajectory prevention goals, for one robot: the
  capabilities C^g(s) with S_r(s); their greedy variants Ĉ^g(s) and Ŝ_r(s); the prevention recursion
  as an instance of the linear core, as the pair (R_e, R_0) with R_0 = |G(s)|; and the worst-path
  product M(s), a recursion with minima and products, as a second instance that is not linear. R_e
  is not the steerability: the link to prove is the note's Proposition 3(a)–(e), by which S_r(s) is
  bounded below through R_e. Hypotheses of (B): layering (a layer function falls by one per round,
  and a state is terminal iff its layer is 0; the core's rank falls at every sub-move and cannot
  serve), with the horizon shifted by one, because the note's robot
  also acts in terminal states (default; question C13). Capabilities are defined for a given
  goal-conditioned policy of the overseer (linear per goal, as in decision 6) and, separately, as
  optimal values. Theorems on the optimal values assume that the overseer's information map
  determines the state; without this hypothesis the state-wise value is only a bound. The greedy
  action is data, with its optimality as a hypothesis (default; questions C12 and D11). Agreement
  with the steerability note is stated under the hypothesis of the chosen reading of its equation
  (11); in every reading histories record the actions taken, and prevention goals refer to them.
  Decided by ruling 52 (question C31): step j of a trajectory prevention goal (c¹, …, cᵏ) is the
  j-th event, delimited by the waypoints that trajectory goals use; the cells cʲ partition the
  robot's whole behaviour within one event (the tuple of its moves in that event, possibly empty),
  and the automaton reads a whole event before it consumes a cell. On forms with one robot move per
  event, if every move into a terminal state is a waypoint move (a condition found in the trial, see
  below), the definition agrees with the one by single actions (`OneRobotMovePerEvent` is then a
  hypothesis of the agreement, not of the definition); for prevention goals this replaces the fixed
  partition of single actions of question D18.
  Open (question C11; register ST-2): equation (11) of the note is the probability of the goal only
  if the robot's action is a function of the state or does not influence the successor. Readings:
  (i) robot actions that are a function of the state; (ii) a state that records the action the robot
  has just drawn, which lets the overseer see that action and gives larger capabilities; (iii) the
  note's simultaneous step, with the exact recursion on the joint kernel P(s′ | s, a_h, a_r).
  Working default: (iii), with equation (11) as a theorem under the hypothesis that the successor
  does not depend on the robot's current action. Open (question C16; register ST-17): the scope of
  this task: the definitions (attainment steerability S_r⁺ and the fleet aggregates included) with
  the note's Propositions 2, 3, 7 and 9(a) and its equation (16) only, or also the results that link
  steerability to human power (the note's Theorem 1 and Propositions 10 to 13). Working default: the
  narrow scope for Checkpoint 4; the links to human power are a later, optional task once Stage 3 is
  done. Decided by ruling 51 (question C30): Propositions 1, 4, 5, 6, 8, 9(b)–(c), 14 and 15,
  Observation 1 and Remark 1 of the note also belong to this task (Proposition 7(b) uses
  Proposition 8(a)).
  State (25 December 2026, trial): the 28 statements of task 2.2, the narrow scope, are all proved
  as stated: Propositions 2, 7, 8(a), 9(a) and equation (16) in setting (A)
  (`Steer/Strategic*.lean` in `SafeAgents/` and `Trial/`); in setting (B) Proposition 3(a) to (e),
  equation (11) as the exact capability under the hypothesis above (`capExact_eq_capNote`), the
  agreement with the image in the core and the attainment of the optimum (`Steer/Sequential*.lean`
  in `SafeAgents/` and `Trial/`). F is characterised by six axioms over all reals, up to a positive
  factor (`fleetSumForm_iff`; with the unit fixed `fleet_iff`). Of the scope of rulings 51 and 52,
  Propositions 4, 5, 6, 8(b), 8(c), 9(b), 9(c), Observation 1 and Remark 1 are proved too
  (`Steer/Strategic*.lean` in `SafeAgents/` and `Trial/`; `notes/steerability.md`, end, with the
  repairs), and so are Propositions 1, 15 and, with (sP8) up to a constant only, 14 in both
  directions, the independence of the six axioms of F, and the forms for values at most 0 (F⁰ and
  the plain sum), with (sP4′) in place of (sP4), since the six axioms do not fix F there. The goals
  of ruling 52, read event by event, with their automaton, optimum
  and Proposition 3, are in `Steer/Event*.lean` in `SafeAgents/` and `Trial/`. They agree with the
  goals by single actions on forms with one robot move per event if every move into a terminal state
  is a waypoint move, and not without this condition (`not_agreeAllForms`). With this the task is
  done in the scope of rulings 51 and 52; the review of the definitions is left.
- 4.6 Ambiguity: rectangular ambiguity; the reduction of ambiguity over trajectories to a hidden
  initial ambiguity move, as a theorem about metrics under fixed policies. For responsibility the
  reduction does not preserve every value: not for the responsibility paper's variants 0 and 1,
  which fail the decision part of its axiom (IAT) on moving ambiguity forward, and not for ambiguity
  that can react to the group's choice.
  State (25 December 2026): done in the trial (`Trial/Ambiguity/`; `notes/ambiguity.md`). For a
  quantity that is collected move by move (a contribution of each move, and a factor ≥ 0 for what
  comes after it) the least value over all resolutions is the recursion with a minimum at each
  state. The reduction to one hidden choice at the start keeps every metric that is
  a function of the path law, for sure choices; for those that are linear in it random choices give
  nothing more. No
  policy need be best against ambiguity from all states, and for metrics that count many goals the
  worst case has three versions with different values (examples over ℚ). For responsibility two
  examples show what changes: the variants 0 and 1 if an ambiguity is moved before a choice, variant
  3 if one common choice replaces an ambiguity that can react. Beside the library's adversarial basis
  stands the version over the AI players only (`Trial/Power/AdversaryPlayers.lean`).
- 4.7 Groups: product information maps; message actions; the group information models of
  `responsibility_theory`, reused. Amendment (approved at Checkpoint 0, 3 December 2026; register
  ST-7): "product information maps" is read as follows: each member's policy reads only its own
  information map, a group strategy is the tuple of its members' policies, and nothing is pooled
  without message actions. Which positions of the tree a group cannot tell apart is a separate
  parameter of the extensive-form view (the group-information model): by default the library's
  `ownerInfo`, the model of the responsibility paper, with its `groupRecall` as the named
  alternative. No product-information model is claimed for responsibility (question C7).
  State (25 December 2026): done in the trial (`Trial/Groups/`; `notes/groups.md`). Strategies that
  read what all members know add nothing to the tuples exactly if, at every draw with a real choice,
  the mover's own information determines that of the group; pooling is a property of the model
  (`pooledForm`), and a message is an ordinary move. The two group-information models give different
  responsibility on an example.
- 4.8 The open question of decision 3: which responsibility measures change when agents other than
  the assessed one may randomise.
  Open (question C8; register DR-12): the library has pure profiles only, but it proves what happens
  when an outsider's decision is replaced by a chance node with positive probabilities: the
  group's backward responsibility never rises under strict causation (variant 0 of Heitzig and
  Hiller), and it can rise under every other measure examined (for example from 1/2 to 3/4).
  Alternatives: these results are the answer, and the task records them in decision 3; or a version
  of the measures with mixed scenarios is wanted, which is new theory for the library, with suprema
  in place of maxima. Working default: the first.
  State (25 December 2026): done with the working default; the results, with the names of the
  theorems, are recorded in decision 3. The second alternative stays a research question for
  `responsibility_theory`.

*Checkpoint 4.* Tasks 4.1, 4.2, 4.4 and 4.5 done, task 4.4 for the waypoint chain and the linear
metrics only, and task 4.5 in the scope chosen under question C16; a claims audit; a checkpoint
note. Bridge theorems are cross-checks and not criteria (question A2, answered).
*State (25 December 2026; `checkpoints/CHECKPOINT-4.md`):* reached. The four tasks are proved in the
trial, task 4.2 for the variants 0 to 4 only, and task 4.4 for the linear metrics that read the
model at its waypoints only (for all linear metrics the claim is false); the claims audit is done.

#### Stage 5: beliefs, assistance games and world-model updating

*Tasks.* In this stage "world-model updating" means belief updating (filters); model revision by
refinement belongs to Stage 6 and to extension point A (Section 5.7).

- 5.1 The Markov property of the state augmented with memories. The augmentation of a model by a
  memory type is defined here; decision rules that update memory are stated on it (Section 5.11)
  (default; question C26). State (25 December 2026, trial): proved for the memory written by an
  update rule (`pathLawHist_withMind`, `pathLawHist_eq_of_memAfter_eq`,
  `SafeAgents/Mind/BeliefMarkov.lean`). Not covered: a memory that the AI player writes as a part of
  its action (`writeMem`, `SafeAgents/Aspiration/Rule.lean`).
- 5.2 Exact beliefs: the Bayes filter equals the posterior, over the generic field, with the
  convention L9.
  Amendment (approved at Checkpoint 0, 3 December 2026; register ST-14): the exact belief is defined
  relative to a full policy profile; that it does not depend on the AI player's own policy is proved
  under the hypothesis that the AI player recalls its own play at its decision states
  (question C19).
  State (25 December 2026, trial): the seven statements of task 2.5 are proved, among them the
  filter theorem (`fwd_eq_fibre`, `fwd_eq_viewMass`) and the Bayes filter as the belief given the
  memory (`Filter.exact`, `Filter.history_exact`; if the AI player's rule reads its belief:
  `ownInput_bayes_isBeliefAt`, `Trial/Mind/InferenceBayes.lean`). The belief does not depend on the
  own policy if the sensor shows the AI player each of its own moves, its memory is written from its
  readings, its policy reads this memory and its information state only, and both policies compared
  give the readings a probability that is not 0 (`fwd_factor`, `posterior_update`;
  `Mind/Belief*.lean` in `SafeAgents/` and `Trial/`). No statement says what the belief is after
  readings of probability zero (the product form, option (c) of L9), so they hold for every
  convention there. Left: the same independence from the core's `PerfectRecall` alone, the review of
  the definitions and the move to the library.
- 5.3 Assistance games as partially observed Markov decision processes of the AI player inside the
  framework; one small exact example.
  State (25 December 2026, trial): the posterior rule is exact, also for every rule of the AI player
  on its memory (`cirlStep_exact`, `cirlStep_exact_rule`), and the value of the belief form under
  the tilted rule is the mean of the values of the labels (`beliefValue_eq_mean`); both are applied
  to the kitchen for every number of rounds (`SafeAgents/CIRL/BeliefPost.lean`, `BeliefMean.lean`,
  `KitchenBelief.lean`). Open: a hidden world state, and optimal rules.
- 5.4 Model codes (extension point A): a mental state with a code; a learning update; finiteness of
  the set of reachable beliefs. Theorems that evaluate inner models assume a well-founded order on
  codes; a model that contains itself is a separate, marked fixed-point construction. The
  representation of codes froze at Checkpoint 5, where it is first used; interpretation maps froze
  at Checkpoint 8 (register HX-4).
  State (25 December 2026): in a model with the rank law finitely many beliefs
  and codes are reachable, for every sensor, updating rule and learning update
  (`reachable_beliefs`, `reachable_codes`). The hypothesis on codes as first formalised admits no
  code at all (`isEmpty_of_refersBelow`). With references counted after at least one move
  (`RefersAfter`, `WellNested`), a quantity that reads the values of inner models has exactly one
  solution, and every well-founded order that contains the references computes it
  (`innerValue_existsUnique`, `innerValue_eq_innerBelow`; `Mind/Code*.lean` in `SafeAgents/` and
  `Trial/`). The fixed-point construction is kept apart (`Mind/CodeFixedPoint*.lean` in
  `SafeAgents/` and `Trial/`). Defaults, for objection (HX-4, ruling 117): this is the standing
  hypothesis, and a held model is read from its own start state; the other reading stands beside it,
  and the two can differ (`self_readings_differ`).
- 5.5 Several AI players with different information and different principals: definitions;
  information sharing by messages; an exact example in which sharing changes estimated power, and
  one with two priors, one information partition and different posteriors, in which two AI players
  with different priors still disagree after sharing all data. GameTheory's agreement theorem, which
  assumes a common prior, is cited as the contrast for real scalars. The two statements of
  Section 5.10 on teams and on strategic communication stay motivation, because they presuppose
  optimising players; this task proves exact examples only (default; question C20).
  State (25 December 2026): agreement after sharing everything is characterised,
  with the example of two priors (`SafeAgents/Mind/ShareAgree.lean`), also for the beliefs of the
  filter. Sharing is an event in two variants, a record that is shown and a message that is read
  under a model of the sender; in an exact example an exchange of all data changes two estimates of
  one person's power and moves them apart (`Trial/Mind/ShareEvent.lean`, `ShareEventEx.lean`). Open:
  AI players with different models or behaviours, and a theorem on an exchange in both directions.
- 5.6 Model uncertainty at the level of LP: the credence over (ϑ, x) enters only the outer
  expectation, and capabilities are computed separately for each model hypothesis ϑ. The "shared"
  case of the dynamic-consistency note, in which the human does not know ϑ either, is a second model
  in which ϑ is integrated out, and needs no second metric (default; question C18).
  State (25 December 2026): both quantities, for reach goals. They are equal for
  one behaviour; the second is at most the first for the best behaviour and after the count; after
  the logarithm neither order holds (`Trial/Mind/HypothesesMean.lean`, `HypothesesEx.lean`). For
  real exponents ζ ≥ 1 the order after the count is proved for given capabilities, not for the count
  of a model (`HypothesesReal.lean`). Goals that are sequences are left.
  Open (question C23; register EM-10): whether the EMPO metrics are to be defined on models with
  ambiguity moves. If they are: each metric per resolution of ambiguity, then the infimum and the
  supremum over resolutions. Working default: out of scope until Stage 6.

*Checkpoint 5.* The filter theorem; the assistance-game example; codes work without universe
problems; a claims audit; a checkpoint note.
*Checkpoint 5 is complete (25 December 2026; `checkpoints/CHECKPOINT-5.md`).* The three mathematical
criteria are met in the trial, the example for a world that the AI player sees, the codes with a
repaired hypothesis on references. This hypothesis (register HX-4) and the reading of beliefs after
readings of probability zero (L9) are settled with defaults, for objection (ruling 117).

*Pitfalls.* Credal updates can dilate: updating a set of probabilities can make it wider. Wrong
beliefs break consistent goal pursuit (for the effect on coarse goals see Stage 6).

#### Stage 6: hierarchies of models (finite)

*Tasks.*

- 6.1 Families of models of partial scope (rulings 11 and 13 to 16; Section 5.9), designed anew at
  this stage: several models of one modeller that overlap only in parts of reality, each described
  by the part of reality that it covers and by how coarsely it describes it; links between models,
  with partial maps, and the law of where a narrower model is entered in the link (ruling 24);
  consistency and containment as named properties, not laws (ruling 15); the inputs of the metrics
  at the blind spots of a model, computed from finer models of the same modeller or estimated
  (ruling 16). The hierarchy of items 1 to 3 of Section 5.9 (a partially ordered set of levels,
  total state maps, action refinements, actor maps, commutation; priors per level, with consistency
  as a property; annotations per metric at each level) does not meet rulings 11 and 16.
  Question C22 (register HX-1) is overtaken: local refinement beneath a part of a coarser model must
  be native, alternative (a) below or something more general (ruling 11). The alternatives were: (a)
  add local refinement to Section 5.9; (b) keep Section 5.9 and treat nested models as flat models
  with ambiguity moves and a refinement relation, which must still meet requirement R7; (c) add
  action aggregation as a fourth reduction, with the sets in `Core/Sets`. The working default (b)
  lapses.
  *State (25 December 2026, first round):* the definitions, the joined system with
  an exact criterion for when it has one solution, *consistent* (at every real state and in the
  mean), *contained*, and two models side by side are proved in `Trial/Levels/Family*.lean`; three
  statements of `notes/model-families.md` are corrected (its Section 9.7).
  *State (25 December 2026, second round):* the count across a hand-over in two
  ways, the count as a value of a family with a criterion and bounds, the hierarchy of
  `Power/Compound*.lean` in `SafeAgents/` and `Trial/` as a special case, consistency from the
  separate data (landing laws, durations, behaviour) and the examples of the note's Sections 3 and 6
  are proved (`Trial/Levels/FamilyCount*.lean`, `Trial/Levels/FamilyCompound*.lean`,
  `Trial/Levels/FamilyData*.lean`, `Trial/Levels/FamilyExamples*.lean`). To do: optima over the
  modeller's own policies, `ρ ≠ 1`, error bounds, rules that depend on the past, and when a coarse
  count agrees with a finer one (task 6.2).
- 6.2 Exactness, which is a property per metric: a reduction is exact for a metric when the metric
  commutes with it, through the inputs at its blind spots and not through the dynamics alone. The
  macro model is exact, in this sense, for policies restricted to its options; its count inputs are
  computed from the fine model, because counts are not determined by the coarse dynamics or by a set
  of options. Exact aggregation in the two forms of the trajectory-power note (the lemmas of task
  1.6): under unresolvability the averages of the trajectory count over cells, taken with the
  importance measure Ψ, are exact, with ζ-power means over source cells (the note's Lemma 14); under
  strong lumpability the count is exact at every state (its Proposition 33). What aggregates exactly
  is the Ψ-average of the count; cell averages inside PP and LP are an approximation. One-sided
  bounds otherwise, with the hypotheses of the note's Proposition 18 (its Assumptions A and B) and
  Proposition 20 (its Assumption A, and no part of a cell is harder to aim at than the cell as a
  whole); where they fail, aggregation can overstate the count, which an acyclic counterexample
  shows (the note's own example is cyclic).
  State (25 December 2026): the macro model with its inputs, means over a cell,
  is exact for every linear metric and every policy over its options, at each retained state at
  which the inputs are the fine data (`InputsAgree`; `linValueRepl_macro_options`,
  `SafeAgents/Levels/HierarchyOptionsExact.lean`); an example meets the hypotheses
  (`HierarchyOptionsEx.lean`). Where the data differ within a cell it is exact on average, if the
  options keep the weights of the cells (`CellsKept`, `linValueRepl_macro_mean`). Open: the exact
  aggregation of the trajectory count of a macro model and the one-sided bounds. The lemmas for
  linear systems are in the core (`aggregation`, `linSolve_lump`, `aggregation_le`).
- 6.3 Error bounds for the synchronous discretisation of expected-value metrics, in terms of event
  rates and the step length.
  State (25 December 2026): done in the trial for a fixed policy (`Levels/Discrete*.lean` in
  `SafeAgents/` and `Trial/`; `notes/error-bounds.md`, Sections 1 to 4 and 6). One event per step
  with its time rounded up: the error is at most `n ω δ V` for at most `n` events, if the payments
  come on entering the states and are not negative. Several clocks drawn at once in a step: at most
  `R T Λ² δ / 2` for a function of the state at the horizon `T`, with finitely many states, and the
  order `δ` is attained. A power count that counts empty steps as waypoints has no bound of the form
  `A δ`. Left: payments over time with several clocks; a maximum over policies in Lean.
- 6.4 Brackets for responsibility on macro models. What is bracketed is the likelihood of the
  undesired outcome set per option profile (the guaranteed likelihood γ and the minimax likelihood μ
  of the responsibility paper, under perfect information), not the degrees of responsibility, which
  ranges of the likelihood do not determine (default; question C24). The brackets are proved from
  the library's recursion lemmas. Degrees are computed on the fine unfolded tree, without a cut
  below a decision of the assessed group; bounds on degrees are an open task per measure, each with
  its own definition. Soundness and monotonicity under refinement are stated with their hypotheses:
  consistency (in the analyst's hierarchy a proof obligation derived from the finer model),
  non-emptiness and, for inputs kept from before a refinement, accumulation. The optima are taken
  state by state. If the optimising mover's information determines the state from which it draws,
  they are optima over its policies; otherwise they are bounds (ruling 65; question D11).
  State (25 December 2026): proved for coarse models in which every step is read
  by a function of the later values (`SafeAgents/Levels/BracketRead.lean`, `BracketSaddle.lean`,
  `BracketLike.lean`). Lower and upper readings give lower and upper values of γ and μ at every
  state and after every option (`coarse_gamma_mu_bracket`). Where every draw is made from one state,
  the optima taken state by state are optima over state policies (`optValue_saddle`,
  `isLeast_coarseGamma`, `isLeast_coarseMu`). Ranges of the likelihood do not determine its
  differences, by an example over ℚ (`not_RangesDetermineDifference`). For movers that observe less
  than the state only one bound is proved: the minimum state by state is at most the value of each
  of their policies (`optValue_le_policy`). Open: the same for μ, and optima on information states
  (ruling 65); the refined model as a model of its own; the identity with γ and μ of the tree view.
- 6.5 Consistency under updates: a refinement reduces back to the old model, exactly or inside its
  brackets, under the hypotheses of task 6.4. For linear metrics under fixed policies a local
  refinement leaves the rest of a coarse model unchanged. For minimum and maximum metrics and for
  policy-optimised summaries only the data of the rest are unchanged: values change at all
  ancestors, and the inputs computed upstream from them stay sound but are no longer optimal
  (default; question C21). Design counterexample over ℚ: the example `ex:drop` of the older
  nested-model draft, in which replacing a kept summary on refinement lowers the computed value, so
  that monotonicity needs accumulation.
  State (25 December 2026): proved for the same models
  (`Trial/Levels/UpdateStep.lean`, `UpdateAccum.lean`, `UpdateDrop.lean`). If the policy inside the
  sub-model is fixed, the sub-model's own input gives every coarse state the refined value
  (`optValue_subInput`); a state from which the refined step cannot be reached keeps its value for
  every input (`optValue_unreached`); a bracket that is narrower at a step, for all later values,
  gives narrower brackets at all states (`optValue_refine_bracket`). The example `ex:drop` is a
  theorem (`not_ReplaceNarrows`: −1/2 falls to −11/5), and with accumulated inputs that hold for all
  later values no refinement widens the bracket (`accumulate_bracket`). Open: consistency with a
  spliced model.
- 6.6 Entities as players (Section 5.1): realisability of a coarse player's behaviour by its members
  (exactness), one-sided bounds otherwise; the members' power quantities as inputs of a metric at
  that blind spot (ruling 16) for entities that stand for several humans; an entity's responsibility
  at the coarse level compared with its members' group
  responsibility at the finer level. The candidate theorems for this comparison are in the library:
  merging two members of a group into one agent leaves five of its measures unchanged, among them
  variants 0 and 1 of Heitzig and Hiller; for three others, among them the library's main measure,
  only a bound is to be expected: merging never raises the group's degree (the library's (IGC⁻) and
  (ASM), over every ordered field).
  *State (25 December 2026; `notes/entities.md`):* proved: the right input of a
  player that stands for several humans (`Entity.onePlayer_iff`, `Entity.note_standsFor_iff`),
  attained error bounds for the mean and the smallest power, the group's power as an upper bound
  without a bound on its error (`Entity.Team.oneValue_le`, `Entity.gap_unbounded`), counts under
  realisability (`Entity.powerFrom_eq_of_both`), and the degree of responsibility as one player
  against the group's degree in three steps (`Entity.degree_asOne`, `Entity.degree_oneMove`, the
  example `Entity.startCoin_eodpsuw` and the theorems beside it). *Second round (26 December
  2026):* variant 3 in the second step, at most, with the condition for equality
  (`Entity.degree_oneMove_odquws_le`, `_eq_iff`); variant 0 equal for any refinement of information
  (`Entity.degree_relabel_clbodm`); all steps at once (`Entity.degree_carried_le` and the theorems
  beside it); the bridge to the trees of the responsibility library for rounds with two members
  (`Entity.Rounds.treeView_fine`, `Entity.Rounds.degrees`); births and deaths inside a group
  (`Entity.livesFor_there`, `Entity.now_none`). Open: the main measure and the forward degrees for
  all steps at once; two-level models with other opened players, more than two members or messages
  between members.

*Checkpoint 6.* An exactness theorem and at least one error bound; a claims audit; a checkpoint
note.
*State (25 December 2026; `checkpoints/CHECKPOINT-6.md`):* both mathematical criteria are met in
the trial: the macro model is exact for policies over its options where its inputs are the fine
data (`linValueRepl_macro_options`), and the errors of discretised models are bounded for a fixed
policy (`waitValue_roundUp_mem`, `value_sync_le`). The claims audit is done. The tasks 6.1
(families of models of partial scope) and 6.6 (entities as players) are no criteria; both have a
first round in the trial (their states above). The part of decision 14 on levels and maps is not
frozen (default).

*Pitfalls.* Where wrong beliefs break consistent goal pursuit, a coarse goal can overstate counts.
Uniformisation, which inserts fictitious self-transitions, preserves expected discounted sums but
not counts, because it adds waypoints.

#### Stage 7: the measurable layer

*Tasks.*

- 7.1 The measurable event game form with Mathlib kernels; the path law by finite composition;
  rank-bounded termination. The state spaces are standard Borel, and the core reads the laws of
  motion only through the pre-event kernel κ and the occupation kernel O, which has no rate, under
  named properties (ruling 87: the form stores a law of the wait per whole move, as the finite layer
  does; κ and O are derived from it): measurability, agreement of the two, time consistency, no
  accumulation of events
  (ruling 34 (1); their form is proposed, `notes/model-design.md`, Section 2.13). Diffusions are
  admitted as assumed kernels from this task on: a model posits κ and O with the named properties
  without constructing them (ruling 34 (3)).
  State (25 December 2026): the form, its path law and its linear values are those of task 2.11
  (`KernelForm`, `SafeAgents/Measurable/Form.lean`), whose statements are all proved. The two
  kernels are a structure (`Motion`, `Trial/Measurable/Occupation.lean`), without a rate, so a model
  may posit them; the four named properties are propositions on it, with an example that lacks time
  consistency and one in which events accumulate (`OccupationNot.lean`).
- 7.2 Agreement: the finite layer is the discrete case of the measurable layer (for real scalars),
  by sums of point masses of the finite denotation with the same laws of the waiting times
  (`notes/measurable-layer.md`, Section 3); a metric's discounted kernels are derived on both
  sides.
  State (25 December 2026): proved in the trial for well-formed models with countably many states,
  for the end, the laws of a move and of a path, linear values, capability, count, individual,
  present and long-term power (`agreement`; `agreement_laws`, if every cut clock carries its exact
  probability; `SafeAgents/Measurable/Agree.lean`).
- 7.3 Flows (`Models/Flows`): flows with hazard and threshold events (piecewise-deterministic
  processes), the only class that is built for now (ruling 34 (2)); the proposition on flows from
  the trajectory-power note. The task builds the class with players (modes, locally Lipschitz vector
  fields, event intensities, guards, landing kernels) and proves the statement proposed in
  `notes/model-design.md`, Section 2.13: its data give κ and O with the named properties, and no
  accumulation of events holds if no forced event comes within a fixed time after any event.
  State (25 December 2026): proved in the trial for a measurable flow with a bounded intensity and
  without guards, if an event comes almost surely (`FlowModel.WF.properties`). Beside it stands a
  continuous example with closed formulas of capability, count, individual and present power under
  one fixed behaviour (`Trial/Measurable/Walk*.lean`). Left: guards, vector fields, players, and the
  proposition on flows from the trajectory-power note.
- 7.4 Truncation error bounds: geometric tails under a terminal hazard, Poisson tails under a time
  horizon. Both are derived from the bound of the finite layer, which has no intensities: for a
  bounded metric the error of a cut after n events is at most the range times q^(n+1), where q < 1
  is the largest probability that another event comes before the end (Section 5.3; Stage 1). With
  event intensities at most Λ and no forced events, q is at most Λ/(Λ + λ_∂) under a terminal
  hazard, and under a time horizon T the probability of more than n events is at most
  P(Poisson(ΛT) > n). Counts are not bounded metrics; they have the separate bound of Stage 1.
  State (25 December 2026): both bounds are proved in the trial (`cut_error_hazard`,
  `cut_error_horizon`, `Measurable/Truncate*.lean` in `SafeAgents/` and `Trial/`;
  `notes/error-bounds.md`, Section 5), with a bound of the rates that may depend on the history; a
  mean wait of at least `1/Λ` is not enough. Left: the probability of `n` more events as one under
  the path law of the library, and the part that follows here.
  By the amendment of decision 11 (approved at Checkpoint 0: the termination event is not a
  waypoint, and the count at the terminal state is 1) this task also proves that under a
  terminal hazard at a constant rate λ_∂ the count is the count at the rate ω_h + λ_∂
  (question C25; register CO-13), in the form restated for weights, with its hypotheses (decision
  11; Section 5.3). Open; proved for one piece of a law of waiting times (`hazard_piece`).
- 7.5 LP in continuous time with ρ = 1 (decision 2): restate the axioms for aggregation over time
  and derive the integral form.
  State (25 December 2026): along a path on which power is constant between events the integral over
  real time is the sum over the stays, with the unit `κ = 1/ω` (`integral_path`,
  `Trial/Measurable/LongTerm.lean`). Left: which axioms on paths force the integral; the mean over
  random paths.
- 7.6 Later and optional: the construction of diffusions with state-dependent intensities via
  Feynman–Kac, if the stochastic-calculus libraries allow it; until then they are admitted as
  assumed kernels (task 7.1; ruling 34 (3)). First check what the pinned Mathlib (`v4.36.0`) offers:
  it has Brownian motion (`Mathlib/Probability/BrownianMotion/`) and the Kolmogorov–Chentsov
  condition, but no stochastic integral (`notes/model-design.md`, Section 2.13). Record the
  resulting dependency of `Models/Diffusions`, the module that this task adds beside `Models/Flows`,
  in Section 7.3. Partial differential equations enter by spatial discretisation, as models of
  finite dimension (ruling 34 (4)).

*Checkpoint 7.* The agreement theorem; one continuous example; the truncation bound; a claims audit;
a checkpoint note.
*State (25 December 2026; `checkpoints/CHECKPOINT-7.md`):* the three mathematical criteria are met
in the trial: agreement for models with countably many states (`agreement`), a ride on a line under
one fixed behaviour (`powers_choice`), and two bounds for metrics given by their one-step equations
(`cut_error_hazard`, `cut_error_horizon`). The claims audit is done.

*Pitfalls.* Control that acts continuously between events makes counts degenerate: a control is
chosen at an event and held until the next one. Threshold events can coincide; a fixed order plus
hidden information resolves such ties. Uniformisation adds waypoints and so changes counts
(Stage 6).

#### Stage 8: the analyst, embedded AI players and several AI players

*Tasks.*

- 8.1 Reality as the finest level of the analyst's hierarchy, with the AI players' sensors,
  actuators, memories and model codes as state components and their procedures inside the dynamics
  (Section 5.10).
  State (25 December 2026): a family of AI players in one world, closing and
  opening them, the law of the world's histories, and one AI player that sees the others as a part
  of its world (`Trial/Analyst/Several.lean`; `notes/analyst.md`, Section 5).
- 8.2 Interpretation maps; exactness when they commute with the dynamics; a misspecification bound
  for at least one metric. The representation of interpretation maps freezes at this stage; that of
  codes froze at Stage 5 (register HX-4). Settled at Checkpoint 8, for objection: three maps, of
  states, event types and actions (`InterpMap`).
  State (25 December 2026): exactness is proved for path laws, linear metrics,
  capabilities and the power count; the error of a misspecified model is given exactly for linear
  metrics with scalar values and bounded for capabilities and the power count. Examples attain the
  bound for a capability with any number of events to go, and that for the power count with one
  (`Trial/Analyst/`; `notes/analyst.md`). Maps compose and their errors add; a map that fits on a
  part of the states makes a capability wrong by at most the probability of leaving this part, if
  play starts in it; beliefs are exact along a map if the sensor reads only what the model contains;
  real exponents. Open: weights that differ along the map, a measurable reality.
- 8.3 Several AI players with a shared no-disempowerment objective and different principals;
  information sharing; examples. As in task 5.5, the statements of Section 5.10 on teams and on
  strategic communication stay motivation, and the task proves exact examples only
  (default; question C20).
  State (25 December 2026): one example with two AI players, one message and
  different principals (`Trial/Analyst/TwoAI.lean`); a second one with two AI players that differ in
  model and memory (`Trial/Analyst/SeveralEx.lean`).
- 8.4 Decision 13 revisited in this setting.
  State (25 December 2026): `notes/analyst.md`, Section 4.

*Checkpoint 8.* At least one misspecification bound; one example with several AI players; a claims
audit; a checkpoint note.
*State (25 December 2026; `checkpoints/CHECKPOINT-8.md`):* both mathematical criteria are met in
the trial: a capability in a misspecified model is wrong by at most a bound that is attained
(`gac_error_le`, `chain_error`), and a power count by at most the bound that follows from it
(`capCount_error_le`); two examples have two AI players each (`TwoAI.lean`, `SeveralEx.lean`).
The claims audit is done.

#### Stage 9: extensions through the extension points

*Tasks.*

- 9.1 Active inference: the decomposition of expected free energy into risk and ambiguity;
  sophisticated expected free energy as a backward induction on the graph of reachable beliefs;
  convexity of classical expected free energy in expected totals; active inference as a model of
  human behaviour.
  State (25 December 2026, trial): the sophisticated value is a recursion on beliefs with a horizon,
  not on a graph (`sophV_succ`, `sophV_fuel`, `SafeAgents/Mind/Inference.lean`). Proved with the
  real logarithm: the reading by information (`efeCostAt_eq_info`); convexity, where the state
  counts the agent's moves (`classicalEFE_eq_efeOf`, `efeOf_convexOn`); for one fixed behaviour, the
  classical value as a lower bound of the mean cost at exact beliefs, over moves that the agent
  surely makes (`classicalEFE_le_sum_cost`); for a human with a goal, a policy of full support
  (`efeGoalPolicy_pos`)
  (`Mind/InferenceReal*.lean` in `SafeAgents/` and `Trial/`; `notes/active-inference.md`, Section
  7). Open: that the beliefs of the Bayes filter are exact in this sense; the human model inside a
  power metric.
- 9.2 Aspiration-based rules (Dima et al. 2025), restated by this project over the generic field and
  without the paper's nondegeneracy assumption, which cannot hold: coefficient vectors replace the
  paper's tracing maps, reference families have any finite size, and the sets are called reference
  hulls (Section 5.11). First, the recursion and the guarantee. For the set-valued recursion with
  its explicit stages: every policy value lies in 𝒱(x), and every point of 𝒱(x) is the value of some
  randomised, history-dependent policy; set-valued elimination. The paper's Lemma 1: the values of
  the pure Markov policies generate the feasibility set. Self-supporting families in `Core/Sets`:
  the lemma that a self-supporting family lies inside the feasibility sets, and propagation inside
  such a family. Three statements: a convex aspiration set that meets the feasibility set at the
  start state x₀; a start from a non-empty convex subset inside a reference hull; the conclusion
  that the policy's value lies in the aspiration set. These three are recorded as the framework's
  statement of the guarantee, which the paper gives in prose with hypotheses that differ between
  places. The guarantee holds ex ante, at the state where the aspiration is given, and as an
  existence statement it needs neither memory nor propagation. Second, the propagation rule with its
  choices (scope: question C28): aspiration propagation keeps the aspiration inside an inner
  approximation that is a self-supporting family, and fulfils the aspiration in expectation; the
  rule is formalised first as a history-dependent policy, as described in Section 5.11
  (default; question C26). All these theorems assume that the AI player's information map determines
  the state; without this hypothesis the state-wise sets are only a bound (default; question D11).
  Soundness of macro aspirations under refinement. No theorem on the cost of computation is planned.
  State (25 December 2026, trial): completeness and the guarantee are proved for policies that read
  the history and the state (`feas_eq_values_hist`, `guarantee`,
  `SafeAgents/Aspiration/RuleGuarantee.lean`), so are the propagation steps.
  That a rule with aspiration sets as labels keeps its aspirations inside a
  self-supporting family is false in general (`not_existsPropagatingRule`) and proved where the
  pre-event state of a move determines its source or the label stores the source
  (`SafeAgents/Aspiration/RuleRepair.lean`). Lemma 1 of the paper is proved
  (`SetSpec.feas_eq_convexHull_pure`, `Trial/Aspiration/SetValuedLemma1.lean`), and can fail if
  pre-event states do not determine their sources or if a factor is negative
  (`SetValuedCounter.lean`). Macro aspirations are sound under a condition on one step
  (`Trial/Mind/SatisficeMacro.lean`). Open: this condition from a relation between two models;
  set-valued elimination, which no file states.
- 9.3 Satisficing active inference (Section 5.11), stated through the statements of task 9.2: for a
  convex set A ⊆ ℝ^d that meets the feasibility set at x₀ there is a policy whose value lies in A.
  Here d = T(|O| − 1) + 1 for T steps and |O| outcomes, or the theorem makes no assumption on the
  dimension; a fixed episode length is a hypothesis; the set {G ≤ G₀} is not a polytope and needs ℝ.
  State (25 December 2026, trial): proved for models whose state counts the agent's moves
  (`CountsMoves`), with no assumption on the dimension and none on the length of the play, which
  matters only for reading the totals as probabilities
  (`exists_histEFE_le_iff`, `Mind/Satisfice*.lean` in `SafeAgents/` and `Trial/`;
  `notes/aspiration.md`, Section 9).

*Checkpoint 9.* These results are proved through the extension points, with no change to the core; a
claims audit.
*State (25 December 2026; `checkpoints/CHECKPOINT-9.md`):* the criteria are met in the trial, except
that set-valued elimination, a part of task 9.2, is not stated; the results of task 9.3 hold for
models whose state counts the agent's moves. The core is unchanged but for docstrings. The claims
audit is done; the review of the definitions is open.

---

## 8. Working rules for the Lean code

These rules are adapted from `LESSONS_LEAN.md` and the project rules of `responsibility_theory`,
where they were learned the hard way. They apply in every stage. Rules 29 to 34 were added in
Stage 0 and stand in the subsections they belong to. Longer lessons of that project that are not
rules (for example its list of Lean pitfalls) go into a file in `notes/`, not into this section.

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
   definition or by a theorem; otherwise results become artefacts of the encoding. The same holds
   for data that a well-formed model never uses: the values that the landing kernel takes at
   actions outside the menu must not enter any metric (default; question D3).
4. **Transfer lemmas early.** For every building block, prove that values commute with embeddings of
   ordered fields. This lifts every concrete counterexample over ℚ to every ordered field. Statements
   of the ε–δ kind (continuity) need symbolic proofs over K instead, since non-Archimedean fields
   have infinitesimals.
5. **Names mean one thing.** A name taken from the literature keeps its literal meaning; modified
   versions get new names; keep the map in `NAMES.md`. Use the EMPO paper's names and symbols
   (C_h^{g_h}, I_h, P, T, L, Q_r; γ_h, γ_r, ζ, ξ, η, ρ, β_r, β_h; π_h(·, g_h), 𝒢_h) and do not
   invent alternatives for them. The goal reward U_h(·, g_h) and the abbreviations GAC, IP, PP, TP
   and LP are names of this framework; the paper's text has neither. The paper calls its robot
   policy a Boltzmann policy in Q_r; "power-law policy" is the dynamic-consistency note's name for
   it, which this plan uses. Utility functions in assistance games are written u_h. The trajectory
   count is written V_h, where the trajectory-power note writes V (default; question D13), and
   that note's conditions (W1) and (W2) are called the weight axioms in text that mixes strands
   (default, to be confirmed; register GL-3); both are names of this framework.
   Open (question B1; register S3-1): whether the proposed normalisation of the scales of I_h, P
   and L is adopted. Until the user decides, the paper's symbols keep the paper's meaning; a
   normalised quantity is a modified version in the sense of this rule and carries a
   distinguishing mark, and theorems give the conversion.
6. **Laws as separate predicates** (L7).
7. **Claims need theorems.** Everything claimed in a paper or supplement must be a Lean theorem,
   cited by its full name wherever it is cited and with file and line once per document, at the
   first occurrence, and checked mechanically. "Checked mechanically" means a check by
   `scripts/check_cites.py`, which works on the declaration dump of the compiled library: it
   checks full names, the exact line of the declaration and names cited without a location, and
   it ends with a non-zero exit code when a citation is wrong. This check covers names and lines
   only; whether the scope of a claim matches the cited statement is the subject of the claims
   audit (rule 34). Results of prototypes or numerical experiments are evidence, never theorems;
   mark them separately (p✓ and p✗ for prototype evidence, ✓ and ✗ for Lean theorems, ? for open).
8. **Verdict marks** in generated tables: plain ✓ or ✗ when proved for every ordered field; a
   subscript a when proved for every Archimedean ordered field; a subscript ℚ when proved over ℚ
   only so far; * when proved under an extra hypothesis; a subscript H when proved from
   named hypotheses (rule 8a), which the table names. A counterexample over ℚ counts as ✗ once it
   is lifted to every field.
8a. **Named hypotheses for established theorems** (decision 15). A well-established, widely used
   theorem of the literature that Mathlib lacks may enter as a named hypothesis: a definition
   `def <Name> : Prop` in `Axiomatics/Classical`, stated exactly as in a cited source (author, work,
   theorem number) and with the source in its docstring; theorems that use it take it as an
   explicit argument, so that the dependence is visible in their statements and in every citation.
   Never as an `axiom`, which the audit would reject, and never for a result of this project or of
   the papers it formalises: those are theorems or open. Because a misstated hypothesis that is
   false would make every theorem that uses it vacuous, each statement is checked against its source
   by a second reader before use, and where cheap a known special case or consequence is proved
   from it as a sanity check. `NAMES.md` lists the named hypotheses and the theorems that use them.
   Replacing them by Lean proofs is the last priority of the project (decision 15). *Status
   (25 December 2026):* every named hypothesis is proved in Lean (wave 12), with the standard
   axioms only: `QuasiArithRepSeq` (Q1 for sequences) by `quasiArithRepSeq_holds`,
   `QuasiArithRepLottery` (Q1 for lotteries) by `quasiArithRepLottery_holds`,
   `InvariantGeneratorShift` (Q2) by `invariantGeneratorShift_holds` and `AdditiveOuter` (Q3) by
   `additiveOuter_holds` (`SafeAgents/Axiomatics/ClassicalProofs*.lean`). So a result stated
   "under Q1", "under Q2" or "under Q3" holds without a condition. The statements keep the
   arguments; whether these are now removed is for the user. So that a later
   Mathlib theorem can replace a named hypothesis with little work, each one is written as Mathlib
   would most likely state it (the user's decision, 3 December 2026):
   - only Mathlib's types and notions (for example `StrictMonoOn`, `ContinuousOn`, `Set.Icc`,
     `Finset.sum`, and for finite lotteries the type that Mathlib's own results on them use, such as
     `stdSimplex`), never this project's types (`FinDist`, game forms, profiles); a separate lemma
     connects the project's types to the hypothesis;
   - Mathlib's generality and order of arguments: as general as the source proves, with typeclass
     assumptions where Mathlib would put them, and no special case of this project built in;
   - the shape of a Mathlib theorem: `def <Name> : Prop := ∀ …, …` is exactly the statement that a
     future `theorem <name> : <Name>` would prove, with a conclusion of the form that Mathlib uses
     for representation results (an existential with the representing functions and their
     properties, or an `↔`), and names that follow Mathlib's naming conventions;
   - before it is fixed, a search of Mathlib, its open pull requests and well-known formalisation
     projects for a statement of the same result; where one exists, its form is copied.
   Replacing the hypothesis is then `exact <mathlibTheorem>` or a short adapter.

### 8.2 Build discipline (the biggest time sink in the previous project)

9. **Edit in bulk, build once.** `lake build` recompiles a module whenever its saved content or one
   of its imports changed. Check single files with `scripts/check.sh <file>`, which compiles
   nothing downstream, and run one full `lake build` per batch of edits. The script runs
   `lake env lean <file>`. That command does not read the options of the lakefile (measured), so
   the script passes them explicitly, and its list of options is kept in step with the lakefile;
   the alternative is `lake lean <file>`, which applies the options itself and first builds the
   imports that are not built (default, to be confirmed; register RU-2). Two caveats: the check
   reads the compiled files of the imports as they are, and these are stale after an upstream
   edit until the edited module is built again; and no file is edited while a build runs. In the
   previous project about 40 % of all agent time went into repeated full builds and waiting for
   them.
10. **Never touch upstream files casually**, not even their documentation comments: every change
    rebuilds everything downstream. Batch changes to the core into one edit; after the freeze, use
    the procedure of Section 9.3.
11. **Memory is the binding limit.** Run one Lean process at a time; keep `LEAN_NUM_THREADS` low for
    heavy modules; avoid kernel evaluation (`decide +kernel`) of large objects and derive values
    from invariances instead. Small exact examples over ℚ are checked by kernel evaluation
    (task 1.8).
12. **Push work in progress often.** Containers restart and usage limits interrupt sessions. Between
    checkpoints the work is pushed to the working branch, without a pull request (rule 22). Work
    in progress goes into files that the root import file does not import, so that the main build
    stays clean: into `Trial/`, which is a Lake library of its own outside the default build. A
    `wip/` folder has no Lake target; whether one is needed besides `Trial/` is decided in task
    0.6. No file under `SafeAgents/` imports `Trial.` or `wip.`, and every file under
    `SafeAgents/` is reachable from the root import file, because a file that the root file does
    not reach is never built; task 0.6 checks both.
13. **Build environment.** If `lake` is not on the PATH, run `export PATH="$HOME/.elan/bin:$PATH"`. A
    fresh container may need elan, the pinned toolchain and `lake exe cache get` before the first
    build. Run long builds in the background and poll their log.
13a. **Version policy.** Neither Lean nor Mathlib is backwards compatible: renamed declarations keep
    a deprecation warning for about six months, then disappear, and Lake allows only one version of
    each package in a project. Therefore: update the framework every month, with each stable Lean
    release, to Mathlib's matching tag; upgrade one Lean version at a time, so that deprecation
    warnings point to the new names; keep a short lessons note per upgrade (as GameTheory does);
    freeze only what papers cite, through archived versions. The monthly cadence binds the
    framework's main library. The bridge library (Section 7.3) follows when GameTheory's release
    tag for the new version exists, because GameTheory is compiled against the root's Mathlib and
    an earlier upgrade can break its build; GameTheory is pinned by tag, and the resolved commit is
    recorded (question A2, answered). The library `Responsibility` shares the package's pins, so an
    upgrade also builds it; where the upgrade needs edits to it, they are made in one batch under
    the first constraint of Section 8.6, with line citations updated where source lines move.
    Documents that cite the frozen original keep citing it until the user revises them (questions
    A1 and A3, answered). The upgrade procedure is written down; neither the framework nor that
    library has one yet. Offer general-purpose results (for example lemmas for Mathlib's
    `Convexity.StdSimplex`, its type of finitely supported distributions, and backward-induction
    lemmas) to Mathlib, where they are maintained along with it (when and in which form: question
    B8).

Added in Stage 0:

29. **Never write compiled files by hand.** Compiled files are written by `lake build` only, never
    with `lean -o`: Lake then skips modules that must be rebuilt, and a build that passes can no
    longer be trusted.
30. **A full local build before every commit that changes imports.** There is no continuous
    integration (rule 22), so the local checks take its place: a commit that changes import lines
    or the root import file is made only after a full `lake build` has passed.

### 8.3 Working with several agents

14. Give each agent a self-contained task: the files it owns, the files it must not touch, the build
    rules, the memory limits, and the format of its report. Concurrent agents on shared upstream
    files cause rebuild storms and merge conflicts, so serialise upstream work and parallelise
    downstream work.
15. Verify agents' claims against the repository (history, search, builds) before reporting them.
16. Make obvious design decisions without asking; ask only for genuine choices; record both in the
    decisions register.

Added in Stage 0:

31. The root import file and shared documents (for example this plan, `DECISIONS.md`, `NAMES.md`
    and `HANDOVER.md`) are changed by one integrating agent at a time. The root import file is
    downstream of everything and shared by all, so rule 14 does not cover it.
32. Each agent commits only its own files (for example with `git commit --only <files>`) and
    never another agent's uncommitted work.

### 8.4 Documentation

17. Keep one generated source of truth (theorem names → tables and declaration browser) and
    regenerate documents from it; hand-maintained tables drift.
18. A declaration browser generated from the compiled library (statements, sources, uses) is cheap
    and very useful for checking what was actually proved. So that readers need no Lean
    installation, commit the generated page and its data at checkpoints only, or publish them
    outside the main history: generated data that is rewritten at every regeneration bloats the
    history (default, to be confirmed; register RU-8). Of the data only the packed dump
    `decls.json.gz` is committed, which the checks read. A checkpoint is closed only when the
    page, the dump, `summary.md` and the map of the repository (`MAP.md`) were made from
    its commit.
19. Cite Lean declarations as rule 7 says (the full name everywhere; file and line once per
    document), and check the citations with `scripts/check_cites.py` after every refactoring.
20. For later papers and supplements: first a purely mathematical section that defines the framework
    in standard terminology (no Lean names, file paths, encodings or casts); then a section on the
    Lean encoding with a table "mathematical notion ↔ Lean declaration (file:line)"; then axioms,
    measures and the name map; verdict tables generated from the library, never by hand.

Added in Stage 0:

33. Generated files are never edited by hand: tables, the declaration browser and its data, and
    generated Lean files are regenerated by their scripts.
34. **Claims audit.** At every checkpoint, compare the scope of each claim that a document makes
    about the library with the Lean statement it cites, and record the result in the checkpoint
    note (Section 9.2). The mechanical check of rules 7 and 19 covers names and lines only.

### 8.5 Repository conventions

21. Commits: follow the commit conventions your session provides, including its attribution lines;
    no model identifiers in repository files (as in `responsibility_theory`); commit messages
    describe the mathematical change.
22. Branches, pull requests and continuous integration (the user's decisions; questions 1 and 2 of
    Section 10): there is no continuous integration; a pull request is opened only at a
    checkpoint; between checkpoints the work is pushed to the working branch without a pull
    request.
23. Style of all written text: brief and precise, mathematical where it helps; no flattery; claim
    only what is proved or tested; always ask yourself whether what you wrote is correct; British
    spelling; gender-neutral language.

### 8.6 Reusing the responsibility code

The framework should reuse as much of the existing Lean code of `responsibility_theory` as possible.
Ideally, only import lines change and aliases are added; a few things are renamed only if necessary.
In order of preference:

24. **Use it unchanged, by import.** The library is the Lake library `Responsibility` of this
    package (rule 26, question A1), with the same Lean and Mathlib versions. Single modules of the
    library are imported, never its root file, which pulls in 341 of its 342 modules. The library
    and its namespace are `Responsibility`.
    The framework files that import it are ordinary files in a Lake library of their own, outside
    the default build, which then does not compile the library (measured; Section 7.3).
25. **Connect names by aliases on the framework side** (abbreviations, `export`, notation), so that
    the framework's vocabulary and `responsibility_theory`'s names refer to the same declarations.
    List the aliases in `NAMES.md`. Before aliases are introduced in bulk, check how the
    pretty-printer and the declaration browser display them, and keep every alias definitionally
    equal to what it names. Never open the namespace `Responsibility` at file level: that makes
    `Group` and `Path` ambiguous with Mathlib's names (measured) and would collide with likely
    names of the framework; use qualified names and the aliases
    (default, to be confirmed; register GL-2).
26. **If the code has to live in the new repository** (for example to place it in the framework's
    module hierarchy; decide this with the user), move or copy the files with only their import
    lines changed, and record the source commit. Placing the files in the framework's module
    hierarchy changes the module names, and with them the import lines of 339 of the library's
    342 files and every cited path. A copy that keeps the directory `Responsibility/` and the
    module names, as a second Lake library, changes no line; it comes with the licence text and
    a `NOTICE` that names the source commit, and it is never edited by hand.
27. **Rename only where unavoidable**, for example to resolve a clash with a framework name, and
    record every rename in `NAMES.md`. A rename is one scripted batch: an explicit table of old
    and new names, a dry run, one build, the regeneration of generated files, the checks, and
    every reference outside Lean updated in the same pass; historical records are not rewritten.
28. **Re-implement only what cannot be reused**, with a reason in the decisions register.

Answered (question A1, 3 December 2026; register DR-2): the library's Lean sources
(`Responsibility/` and `Responsibility.lean`) are copied into this repository unchanged, from
`responsibility_theory` at commit `3b9918d`: same paths, same lines, same module and declaration
names, so that every citation of a file, line or name stays valid. They form the Lake library
`Responsibility`, outside the default build, with the library's original options (`autoImplicit`
on). This copy is public and is the live one: a revision of the paper revises it here, and the
original repository is no longer touched. Rule 26 applies with two changes: the copy may be edited,
under the rules of Section 8, and rule 24's dependency is replaced by imports within this package.
The library's working notes, paper sources and tools stay in the original repository and are not
published. Where the library's Lean sources and the original repository's notes disagree after an
edit here, the sources here are authoritative.

Constraints:

- The repository `responsibility_theory` stays private and frozen at commit `3b9918d`: never edit,
  commit or push there, and never rewrite its history. A change to the library (for example
  replacing deprecated names before a Lean release removes them, or a revision of the paper) is
  made in the copy here, in one scripted batch with a build and the checks, and recorded in
  `NAMES.md` when it renames anything (rule 27). Edits that move citable lines are batched, since
  the paper cites files and lines.
- Reuse by import needs one Lean and Mathlib version. The Stage 0 check found that one version
  serves all three libraries: GameTheory and the framework are on Lean `v4.36.0` and Mathlib
  `v4.36.0`, and every module that the root file of `responsibility_theory` imports compiles
  unchanged with these versions (measured in a scratch copy; the library itself is pinned to a
  release candidate of the previous version and was not touched). No adaptation of the
  responsibility code is therefore needed for the framework to build. About 430 uses of deprecated
  names in it compile with warnings and must be replaced before a later release removes those names;
  whether and when the library's own version pins and these names are changed is the user's decision
  (question A3, approved). The copy in this repository is built by the framework's toolchain and
  pins, with no line changed (measured when it was copied). For later versions the rule stands.
  Compatibility with elazarg/GameTheory takes precedence (the user's tentative preference, 1
  December 2026): outside compatibility matters more than avoiding a few internal changes. If the
  two libraries do not build with the same Mathlib version, use the version that GameTheory builds
  with and adapt the responsibility code to it, in the copy here (see the first constraint), which
  is the one live copy of the code. If GameTheory lags far behind current Mathlib, ask the user
  whether to propose an update to GameTheory instead of moving the responsibility code to an older
  Mathlib.
- Before defining anything in the framework, check whether `responsibility_theory` already defines
  it (for example its generic-field set-up and transfer lemmas, finite minima and maxima, trees,
  strategies, information models, values and likelihoods), and reuse it if so. For `Core/` this
  means reuse of the scheme, not an import: `Core/` does not import the library. The library's
  generic-field set-up is the bundle of typeclasses of rule 1. Its cast lemmas (its word for
  transfer lemmas) concern its tree type and its responsibility functions, and they sit in files
  whose import closures have 79 to 121 modules; it has no type of distributions. The framework
  therefore reuses the scheme (a strictly monotone ring homomorphism between ordered fields; the
  cast from ℚ) and proves its own transfer lemmas in `Core/` (task 1.7), and only the responsibility
  part (the extensive-form view, the responsibility metrics and the examples built on them) imports
  the library's files (default; question D5). This also keeps a later conversion of `Core/` to files
  with a `module` header possible: such a file cannot import an ordinary file, while an ordinary
  file can import both kinds (measured), and the library consists of ordinary files. All framework
  files are ordinary files for now, as L17 of Section 6.2 records, and those that import the library
  stay ordinary (default; question D4). Whether a few general lemmas are moved into core files of
  the library, now in this repository, is the user's decision (question C10).
- The extensive-form view produces `responsibility_theory`'s own tree type. Its responsibility
  measures then apply to unfolded models directly. Nearly all of its axioms and theorems assume
  its well-formedness `GTree.WF`, which requires, besides the probability laws, that no label
  occurs twice on a path. For an unfolded model this is the label condition: no label (event
  type, owner's information state) occurs twice among the decision moves of the opened players on
  a history from the start state. It is weaker than perfect recall.
  It is a named hypothesis of the view and of every use of the library's theorems, not a part of
  the core's well-formedness, and models in which a label recurs are outside the view
  (default; question D8). Under this hypothesis the theorems apply to unfolded models as well.
  The correctness of the unfolding as a tree of the library (`TreeViewWF`, `TreeViewLeaves`) is
  proved in the trial of task 2.3 (Stage 2) and carried into Stage 4, where task 4.1 adds the
  correctness of likelihoods and reach probabilities; its arguments and conventions are those of
  Section 5.7 and L16.
- This repository is public. Its files refer only to public artefacts of `responsibility_theory`:
  they do not describe the state of any document that cites the library, and they point to no copy
  of its code that is not public. Answered (question A4, 3 December 2026; register RU-1): the
  passages are reworded (done in Version 2 of the plan and in the notes), the history of the public
  repository is not rewritten, and the Stage 0 notes are published in `notes/`. Once an archived
  version of the library is confirmed as published, Section 11 cites it.

### 8.7 Step protocol

Added in Version 3 (3 December 2026). The rules answer three failures of that day, all visible in
the history of the repository: a Lean file written before its design was settled, a statement about
the order of stages entered into this plan without a check against Sections 1.2 and 7.1, and files
committed before they had compiled. They bind every session and every agent.

35. **Specification before code.** A step is one task of Section 7.4 or a named part of one. Before
    its first Lean file is written, its specification stands in this plan or in the note of its
    task: what the step delivers, on which existing declarations it builds, where its files live
    (Section 7.3), and what it leaves out. A new type is not introduced where an existing one serves
    (principle 5); the specification names the existing declarations that were considered.
36. **Open points are asked, not assumed.** If the specification needs a decision that this plan
    does not contain, or one that it marks as open without a working default, or one for which the
    task says that it needs the user's answer, the step does not start: the question is put to the
    user with a proposal (Section 1.4). A working default stated in this plan stands until the user
    decides otherwise (Section 1.5). A general go-ahead from the user starts the next step whose
    specification is complete in this sense; it settles no open point.
37. **Statements before proofs.** Definitions and theorem statements are written first, in `Trial/`,
    where `sorry` is allowed, and are reviewed; proofs begin afterwards, and a proof does not change
    a reviewed statement. A statement that turns out to be wrong or unprovable goes back to review,
    with the reason.
    Claims are proved or disproved, not put to the user for approval (ruling 108); the user
    reviews meanings: definitions, readings of axioms, modelling choices. *Amended by ruling 117:*
    where one reading is clearly meant, the main session settles it and lists it, and the user can
    object; the user is asked, one question at a time, only where the main session cannot decide.
    *Amended by ruling 123 (26 December 2026):* the user is asked only about decisions that lock the
    project in, that is, which cannot be undone or beside which no other version could be put later.
    All other definitions, readings and modelling choices the main session reviews itself against
    their sources; it lists them with their meaning and names or adds the other versions. They do
    not wait for the user, who can object at any time.
38. **Nothing that does not compile enters the repository.** A Lean file is added to a folder that a
    Lake target compiles (the libraries and `Trial/`) only after `scripts/check.sh` has passed on
    it, and a commit that changes Lean files is made through `scripts/gate.sh`. A draft that does
    not compile yet is kept outside this repository; if it must survive the session, it goes to
    private storage, and `HANDOVER.md` says where it is and what is missing. This restricts rule 12:
    work in progress is pushed often, but only work that compiles.
39. **One step at a time.** A step is closed when its checks have passed, the registers it touches
    (`NAMES.md`, `DECISIONS.md`, `HANDOVER.md`, the README files, the notes) are updated in the same
    commit, and the commit is pushed. The next step opens after that, and no step opens while a
    build of an earlier one is running (rule 9).
40. **A change of this plan is one recorded batch.** Before the change, the places that state or use
    the changed point are listed by a search across this plan, the registers and the notes; all of
    them are changed in one commit; and the change is recorded in the section "What changed" of the
    current version (Section 1.6), with its date. A statement that a stage or a task needs less than
    Section 7.2 says is a change of Sections 7.1 and 7.2: it is made there, with the user's
    approval, or not at all.
41. **No axiom is required.** No axiom is required, kept, dropped, wanted or chosen by decision
    (ruling 46; design principle 1 of the introduction). The work proves which candidates satisfy
    which axioms, which axioms force which functional forms, and which axioms are incompatible;
    variants and readings of an axiom are axioms of their own. A question to the user is about
    models, data, scope, sources or the definition of a candidate, never about which axioms to
    require, and since ruling 123 only about a decision that locks the project in; where a result is
    needed, it is stated, not asked. The user's views on which axioms
    are more desirable guide the search for candidates and the order of the work, and are
    recorded as working views; the choice of axioms is ultimately society's, and the theory
    states which metrics result from each choice.
    The code base (Lean files, notes, plan, registers) recommends nothing on normative grounds, at
    most on technical ones, named as such; normative recommendations are reserved for papers.
    Normativity enters only through the user's choice of the axioms and candidates that are studied
    (ruling 119).

---

## 9. Success criteria, checkpoint notes and changes of course

### 9.1 Definition of done

A definition or theorem in the main build is done when:

- it contains no `sorry` and relies on no added axioms. The semantic axiom audit of task 0.6
  checks this: it collects the axioms of every constant of the library and allows only `propext`,
  `Classical.choice` and `Quot.sound`. The textual search for `sorry` and added axioms is a fast
  pre-check; alone it cannot see axioms that enter through imported code;
- it is stated over a generic ordered field wherever the mathematics allows (ℝ only where logarithms
  or real powers are needed, and for the necessity part of a characterisation, decision 15). Bridge
  theorems into real-valued types of Mathlib or GameTheory are stated for real scalars; they never
  replace a statement over the generic field (question A2, answered);
- definitions that produce values have transfer lemmas;
- it is invariant under relabelling wherever that applies;
- each new definition has at least one exact example (over ℚ);
- its documentation comment states the mathematical meaning in standard terms, and `NAMES.md` has an
  entry when the name comes from the literature;
- every document that cites it cites it correctly (checked by `scripts/check_cites.py`; rule 7).

A file belongs to the main build only if the root import file reaches it (rule 12). The definition
of done concerns single declarations; whether a document claims more than the declaration it
cites states is the subject of the claims audit at every checkpoint (rule 34).

### 9.2 Checkpoint notes

At the end of each stage, write `checkpoints/CHECKPOINT-<n>.md` with:

- what was done, with the names of the main theorems;
- which decisions froze;
- every change to the core, with the reason;
- every awkward spot (encoding overhead) found, and how it was resolved;
- what was harder than expected, and why;
- the results of the audit of the definition of done (Section 9.1) and of the claims audit
  (rule 34);
- the results of the tests of the representation choices that the stage ran (Section 6.2);
- open questions, and what the next stage needs;
- time used compared with the time box.

Then bring this plan up to date (it is a living document), open a pull request (pull requests are
opened only at checkpoints) and ask the user to review the note. Work stops there: the next stage
starts after the user's approval.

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

From the design document, restated in plain words. By the design document, R1 to R5, R11 and R12
restate the user's request, and R6 to R10 follow from the existing strands. Apart from the terms
of this plan (AI player, non-AI player), the wording differs from the design document's in small
points that have no consequence for the Lean code: R3 names the EMPO paper's recursion; R4 makes
actual goals optional; R5 has a shorter title; R6 says "move" for "micro-step"; R7 says "sets of
probabilities in world models, nested models with ambiguity"; R10 no longer names a file and a
type of the responsibility library. In Stage 0, R8 and R9 were extended, and an open point was
marked at R2 and at R11.

- **R1 One semantics.** A single object from which all metric families are defined, without copies
  of states, policies or information for each strand.
- **R2 Hierarchy with weights.** Coarse models are derived from finer ones by explicit reductions in
  time, space and actors. The weights and other data that a metric needs at a reduction are inputs
  of the metric's formula at the blind spots of the coarse model, computed from the finer model or
  estimated, and held next to the metric, not data of the model (ruling 16). Every metric commutes
  with every reduction, exactly or within a stated bound.
  Open (question C22; register HX-1): reductions in time, space and actors do not express the
  nested-model drafts, in which a single state–action pair is refined by a local sub-model and a
  coarse action stands for a set of options. The alternatives are (a) local refinement added to
  Section 5.9, (b) nested models as flat models with ambiguity moves and a refinement relation,
  and (c) action aggregation as a fourth reduction. Working default: (b) until Stage 6; (c) is
  examined there if (b) does not meet R7. R7 stands whichever alternative is chosen. Overtaken by
  rulings 11 and 13 to 16: models of partial scope must be natively possible, with local refinement
  beneath a part of a coarser model, and they are designed anew at Stage 6 (Section 5.9).
- **R3 Continuum allowed, not required.** Every definition has a finite, computable instance.
  Continuous time and state are generalisations whose finite special cases provably coincide with
  the finite layer. The EMPO paper's recursion is a special case at the level of theorems.
- **R4 Epistemic states of non-AI players in the state.** Beliefs, memory, observations and,
  optionally, actual goals are components of the state. Behaviour depends on the state only through
  the information map; a believed joint behaviour reads the tuple of the information states of the
  believed players (ruling 12). Wrong beliefs and forgetting are allowed. A modeller's belief about
  the present state of its own model is no component of that model's states: it is a separate item
  of the modeller's state (rulings 13 and 23; `notes/model-design.md`, Section 7.3).
- **R5 Epistemic states of AI players.** An AI player's information state is explicit, updated by a
  lawful filter, and available to the quantities that concern non-AI players, which depend on what
  the AI player will do.
- **R6 No simultaneity at the bottom.** One mover per move. Simultaneity arises only from hidden
  information or from coarse-graining. A correlated believed selection is a case of coarse-graining
  (ruling 18): it is written move by move, and after its selection a mover's information state
  records its own sub-move of the current event, which only the later factors of the joint law read
  (confirmed by the user: ruling 43, 10 December 2026).
- **R7 Ambiguity.** Non-probabilistic uncertainty is a first-class part of the framework: ambiguity
  nodes in responsibility, sets of probabilities in world models, nested models with ambiguity.
- **R8 Goals as properties of histories.** Reach goals and sequences of event outcomes (EMPO),
  prevention goals (steerability), undesired outcomes (responsibility) and utility functions
  (assistance games) are measurable sets or functions of event histories. Where a goal is attained
  at a time, its meaning fixes that time. The meaning of a goal label is a set of states (a reach
  goal, attained at the first visit), a sequence of cells (a waypoint-sequence goal, attained once
  successive waypoints have passed all its cells), or in general a set of finite history prefixes,
  attained as soon as the history has a prefix in the set; prefixes are not yet in the design.
  After the start state only waypoints count: a landing after a move that does not end an event
  attains nothing (decision 1). A set of complete histories does not fix the
  time of attainment and is not such a meaning. The core design covers reach goals and sequences
  of cells at successive waypoints (L6); general sets of history prefixes are
  Open (Stage 2, trial of task 2.2).
- **R9 Non-maximising decision rules.** Policies of AI players may be prescribed functional forms,
  such as the power-law policy or constraints on LP and on aggregate steerability, not only optima.
  Steerability is used with the weight 1 on every move. By its sources, a constraint on aggregate
  steerability is slack in models with a finite horizon and needs a stationary, discounted
  definition, which does not exist yet; it is open, and it may not fit design principle 3 of Section
  5.1 (discounting inside the capabilities).
- **R10 Lean discipline.** Generic scalars, mathematics separated from computation, encodings that
  do not leak into results, and reuse of the existing tree library.
- **R11 Finite time.** No cyclic or infinite-time models. Every model terminates. The values at the
  terminal states of a truncated model are inputs of a metric's formula, held next to the metric,
  not data of the model (ruling 16).
  Open (question B3; register CO-2): the worked example of the trajectory-power note is stationary,
  and two propositions of the EMPO paper contain infinite sums. The alternatives are (a) to keep
  this requirement and to state such examples with an event cut and an error bound, (b) in
  addition, outside the rank-based core and for fixed policies, a uniqueness certificate by which
  stationary examples can be checked exactly (still to be proved), and (c) to admit cyclic models
  in the core. Working default: (a), with (b) as an option; the requirement stands.
- **R12 Extensibility.** Active inference (as a model of human behaviour, and possibly as a decision
  rule for AI players) and the aspiration-based policies of Dima et al. (2025) can be added later
  without changing the core.

---

## 10. Questions for the user

Ask each question when the stage in brackets begins, together with your proposal.

1. (Stage 0) The repository's name, the GitHub account it should live under, its visibility, and its
   licence. Answered: the repository is `mensch72/lean_safe_agent_design`; it is public and under
   the Apache 2.0 licence; the root namespace is `SafeAgents`.
2. (Stage 0) The policy for branches and pull requests, and whether continuous integration should
   run. Answered: there is no continuous integration; pull requests are opened only at
   checkpoints; between checkpoints the work is pushed to the working branch without a pull
   request.
3. (Stage 0) How to reuse `responsibility_theory`: as a dependency at a fixed commit, or with its
   code moved into the new repository (only import changes). And, once the versions are known,
   confirmation of the Mathlib version: the user's tentative preference is GameTheory's, with the
   responsibility code adapted to it. The second part is answered by the Stage 0 check: Lean and
   Mathlib `v4.36.0` serve the framework, GameTheory and the responsibility library, and the
   responsibility code needs no adaptation for the framework to build (Section 8.6); what remains is
   the user's approval of this version plan, given on 3 December 2026 (question A3). Answered
   (question A1, 3 December 2026; register DR-2): the first part. The library's Lean sources are
   copied unchanged into this repository as the Lake library `Responsibility`, which is the live
   copy from now on; the original repository is no longer touched (Section 8.6).
4. (Stage 2) The convention L9 for beliefs after observation histories of probability zero.
5. (Stage 3) Whether the copies of the trajectory-power note (definitions of q, q^ω, Ψ and p₀, and
   the weight theorem) and of the steerability note in the literature folder are the current
   versions. Both notes are at hand, so they need not be requested; the copy of the
   trajectory-power note carries draft marks. It defines q and q^ω; no source has a symbol q_h.
   The copies are current but are first drafts, not fixed (ruling 66): a difference from the
   plan is settled on its merits and reported, not taken as an error of the plan. Until
   then tasks 1.6 and 2.12(a), which draw on the trajectory-power note, use its copy under this
   default.
6. (Stage 3) Which of the EMPO paper's results to formalise first, and whether to attempt the
   axiomatic characterisations. The second part is answered (decision 15, 3 December 2026): the
   characterisations are a main activity, with established theorems as named hypotheses.
7. (Stage 4) Which responsibility measures the framework applies first, and which theorems of
   `responsibility_theory` to transport first. Open (question C4; register WP-5): the candidates are
   the variants 0 to 4 of Heitzig and Hiller, a further measure of the library, and the library's
   working main measure, alone or in sequence. Working default: the trial file of task 2.3 applies
   one of the variants; Stage 4 treats the variants first and the working main measure second; every
   claim is stated per measure.
8. (Stage 6) The drafts on nested models with ambiguity, if Stage 6 should follow them; and whether
   hierarchies should be chains or general partial orders (decision 14). Three drafts
   (Heitzig et al. n.d.) are in the literature folder. The latest, `paper2.tex`, is taken as the
   current one (default; question D16), and Stage 6 takes its statements from it
   (default; question C21).
   Open (question C22; register HX-1): how nested models with ambiguity enter the hierarchy of
   Section 5.9; the alternatives and the working default are stated at R2 (Section 9.6). Overtaken
   by rulings 11 and 13 to 16: models of partial scope must be natively possible, and Stage 6
   designs them anew (Section 5.9).
9. (Stage 8) Whose power counts in the metrics: humans only, or also other non-AI players such as
   animals. This is a normative input. Partly answered (ruling 12): the humans whose power counts
   are a field of the modeller's record, a function of the state, and in addition an argument of the
   metrics that aggregate over humans; who is counted where the population changes is part of each
   candidate metric (ruling 28). Whether animals or other non-AI players count stays open.
10. (Any stage) The time box for each stage. Answered for Stage 0: 12 hours; work stops at
    Checkpoint 0 for the user's approval. The time boxes of the later stages are still asked for,
    each when its stage begins.
11. (Stage 2, before task 2.18) The form of the libraries of decision 17: folders of the one Lake
    library `SafeAgents` (`SafeAgents/Models`, `SafeAgents/Power` and so on), so that module names
    and namespaces agree, one build and one audit cover everything, and the package has no module
    names as general as `Models` or `Power`, which in Lean are global across packages; or Lake
    libraries of their own at the top level of the repository, literally next to `Responsibility/`.
    Answered (the user, 3 December 2026): folders.
12. (Stage 2, before task 2.18) Whether the event game form belongs to the library `Models` or stays
    in the core. Answered (the user, 3 December 2026): it stays in the core, and every other type of
    model goes into `Models`. What freezes at Checkpoint 2 is thus the folder `Core/` as it then
    stands, and the word "core" keeps one meaning. Section 7.3 names the planned modules that this
    plan counts as defining types of models (default).
13. (Stage 2, task 2.1; Checkpoint 2) The representation of domains (decision 16): a predicate on
    event game forms with their goal and policy data, or a type with an interpretation map into
    these. The trial of task 2.1 writes the EMPO paper's setting both ways and reports the code each
    needs beyond the mathematical statements. Answered (the user, 3 December 2026): the choice is
    left to the project. Criterion: the representation in which parts (c) to (e) of the trial need
    less code beyond the mathematical statements (casts, transport lemmas, auxiliary definitions;
    the encoding overhead of Section 4.7). If the two do not differ in this, the predicate is taken,
    because the later changes of the domain (decision 16) then change a predicate and not a type.
    The note of Checkpoint 2 states the comparison and the choice, and the user can overrule it
    there. Result (12 December 2026; `notes/power-axiomatics.md`, Section 6.5): applied as worded,
    the criterion gives the type (code beyond the statements, type against predicate: 49 against
    420 lines with helper lemmas, 36 against 90 without); what would change it is listed there,
    chiefly the interpretation of the type in the general layer. Decided at Checkpoint 2 (ruling
    78): the type; on the Tick domain two counts disagreed, and the checkpoint note states both.
14. (Stage 2, before task 2.1 (e) is closed) The three questions of `notes/model-design.md`, Section
    11.3: whether ρ = 1 is accepted for the candidates that are to satisfy the truncation axiom
    (rulings 29 and 31; the axiom forces it, and ρ ≠ 1 stays as a candidate known to fail it); which
    of the proposed axioms on who is counted the user wants (ruling 28; a value judgement); and
    whether, within one round, a person's information may record the action that this person has just
    chosen, which only the later draws of the joint law read (design principle 1 of Section 5.1; a
    technical question). The first is answered (the user, 10 December 2026; ruling
    41): yes. The second is deferred by the user until the table of the proposed axioms is complete
    (ruling 42), and then withdrawn: no axiom is required, the table is a result (ruling 46). The
    third is answered (ruling 43): yes, the record. The batch was started before
    any was answered (ruling 37).
15. (Stage 2, task 2.1 (d) and (e)) How the product of two models is repaired on the Round domain as
    a predicate (decision 16, with the alternatives). Recommended: form the product along a matching
    of the movers. Answered (the user, 10 December 2026; ruling 39): along a matching of the movers.

**Questions found in Stage 0.** The inspection of the sources raised 83 further questions. They are
not repeated here: `notes/questions.md` holds them, each with its options, a recommended default
and the stage that first needs the answer. They are in five classes: A (4 questions, needed at
Checkpoint 0), B (8, needed before the core is frozen at Checkpoint 2), C (29, needed at a later
stage), D (21, settled by the stated default unless the user objects) and E (21, possible errors
or gaps in the sources, for information).
Section 1.5 explains the markers by which this plan refers to them. Class A:
*A1. How does the framework obtain the responsibility library, and from when?* Answered
(3 December 2026): its Lean sources are copied unchanged into this repository and are the live copy
from now on (Section 8.6).
*A2. Decision 8: does "build on GameTheory wherever it fits" mean bridge theorems in a separate
library?* Answered (3 December 2026): yes, in the same package unless that slows builds down much,
else in a sub-package (Section 7.3).
*A3. Version plan: one toolchain, and no change in the library's repository now?* Approved
(3 December 2026).
*A4. Passages in public files that the publication rule excludes.* Answered (3 December 2026):
reworded, history kept, notes published.
Class B:
*B1. Normalisation of the EMPO scales: is it adopted, and in which reading?*
*B2. Normalisation: which robot policy goes with the normalised L?*
*B3. Cyclic (stationary) examples: exact reproduction, or an event cut with an error bound?*
*B4. Which events enter a trajectory goal's event sequence?* (reformulated at Checkpoint 1)
*B5. The human model for trajectory goals: an aiming map, or a policy for whole goals?*
*B6. Is ambiguity resolved per state or per history?*
*B7. Contact with GameTheory's maintainer.* Answered (3 December 2026): after the trial of task
2.14, with a text that the user approves then.
*B8. Contributions to Mathlib or to GameTheory.*
Added in Stage 2 by the review of 3 December 2026 (`notes/what-belongs-where.md`); not among the
83 of Stage 0. All four are answered (4 December 2026); the answers are recorded in
`notes/questions.md` and are applied to this plan with the batch of 9 and 10 December 2026 (Section
1.6; `notes/model-design.md` is the specification of that batch):
*B9. The goal measure: given with the goal set, or chosen with the metric?* Answered: given with
the goal set, as a volume that adds up when goals are merged.
*B10. Ψ and p₀: the evaluator's choice, or a fact about the human?* Answered: Ψ is a feature of
the world model; p₀ is a specification of the goal set.
*B11. Joint policies: may the choices within one step be correlated?* Answered: yes, except on
the analyst's finest continuous model; one joint policy conditioned on the goal of h.
*B12. "All non-robot agents": every player that is not an AI player?* Answered: yes.
The proposed normalisation of the EMPO scales (B1, B2) is not decided. Since Version 3, B1 and B2
are first needed by task 3.2 and B4 by the axiomatics of Stage 3, not before Checkpoint 2.

---

## 11. References

- Aumann, R.J. (1976) 'Agreeing to disagree', *The Annals of Statistics*, 4(6), pp. 1236–1239.
  <https://doi.org/10.1214/aos/1176343654>
- Crawford, V.P. and Sobel, J. (1982) 'Strategic information transmission', *Econometrica*, 50(6),
  pp. 1431–1451. <https://doi.org/10.2307/1913390>
- Da Costa, L., Parr, T., Sajid, N., Veselic, S., Neacsu, V. and Friston, K. (2020) 'Active
  inference on discrete state-spaces: a synthesis', *Journal of Mathematical Psychology*, 99,
  102447. <https://doi.org/10.1016/j.jmp.2020.102447>
- Davis, M.H.A. (1984) 'Piecewise-deterministic Markov processes: a general class of non-diffusion
  stochastic models', *Journal of the Royal Statistical Society: Series B (Methodological)*, 46(3),
  pp. 353–388. <https://doi.org/10.1111/j.2517-6161.1984.tb01308.x>
- de Moura, L. and Ullrich, S. (2021) 'The Lean 4 theorem prover and programming language', in
  Platzer, A. and Sutcliffe, G. (eds) *Automated Deduction – CADE 28*. Lecture Notes in Computer
  Science, 12699. Cham: Springer, pp. 625–635. <https://doi.org/10.1007/978-3-030-79876-5_37>
- Degenne, R. (2025) 'Markov kernels in Mathlib's probability library', arXiv:2510.04070.
  <https://doi.org/10.48550/arXiv.2510.04070>
- Degenne, R., Ledvinka, D., Marion, E. and Pfaffelhuber, P. (2025) 'Formalization of Brownian
  motion in Lean', arXiv:2511.20118. <https://doi.org/10.48550/arXiv.2511.20118>
- Dima, S., Fischer, S., Heitzig, J. and Oliver, J. (2025) 'Non-maximizing policies that fulfill
  multi-criterion aspirations in expectation', in Freeman, R. and Mattei, N. (eds) *Algorithmic
  Decision Theory. ADT 2024*. Lecture Notes in Computer Science, 15248. Cham: Springer.
  arXiv:2408.04385. <https://doi.org/10.48550/arXiv.2408.04385>
- Friston, K., Da Costa, L., Hafner, D., Hesp, C. and Parr, T. (2021) 'Sophisticated inference',
  *Neural Computation*, 33(3), pp. 713–763. <https://doi.org/10.1162/neco_a_01351>
- Gershuni, E. (n.d.) *GameTheory: formalized game theory in Lean 4*, version 4.36.0 [software].
  Release tag `v4.36.0` (commit `c20fa93c`); inspected in Stage 0 at commit `8aab006e`.
  <https://github.com/elazarg/GameTheory>
- Givan, R., Dean, T. and Greig, M. (2003) 'Equivalence notions and model minimization in Markov
  decision processes', *Artificial Intelligence*, 147(1–2), pp. 163–223.
  <https://doi.org/10.1016/S0004-3702(02)00376-4>
- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2016) 'Cooperative inverse
  reinforcement learning', *Advances in Neural Information Processing Systems 29*.
  arXiv:1606.03137. <https://doi.org/10.48550/arXiv.1606.03137>
- Heitzig, J. (2026a) 'Steerability of a robot fleet by one overseer: mirrored axioms and their
  relation to human power', working note.
  <https://mensch72.github.io/posts/2026-11-fleet-steerability/>
- Heitzig, J. (2026b) 'Would a robot that manages human power keep its promises? Dynamic consistency
  of the power-law policy of Heitzig and Potham (2026), on toy trees', working note, 28 November.
  The note describes itself as a sketch in which nothing is proved.
  <https://mensch72.github.io/posts/2026-11-empo-dynamic-consistency/>
- Heitzig, J. (2026c) 'Steerability of AI systems by a human overseer: mirroring the axioms of
  human power', short paper based on Heitzig (2026a), work in progress, unpublished.
- Heitzig, J. (in preparation) 'Human power over trajectory goals in an event-driven continuous
  world, and its consistent coarse-graining'.
- Heitzig, J. (2026) *responsibility_theory* [Lean 4 library]. Not public at present; it backs
  documents that cite its declarations by name, file and line.
- Heitzig, J. et al. (n.d.) Drafts on nested ambiguous (credal) Markov decision processes and
  their value-directed refinement, unpublished: 'Value-directed refinement of nested ambiguous
  MDPs' (`paper2.tex`, taken as the current one; Section 3.2); 'Value-directed refinement of
  credal MDPs: certified brackets, value of information, and the action-refinement special case';
  'Refinement trees: a consequence structure with a once-per-pair oracle'.
- Heitzig, J. and Hiller, S. (2020) 'Degrees of individual and groupwise backward and forward
  responsibility in extensive-form games with ambiguity, and their application to social choice
  problems', arXiv:2007.07352. <https://doi.org/10.48550/arXiv.2007.07352>
- Heitzig, J. and Potham, R. (2026) 'A fair objective for human-empowerment-preserving AI:
  desiderata, design, and likely behavioral consequences', arXiv:2608.08240.
  <https://doi.org/10.48550/arXiv.2608.08240>
- Iyengar, G.N. (2005) 'Robust dynamic programming', *Mathematics of Operations Research*, 30(2),
  pp. 257–280. <https://doi.org/10.1287/moor.1040.0129>
- Laidlaw, C., Bronstein, E., Guo, T., Feng, D., Berglund, L., Svegliato, J., Russell, S. and
  Dragan, A. (2025) 'AssistanceZero: scalably solving assistance games', *Proceedings of the 42nd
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
- Waugh, K., Schnizlein, D., Bowling, M. and Szafron, D. (2009) 'Abstraction pathologies in
  extensive games', *Proceedings of the 8th International Conference on Autonomous Agents and
  Multiagent Systems (AAMAS 2009)*, pp. 781–788. <https://doi.org/10.1145/1558109.1558119>
- Wiesemann, W., Kuhn, D. and Rustem, B. (2013) 'Robust Markov decision processes', *Mathematics of
  Operations Research*, 38(1), pp. 153–183. <https://doi.org/10.1287/moor.1120.0566>

---

## Appendix A. Lean sketch of the finite single-level model

The finite core was designed in Stage 0 (task 0.5) as Lean files that compile with Lean and Mathlib
`v4.36.0`: nine files, with no `sorry` and no added axiom. Section 6.2 records its decisions (L1 to
L7, L10 to L16). Since the start of Stage 1 the sketch is the main library: its files are the
modules `SafeAgents.Core.Dist.Meas`, `SafeAgents.Core.Dist.FinDist`, `SafeAgents.Core.Linear`,
`SafeAgents.Core.Eval`, `SafeAgents.Core.Fin`, the module of the first metrics (since task 2.18
`SafeAgents.Models.Goals` and `SafeAgents.Power.Metrics`), `SafeAgents.Examples.Toy` and
`SafeAgents.Bridges.Mathlib` (in the sketch: `Trial.CoreSketch.Meas`, `Dist`, `Linear`, `Eval`,
`Game`, `Metric`, `Toy` and `Bridges`), to which the batch of 9 and 10 December 2026 added
`SafeAgents.Core.Wait`; the tree view is in `SafeAgents/Resp/Unfold.lean` since task 2.3, the
set-valued operator in `SafeAgents/Aspiration/Sets.lean`. The namespace is `SafeAgents`. The blocks
below are quoted verbatim from these files as they are after that batch. `Charges` and `toFinsupp`
are in namespace `FinDist`; `isTerminal`, `IsMove`, `WF` and `Staged` are in namespace
`EventGameForm`, with the variables `{S : GameSig} {X K : Type} (G : EventGameForm S X K)`; `OnMenu`
and `Legal` are in namespace `Profile`, and `LegalAtDraws` is in namespace `StatePolicy`; since task
2.18 they are `Profile.IsPolicy` and `StatePolicy.IsPolicyAtDraws` (ruling 61), and the blocks keep
the names of that batch. Laws are predicates on the data (L7), as well-formedness is in
`responsibility_theory` (`GTree.WF`, with the lemmas `GTree.wf_decision_iff`, `GTree.wf_chance_iff`
and `GTree.wf_ambiguity_iff`). Ids such as (C9) or (F8) in the doc comments name the constraints
that the core design had to meet; `DECISIONS.md` lists them.

With that batch the type parameter `Rate` and the fields `disc` and `occ` went. The form stores for
every move the law of its waiting time (`hold : Move S X → WaitLaw K`), and the clauses of
well-formedness on `disc` and `occ` are replaced by one on `hold`; the weights are a metric's
(rulings 1, 2, 7, 20 and 38; L2, L4, L7). The machinery reads state policies, to which profiles and
believed joint policies lift (rulings 4 and 12; L11).

Not in the sketch, and open as Section 6.2 says: meanings that are sets of finite history prefixes
(L6); recall at all histories (L7); the proofs of the statements on the tree view and on reach
probabilities (L14, L16). Since the batch the predicate "the landing probability of a target is at
most its weight" (L6, L7) is in the trial library (`EventGameForm.LandingBound`), the weight on the
states is the importance measure of a world model divided by the precision of a goal set (Section
5.5), and believed joint policies (L11) are in the core (`InfoPolicy`).

Module `SafeAgents.Core.Dist.Meas`: reference layer of finite measures and kernels (L1).

```lean
/-- a finite measure: a finitely supported weight function -/
abbrev Meas (K α : Type) [Zero K] : Type := α →₀ K

/-- a finite kernel -/
abbrev Kern (K α β : Type) [Zero K] : Type := α → Meas K β
```

Module `SafeAgents.Core.Dist.FinDist`: weighted lists, the data of a model, with the proposition in
which laws are stated and the denotation (L1, L7).

```lean
/-- A finite weighted list of points of `α` with weights in `K`. -/
@[ext] structure FinDist (K : Type) (α : Type) where
  /-- the listed points with their weights, in a fixed order -/
  entries : List (α × K)

/-- A finite kernel given by data: one weighted list per source point. -/
abbrev FinKernel (K : Type) (α β : Type) : Type := α → FinDist K β
```

```lean
/-- `a` is listed with a non-zero weight.  This is the '≠ 0' proposition in which the laws of a
model are stated; it needs no decidable equality. -/
def Charges [Zero K] (d : FinDist K α) (a : α) : Prop := ∃ w, (a, w) ∈ d.entries ∧ w ≠ 0
```

```lean
/-- **the denotation** of a weighted list: its finitely supported weight function -/
def toFinsupp (d : FinDist K α) : Meas K α := d.expect fun a => Finsupp.single a (1 : K)
```

Module `SafeAgents.Core.Linear`: the linear solution operator (L5).

```lean
/-- one step of the linear system: `c x + ∑ y, k x y • v y` -/
def linStep (c : X → V) (k : Kern K X X) (x : X) (v : X → V) : V := c x + Meas.expect (k x) v

/-- the rank law of a kernel: every transition of non-zero weight lowers the rank (C9) -/
def RankDecreasing (rank : X → ℕ) (k : Kern K X X) : Prop :=
  ∀ x, ∀ y ∈ (k x).support, rank y < rank x

theorem linStep_local {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c : X → V) :
    RankLocal rank (linStep c k) := fun x _ _ hvv =>
  congrArg (c x + ·) (Meas.expect_congr fun y hy => hvv y (h x y hy))

/-- **The linear solution operator**: the solution of `V = c + K V` by backward induction on the
rank, with values in a module. -/
def linSolve (rank : X → ℕ) (c : X → V) (k : Kern K X X) : X → V :=
  rankFix rank (linStep c k) 0
```

Module `SafeAgents.Core.Eval`: the agreement lemma of the table evaluator (L15).

```lean
/-- **Agreement lemma of the table evaluator**: on every listed state it computes the recursion
on the rank. -/
theorem tableValue_eq {rank : X → ℕ} {F : X → (X → β) → β} (bot : X → β) (xs : List X)
    (h : ReadsBelow rank F xs) (x : X) (hx : x ∈ xs) :
    tableValue F bot xs x = rankFix rank F bot x :=
  (tableValue_eq_rankRec bot xs h x hx _ (Nat.lt_succ_self _)).symm
```

Module `SafeAgents.Core.Wait`: the laws of waiting times (L4).

```lean
/-- a piece of a waiting time -/
inductive WaitPiece (K : Type) : Type
  /-- the fixed duration `d` -/
  | fixed (d : K)
  /-- an exponential clock of rate `rate` -/
  | clock (rate : K)
  /-- a clock of rate `rate`, given that it rings before the time `d`; `surv` is the
  probability that it does not -/
  | cut (rate : K) (d : K) (surv : K)

/-- **A law of a waiting time**: a finite mixture of finite sequences of pieces -/
abbrev WaitLaw (K : Type) : Type := FinDist K (List (WaitPiece K))
```

```lean
/-- a well-formed piece: a fixed duration that is not negative, positive rates, a positive
cut-off time for a cut clock, and a survival probability strictly between 0 and 1 -/
def WaitPiece.WF [Zero K] [One K] [Preorder K] : WaitPiece K → Prop
  | .fixed d => 0 ≤ d
  | .clock Λ => 0 < Λ
  | .cut Λ d s => 0 < Λ ∧ 0 < d ∧ 0 < s ∧ s < 1

/-- **a well-formed law**: a probability whose charged sequences have well-formed pieces -/
def WaitLaw.WF [Semiring K] [PartialOrder K] (l : WaitLaw K) : Prop :=
  l.IsProb ∧ ∀ ps, l.Charges ps → ∀ p ∈ ps, p.WF
```

Module `SafeAgents.Core.Fin`: kinds of movers, signature, labels, moves, the game form, its
well-formedness, profiles, state policies and joint policies, and the stages of a move (L2 to L4,
L7, L10 to L12, L14).

```lean
/-- the three kinds of movers (C5) -/
inductive Kind : Type
  | player
  | chance
  | ambiguity
  deriving DecidableEq, Repr
```

```lean
/-- The static signature of a finite event game form. -/
structure GameSig where
  /-- movers: players (AI and non-AI), chance, the ambiguity agent -/
  M : Type
  /-- event types (types of moves) -/
  E : Type
  /-- information states (labels of information sets), one type for all movers -/
  B : Type
  /-- actions, one type for all movers (L3; C6) -/
  A : Type
  [decM : DecidableEq M]
  [decE : DecidableEq E]
  [decB : DecidableEq B]
  [decA : DecidableEq A]
  /-- the kind of each mover -/
  kind : M → Kind
  /-- the owner of each event type: the one mover of a move of that type (F2) -/
  owner : E → M
  /-- the actions available in a move of type `e` to its owner in information state `b`, in a
  fixed order (C1: availability is a function of the mover's information) -/
  menu : E → B → List A

attribute [instance] GameSig.decM GameSig.decE GameSig.decB GameSig.decA
```

```lean
/-- a label: what a policy reads at a move, the event type and the owner's information state.
The label determines the mover and the menu (C1, C2). -/
abbrev GameSig.Label (S : GameSig) : Type := S.E × S.B

/-- the mover of a label -/
abbrev GameSig.mover (S : GameSig) (l : S.Label) : S.M := S.owner l.1
```

```lean
/-- One move with everything that happened in it: source state, event type, pre-event state,
action and landing state.  Histories are lists of moves, so goals and contributions can refer to
actions (C30, C31). -/
structure Move (S : GameSig) (X : Type) where
  /-- the state before the move -/
  src : X
  /-- the event type -/
  e : S.E
  /-- the pre-event state -/
  y : X
  /-- the action of the owner -/
  a : S.A
  /-- the landing state -/
  dst : X
  deriving DecidableEq
```

```lean
/-- The finite event game form over the signature `S`, states `X` and scalars `K`.  The fields
are data (weighted lists, laws of waiting times); no law is part of the type (F8). -/
structure EventGameForm (S : GameSig) (X : Type) (K : Type) where
  /-- information maps `b_i : X → B`, for every mover and every state (F7) -/
  info : S.M → X → S.B
  /-- the pre-event kernel `R(x; e, y)` (C8); no listed draw means terminal -/
  pre : X → FinDist K (S.E × X)
  /-- the landing kernel `L_e(y, a; x′)` (post-event transition kernel) -/
  land : S.E → X → S.A → FinDist K X
  /-- the law of the waiting time of a move: the time that the step takes, given where it
  starts, which event comes, what is done and where it ends -/
  hold : Move S X → WaitLaw K
  /-- the waypoint flag of a move of type `e` from pre-event state `y` -/
  wp : S.E → X → Bool
  /-- the rank; the only law is that every move lowers it from source to landing state (F3) -/
  rank : X → ℕ
```

```lean
/-- terminal states: no pre-event draw is listed (C10).  For a well-formed game form this is the
same as "no outgoing pre-event mass" (`WF.pre_mass`). -/
def isTerminal (x : X) : Bool := (G.pre x).entries.isEmpty
```

```lean
/-- `m` is a move of the game form: all three stages have non-zero weight (C9).  A proposition
without decidability assumptions; `moves` lists the moves from a state. -/
def IsMove (m : Move S X) : Prop :=
  (G.pre m.src).Charges (m.e, m.y) ∧ m.a ∈ G.menuAt m.e m.y ∧
    (G.land m.e m.y m.a).Charges m.dst
```

```lean
/-- **Well-formedness of a finite event game form.**  Exactly these clauses; every clause about a
transition is restricted to draws listed with a non-zero weight (C9). -/
structure WF [PartialOrder K] : Prop where
  /-- pre-event weights are non-negative -/
  pre_nonneg : ∀ x, (G.pre x).NonNeg
  /-- a state is terminal or its pre-event kernel has total mass one -/
  pre_mass : ∀ x, G.isTerminal x = true ∨ (G.pre x).mass = 1
  /-- the menu of a charged draw is non-empty and has no repetitions -/
  menu_ok : ∀ x p, (G.pre x).Charges p →
    G.menuAt p.1 p.2 ≠ [] ∧ (G.menuAt p.1 p.2).Nodup
  /-- chance has a single action -/
  chance_forced : ∀ x p, (G.pre x).Charges p →
    S.kind (S.owner p.1) = Kind.chance → (G.menuAt p.1 p.2).length = 1
  /-- the landing kernel of a charged draw and an available action is a probability -/
  land_prob : ∀ x p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, (G.land p.1 p.2 a).IsProb
  /-- the rank law (F3) -/
  rank_lt : G.RankLaw
  /-- the law of the waiting time of every move is well-formed -/
  hold_wf : ∀ m, G.IsMove m → (G.hold m).WF
```

```lean
/-- A behavioural policy profile: for every label `(e, b)` a weighted list of actions.  The part
of mover `i` is the restriction to the event types owned by `i`; a resolution of ambiguity is the
part of the ambiguity agent (F6); chance has the trivial policy on its single action. -/
abbrev Profile (S : GameSig) (K : Type) : Type := S.E → S.B → FinDist K S.A
```

```lean
/-- at every label, only actions of the menu are charged -/
def OnMenu [Zero K] (π : Profile S K) : Prop := ∀ e b a, (π e b).Charges a → a ∈ S.menu e b

/-- **A legal profile**: at every label only actions of the menu are charged, and where the menu
is not empty the policy is a probability. -/
structure Legal [Semiring K] [PartialOrder K] (π : Profile S K) : Prop where
  /-- only actions of the menu are charged, at every label -/
  onMenu : π.OnMenu
  /-- a probability where the menu is not empty -/
  prob : ∀ e b, S.menu e b ≠ [] → (π e b).IsProb
```

```lean
/-- a state policy: for every event type and pre-event state a weighted list of actions -/
abbrev StatePolicy (S : GameSig) (X K : Type) : Type := S.E → X → FinDist K S.A

/-- a joint policy of a group of movers: for every event type a weighted list of actions, given
the tuple of the members' information states (`none` for the movers outside the group) -/
abbrev InfoPolicy (S : GameSig) (K : Type) : Type := S.E → (S.M → Option S.B) → FinDist K S.A
```

```lean
/-- **Legal at the draws** of a form: on the menu at every pair, and a probability at every draw
that the form makes from some state, where the menu is not empty.  The laws of the closed
kernels ask this. -/
structure LegalAtDraws [Semiring K] [PartialOrder K] (σ : StatePolicy S X K)
    (G : EventGameForm S X K) : Prop where
  /-- only actions of the menu are charged, at every pair -/
  onMenu : σ.OnMenu G
  /-- a probability at every draw of the form whose menu is not empty -/
  prob : ∀ x p, (G.pre x).Charges p → G.menuAt p.1 p.2 ≠ [] → (σ p.1 p.2).IsProb
```

```lean
/-- combinators for the three stages of a move -/
structure Staged (G : EventGameForm S X K) (β γ δ : Type) where
  /-- combine the values `q e y` of the pending moves after the draw from `x` (at a terminal
  state: the continuation value) -/
  draw : (x : X) → (S.E → X → δ) → β
  /-- combine the values `q a` of the owner's actions at the move `(x; e, y)` -/
  act : (x : X) → (e : S.E) → (y : X) → (S.A → γ) → δ
  /-- combine the values `v x′` of the landing states of the move `(x; e, y, a)` -/
  land : (x : X) → (e : S.E) → (y : X) → (a : S.A) → (X → β) → γ
```

Module `SafeAgents.Models.Goals` (until task 2.18 part of the module of the first metrics): the
meaning of a goal label (L6).

```lean
/-- the meaning of a goal label -/
inductive Meaning (X : Type) : Type
  /-- a reach goal: a set of states, attained at the first waypoint in it (EMPO paper) -/
  | reach (target : X → Bool)
  /-- a waypoint-sequence goal: cells to be visited in this order at successive waypoints
  (a plain waypoint sequence is the case of one-point cells) -/
  | waypoints (cells : List (X → Bool))
```
