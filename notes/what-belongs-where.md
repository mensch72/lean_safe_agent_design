# What belongs where: world model, model of the agents, metric, preferences

Status: the record of a review made on 3 December 2026 at the user's request, with the questions it
leaves open. It is not a decision and it changes nothing: no Lean file, no decision of the plan and
no register entry is changed by it. The batch that applies it is listed in Section 8 and waits for
the user's answers to the four questions of Section 7. Line numbers are those of commit `520b97e`;
"plan n" is line n of `plan.md`. One item of the batch is applied, item 5 of Section 8 (the word
"instance"), because it depends on none of the four questions: commits `010964c` (plan and
handover), `fb45020` (the trial file of the Round domain) and the commit that adds this sentence
(the notes).

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

Added on 4 December 2026, and not applied either: ruling 8 of Section 1 with Section 5.1 (the
types of goals are common to all strand libraries), the correction at the head of Section 4 (time),
and rulings 9 to 11 of Section 1 (everything beside the dynamics is per robot; decision
procedures are per robot, and a metric may read a whole hierarchy of models; models of partial
scope must be natively possible). The line numbers in the additions before ruling 9 are those of
commit `8690f63`.

All four questions of Section 7 are answered (the user, 4 December 2026), and so is the question on
time at the head of Section 4. The specification of the batch is `notes/model-design.md`; the user
reviews it before anything is applied. Rulings 12 to 43 of Section 1 (4 to 10 December 2026) hold
the user's answers on the specification, the confirmed picture of a robot's models, the order of
work (checks and the notion of overlapping models first, no batch before), how two
descriptions of one part of reality relate, where the numbers for a model's blind spots
live, how a robot models other robots, what behaviour a coarse world model contains, the
laws of motion of continuous models, where aspiration-based rules stand, the orders of
aggregation, the start of the implementation, that there are no time units, how the product of two
models is formed, that the goal types of the first core stay in the library for now, and the answers
to the three questions of Section 11.3 of the specification (the exponent ρ; who is counted; the
record of one's own action). The three independent checks of the specification have reported
(mathematics, conformance, Lean); it is not sound yet and is being revised (Version 2) before
anything is applied.

## 1. Why this review

The user's rulings of 3 December 2026 that led to it, each in this note's words:

1. **Discount weights** (3 December 2026). An event game form must not have a discount weight.
2. **Discount factors** (3 December 2026). γ_h is neither a datum of a model nor a parameter of a
   domain. It is purely a parameter that may or may not show up in power metrics, and it has no
   meaning otherwise, since there are no utility functions and no rewards; the exception is
   assistance games, where a discount factor may be part of the human's preference model. This
   review reads the ruling as holding for γ_r and for the occupation mass κ of one step as well
   (Section 7, readings).
3. **Goal integration** (3 December 2026). There is no goal averaging. There is goal integration,
   with a measure, and that measure is not a probability measure.
4. **Behaviour primitives** (3 December 2026). Goal averaging is removed altogether. Two primitives
   take its place. π_{−h}(g_h) is the joint behaviour policy of all non-robot agents except h,
   conditioned on h's goal g_h; it will often not depend on g_h, but it may, for the analysis of
   adversarial situations. π_H is a joint policy that is not conditioned on a goal. Whether either
   coincides with some average over goals is irrelevant for the analysis.
5. **Products** (3 December 2026). Products are taken only of models with the same time horizon; the
   product is a partial operation (applied in the trial files, commits `b58b399` to `520b97e`).
6. **"Instance"** (3 December 2026). A specific model is not called an instance (applied: plan
   Section 4.7, entry "Model, example, class of models"; commits `010964c` and `fb45020`).
7. **The request** (3 December 2026). Go through the whole plan again and sort what belongs where:
   discounting is a feature of a metric (of power, of utility or of another quantity) and has no
   business in a world model. Where unsure, ask clear questions.

Added after the review:

8. **Shared goals** (4 December 2026). Goal sets and goal-conditioned policies are not specific to
   the library `Power`. They are shared with `CIRL` and `Steerability`, and later with
   `Responsibility` as well, so that one can study who is responsible for a goal being reached or
   missed. Each library then uses special kinds of goals: state-set goals, trajectory goals,
   prevention goals, or goals of the type of a utility function (Section 5.1).
9. **Per robot** (4 December 2026; to be read "per modeller", see ruling 25: the analyst too
   holds a hierarchy of models). Nothing here is one model that all agents have in common.
   Every robot can have a different hierarchy of models of the world, and can use a different
   goal set, a different set of relevant humans, a different belief about human behaviour, and so
   on. All of these are per robot. They are stored as attributes of the robot's state in the
   analyst's finest-level models, which for us represent reality in all relevant detail.
   - The word "shared" in ruling 8 and in this note is about the code only: the types of goal
     sets and of joint policies live in a module common to the libraries `Power`, `CIRL`,
     `Steerability` and later `Responsibility`. It does not mean one model common to all agents.
   - Class 2 of Section 2 is therefore the modeller's model of the humans. The modeller is a
     robot, or the analyst when the analyst evaluates a metric.
   - The plan says the same of the world models, provisionally under decision 14: each AI player
     has its own hierarchical model, stored in its state as a model code with a meaning map
     (Section 5.10, "The AI players' own models"; Section 5.11, extension point A).
10. **Decision procedures, and metrics on a hierarchy** (4 December 2026). Each robot may use a
    different decision procedure to determine its policy, using one or another combination of
    metrics. Some metrics may use the full hierarchy of models of the robot and not only a single
    level of it. The user's example: a hierarchy of two levels, one long-term and of wide scope,
    one short-term and restricted to what can happen until the next change of the high-level
    state; the robot may then use a power metric that takes both levels into account in some way.
    - This review's reading, to be corrected if wrong: the metrics that a robot uses, and hence
      their parameters (the exponents, ω, γ), are per robot as well. Design principle 8 of the
      plan already has decision rules as plug-ins (plan 1090).
    - A metric is in general a function of one modeller's model, which may be a whole hierarchy
      of world models with the modeller's goal sets, relevant humans and belief about behaviour.
      A metric that reads one level is the special case. It is the only case that the
      specification (`model-design.md`) and the present axiomatics cover (task 2.1, the Round
      domain, the axioms of the paper).
    - The example is a local refinement beneath one coarse step. The plan's present hierarchy
      (global levels, total state maps) says of itself that it does not express local sub-models
      (plan Section 5.9, "Open (question C22; register HX-1)"). The example is evidence for that
      open question; nothing is decided by this note. (Ruling 11 has since settled the
      direction.)
11. **Models of partial scope** (4 December 2026). Several models that overlap only in parts of
    reality must be natively possible, as is always the case when the real world is modelled. In
    practice a robot has an almost global but coarse model, and beside it further levels that
    are ever finer and ever narrower in scope and that are updated frequently, similarly to
    what the nested-model drafts describe (register lit-namdp).
    - This overtakes the working default of question C22, flat models with ambiguity moves and a
      refinement relation until Stage 6 (plan Section 5.9, closing paragraph; Section 5.8, macro
      view; task 6.1). Local refinement beneath a part of a coarser model must be native: option
      (a) of the plan, which is option (1) of `questions.md`, or something more general. The
      plan's hierarchy (items 1 to 3 of its Section 5.9: global levels, total state maps) does
      not meet the ruling. It is to be designed anew at Stage 6 with this requirement; nothing
      of it is designed by this note.
    - This review's reading, to be corrected if wrong. (i) Even the coarsest model is only
      "almost global", so no model is assumed to be total. (ii) Nesting as in the nested-model
      drafts is the main case, but "several models overlapping only in parts" also covers two
      models neither of which contains the other; this general reading is taken. (iii) "Updated
      frequently" means that a robot's hierarchy is a value in the robot's state, which changes
      along a trajectory of the analyst's model, and not a fixed index of types.
    - What the ruling asks of the single-level design is checked in `model-design.md`, Section
      6.4. One correction of this note follows: the values at terminal states are an argument
      of a single-level formula and not a parameter of a metric (Section 2, classes 3 and 4).

12. **Answers on the specification** (4 December 2026; the five points put to the user with
    `model-design.md`).
    - *Ψ* need not sum to one and in general does not; the counting measure is an example. Ψ is
      a finite measure, as the specification has it (its Section 2.2).
    - *What a joint policy may read*: "the product of all the information states". This
      review's reading, to be corrected if wrong: the information states of the agents whose
      joint policy it is, that is of the non-robot agents, and nothing else of the state. In
      the specification this is a named hypothesis (its Section 4.3, the third named
      property). After this answer it is part of what a joint policy is: a law, or a matter of
      its type.
    - *The relevant humans* are a field of the modeller's record, a function of the state, and
      in addition an argument of the metrics that aggregate over humans: agreed.
    - *The 35 axioms* are stated first for models without exits: yes.
    - *The Round domain*: every goal has the volume 1: yes.
13. **What a model of a robot is, seen from the analyst's side** (4 December 2026; put to the
    user as this review's picture and confirmed: "yours is the right picture"). Every model
    that a robot holds is described by two independent things.
    - *Which part of reality it covers*: from which situations it starts and at which it stops
      (its exits). The part may be a region, a stretch of time, or what happens while the
      robot does a certain thing.
    - *How coarsely it describes that part*: which real states it lumps together, which agents
      it lumps into groups or leaves to chance, which small events it skips.

    A coarse global model has a wide part and a coarse description; a fine local one has a
    narrow part and a fine description. Two models overlap where their parts intersect, and
    neither need contain the other. In short: a model of partial scope is a summary of a part
    of reality.
14. **Nothing is built before the basis is right** (4 December 2026). The user on the
    specification: "this is the very basis of everything, so we must get it right before doing
    anything else." The batch is not started. The specification is under three independent
    checks (its mathematics by a second route; its Lean against today's code; its conformance
    with these rulings, the papers and the plan), and what a family of overlapping models of
    partial scope is and means is to be worked out on paper before the single-level types are
    fixed: Section 6.4 of the specification argues only that nothing stands in the way.

15. **How two descriptions of one part of reality relate** (4 December 2026; the user's "yes"
    to this review's proposal). Suppose that a fine model of a robot covers a part of what a
    coarse model of the same robot also covers. Reality is not available to the robot, only
    its models. The types put no constraint on the two descriptions: they are separate beliefs
    and may disagree, and a metric that reads both says which one it uses where. Two named
    special cases:
    - *consistent*: the coarse description of that part is exactly the summary of the fine one;
    - *contained*: the coarse description is a set of possibilities, and the summary of the
      fine model lies in it, so that refinement only narrows (the nested-model drafts).

    This is in line with the treatment of correlation (answer to question 3 of Section 7).
    This review's reading, to be corrected if wrong: the same holds of everything else that two
    models of one robot both have, that is Ψ, the goal sets with their volumes, the relevant
    humans and the joint policies. "Volumes add up when goals are merged" (`model-design.md`,
    Section 3.5) is then the named property of consistency for goal sets across two models,
    and not a law.

16. **The numbers for a model's blind spots are not in the model** (4 December 2026; put to
    the user as this review's reading and confirmed: "yes, that's a good solution"). A coarse
    model leaves things out: what happens beyond its exits, what happens inside the steps that
    it skips, and what happens inside a player that stands for several people. A power metric
    needs numbers there; for a group, for instance, the power of each member, since power is
    aggregated over individuals (plan Section 5.1, "Players need not be individuals": the
    "powerlessness mass" of a group).
    - The plan stores such numbers with each level, as "annotations per metric" (plan Section
      5.9, item 2; Section 5.1; Section 5.4, "What a coarse step must record"; Section 5.8,
      macro view). That is the mistake of the discount weights again: the numbers depend on a
      metric's parameters (ξ, ζ, ω), so they are not part of a world model.
    - They are inputs of the metric's formula at the model's blind spots, of the same kind as
      the values at exits (ruling 11; `model-design.md`, Section 6.4, point (b)).
    - Where the robot has a finer model of the blind spot, the metric computes them from it.
    - Where it has none, they are the robot's own estimate, possibly only a bracket, a lower
      and an upper value.
    - They are held in the robot's state next to the metric that it uses, and not inside any
      model.

    To be applied with the batch: the plan passages named above, requirement R2 ("hierarchy
    with weights") and task 6.6 are reworded; nothing of them is changed by this note.

17. **Other robots** (4 December 2026; the user's answer to the question how the other robots
    behave in a robot's own model): "a robot models other robots the same ways it models
    humans. it might not even be sure which agents are humans and which are robots."
    - This review's reading, to be corrected if wrong. In a robot's own model the line that
      matters for behaviour runs between the robot itself and all other agents. Only its own
      policy is open, that is an argument of its metrics. The behaviour of every other agent,
      human or robot, is believed: the joint policy conditioned on a goal of h, and the joint
      policy that is not conditioned, are joint policies of *all agents other than the
      modeller's own*. For a robot's own model this replaces "all non-robot agents" in ruling
      4 and in the answers to questions 3 and 4 of Section 7.
    - Hence the modeller's record does not separate open from believed behaviour by "who is
      an AI player". It says which movers are the modeller's own. For the analyst, the open
      movers are those whose policies the analyst varies (decision 13); in the Round domain
      this is the one robot, as before.
    - Whether an agent is a human, and so whether its power counts, is something a robot may
      be unsure of. Reading: it is then a feature of the states, so that the relevant humans,
      a function of the state (ruling 12), cover it together with the robot's belief about
      the present state. That belief has no place in `model-design.md` yet (a finding of the
      independent checks).

18. **Behaviour inside a coarse world model** (4 December 2026; put to the user as this
    review's reading and confirmed: "yes, your reading is correct. however, the uncertainty
    about the finer-scale behavior might be represented as ambiguity").
    - A coarse model cannot avoid containing assumed behaviour: that of agents which it leaves
      to chance, and whatever agents do inside the steps that it skips. So "no behaviour in the
      world model" (rulings 4 and 7) means: none at the model's own decision points.
    - What the model does not resolve is folded into its chance laws and its durations, or,
      where no probabilities are believed, into *ambiguity*: a set of possibilities, the moves
      of the ambiguity agent. This is in line with the special case "contained" of ruling 15
      and with the brackets of ruling 16.
    - If a human h is a player of the coarse model, and what h does inside a skipped stretch
      depends on the goal of h, then that dependence must appear as a coarse action of h.
      Otherwise the coarse world model would differ from goal to goal. If h is left to chance,
      the power of h cannot be computed in that model and enters as an input at a blind spot
      (ruling 16).
    - The user on actions in a discrete model (the same day): "in a discrete model, an action
      represents a partial behavior strategy on the continuous level. at the discrete time
      point, two players can select actions that represent fine strategies that take into
      account the information arriving on the fine level during the coarse step." So
      "simultaneous" in a discrete model is about the selection of coarse actions only; what
      the players learn and do during the step is inside the actions and the landing.

19. **Goals that are sequences of targets: behaviour is given per target** (4 December 2026;
    put to the user and confirmed: "yes. of course, we should admit that this is a very
    convenient but not perfectly realistic assumption, but it is justified by the extreme
    simplification it allows").
    - For a goal (A₁, …, Aₙ) of the human h, the modeller's belief is one joint behaviour for
      each target A: how the agents behave while the next target of h is A. The behaviour for
      the whole sequence follows from it: steer at A₁ until it is reached, then at A₂, and so
      on. There is no separate belief for each whole sequence.
    - On the way to A₁ the behaviour of h does not depend on the later targets. The count
      V = Σₙ Kⁿ 1 is built in this way. It is an assumption, to be named and admitted as such
      wherever it is used: convenient, not perfectly realistic, and justified by the
      simplification that it allows.
    - The believed behaviour of the other agents may depend on the current target of h, as
      with the policy of the others conditioned on the goal of h (ruling 4).
    - This corrects the sorting of Section 3: the aiming map is part of the modeller's belief
      about behaviour (class 2), and not an argument of a metric.

20. **Time: the duration belongs to the whole step, and real time is common to all models**
    (4 December 2026; put to the user and confirmed: "right on both accounts"). The sentences
    below on a model's time unit are superseded by ruling 38: there is no time unit.
    - In a coarse model an action is a partial strategy that runs for a while. How long a step
      takes may therefore depend on the action that is chosen and on where the step ends, and
      not only on which event comes next. The law of the duration is attached to the whole
      step: start state, event, action, end state. The finest model is the special case in
      which the action takes no time and the duration depends on the state and the event only.
    - Real time is common to all models. Each model says how long its time unit is in real
      time. A metric has one discount rate ω per real time, which serves all models of a
      robot; the factor for one time unit of the model i is γᵢ = e^(−ω uᵢ) and is not a
      separate choice. A metric is not free to discount differently in different models of
      one robot.

21. **Goals of the utility kind in the common type** (4 December 2026; put to the user and
    confirmed: "yes"). All kinds of goals have one type, common to `Power`, `Steerability`,
    `CIRL` and later `Responsibility` (ruling 8).
    - Common to all kinds: a collection of goals for each human, what each goal means, and the
      believed joint behaviour given the goal (for sequence goals, given the next target;
      ruling 19).
    - Only the lumpy kinds, state-set and trajectory goals, carry a volume in addition.
    - Goals of the utility kind carry no volume. The prior over them is a probability and
      belongs to `CIRL`, not to the collection of goals.
    - A human's own discounting in an assistance game is part of the utility goal itself. It
      is neither a parameter of a metric nor part of the world model. This is how the
      exception named in ruling 2 is to be read.

22. **The candidate metrics, and the link to the paper** (4 December 2026). The user: "the
    candidate metrics i want are the ones given by the pasted equations 1-5, just with
    'π_h(g_h), π_{−h}' replaced by π_H(g_h) according to what we agreed earlier. the
    aggregation step (eq. 4) uses the completely goal-unconditioned π_H, which we should maybe
    rename to π⁰_H to avoid symbol overload." The equations are (1) to (5) of the EMPO paper
    (plan Section 3.3).
    - **Notation.** π_H(g_h) is the believed joint behaviour given the goal g_h of the human h
      (rulings 4, 12 and 17). π⁰_H is the believed joint behaviour that is not conditioned on
      any goal; it generates the path law in the equations for long-term power and for the
      robot's policy.
    - (i) Axiom (C1) is formalised without its clause that the others' policy "is averaged
      over all possible goals": the capability depends only on the probabilities of
      trajectories under π_r and π_H(g_h).
    - (ii) The paper's policy for a whole profile of goals, π_ℋ(s, g), is not a datum of the
      framework. Averaging it is one named way of obtaining π_H(g_h) and π⁰_H, and no part of
      a definition.
    - (iii) In the paper's equation (1) the others' policy does not depend on g_h. The
      framework allows that dependence (ruling 4), so the paper's setting is the special case
      in which the others do not react to the goal of h.
    - The user on the paper's two sentences that speak of a goal profile and of averaging: "i
      was sloppy in the paper it seems." The equations stand; the two sentences do not bind
      the formalisation.

23. **The belief about the present state** (4 December 2026). The proposal put to the user: a
    world model contains no present state; a robot's belief b about the present state is a
    separate item of the robot's state, one for each model that it holds; a metric stays a
    function of the state; what to do when the robot is unsure of the state is the rule of its
    decision procedure. The user asked how the belief MDP of the theory of partially observed
    decision processes treats "now", and whether the framework can do the same: "i assume it
    does clash and we can't use the belief-mdp style view. then (a) seems to be right." The
    proposal holds. This note's reading of why:
    - **The belief MDP is a derived object.** Its states are the posteriors over the states
      given what the agent has observed; "now" is one of them. A world model together with b
      determines it, so nothing is lost by storing the world model and b.
    - **A world model already holds the robot's later uncertainty**: the robot's information
      is a function of the state, and its policy reads the information. The belief b adds only
      the law of the present state.
    - **As the stored model the belief MDP does not fit.** (i) Goals, Ψ, the relevant humans
      and what each human knows are properties of states of the world, and the recursion for a
      human's capability does not close on the robot's beliefs. (ii) Coarsening lumps states of
      the world; one state of a coarse model is a spread-out belief in a finer one, so "now is
      one state" does not hold at all levels at once. (iii) A model of partial scope does not
      contain the history from which b could be computed, so b comes from outside the model in
      any case. Finiteness is not the obstacle: with finite play only finitely many beliefs
      can be reached from a given start.
    - **Two named properties, no laws.** (i) b lies within one information state of the robot
      (the robot's information is the same at all states that b gives weight to). Where the
      model lets the robot see more than it knows now, averaging over b treats the uncertainty
      as gone after the first step; this is an approximation, and is named as one. (ii) Two
      beliefs of one robot in two of its models are *consistent* where the belief in the
      coarser model is the image of the belief in the finer one (as in ruling 15).
    - **For the candidate metrics no new choice arises**: 2^(−L) is an expectation over paths,
      so its value at b is the mean of 2^(−L(s)) over s drawn from b, which is equation (4)
      with the paths started from b. It is not the mean of L.
    Where a narrower model starts beneath a wider one, and who resolves ambiguity: ruling 24.

24. **Where a narrower model starts, and ambiguity** (4 December 2026).
    - **The entry law belongs to the link.** The question: is the law of where a narrower
      model is entered, given the state and the coarse action of the wider model, a part of
      the link between the two models, next to the exit map, and of neither model? The user:
      "yes."
    - **Ambiguity: no rule is fixed.** The question: a model holds ambiguity only as a set of
      possibilities; is the choice between the worst case, the best case and a bracket the
      rule of the metric or of the decision procedure? The user: "we leave that open, some
      metrics/policies [d]o it differently than others." Reading: a model holds the set and
      nothing more; no common type fixes a rule or a list of rules; each metric and each
      policy states its own when it is defined. Which rule each power metric uses stays open
      by decision.

25. **Whose models, and who sets the yardstick** (4 December 2026). The main session had put
    ruling 9 to the user as "every model is some robot's". The user: "ruling 9 is nonsense
    then. i said earlier that both the analyst and each robot has a hierarchy of models, and
    the analyst's finest one is considered 'reality'. all these models have a weight on states,
    the continuous models have Psi, the discrete ones have a weight vector [...]. whether or
    not they agree in whatever sense is a possible later consistency requirement. p_0 is stored
    where goal sets are stored".
    - **Ruling 9 is to be read "per modeller".** The analyst and each robot each hold a
      hierarchy of models. The analyst's finest model is taken as reality. A robot's models
      are attributes of the robot's state in that model. The paraphrase "every model is some
      robot's" was wrong.
    - **Every model has its own weight on its states**, the analyst's models and every robot's
      alike: the measure Ψ in a continuous model, a vector of weights in a discrete one.
    - **No agreement between the weights of two models is asked by the types.** That two
      weights agree, in a sense to be named, is a consistency requirement that may be imposed
      later (as in ruling 15).
    - **p₀ is stored with the goal set** (as answered before; Section 7, question 2). The state
      weight w = Ψ/p₀ of the plan is therefore not stored in a world model; it is formed where
      a goal set is given.

26. **The goal-conditioned and the unconditioned behaviour** (5 December 2026). The question:
    must a relation between the family π_H(g_h) and π⁰_H (for instance: when the others do not
    react to the goal of h, their marginal law under π_H(g_h) is their marginal law under π⁰_H)
    be a law that every model satisfies? The user: "no law." Such relations are named
    assumptions, cited by the statements that need them.
27. **Discount rates** (5 December 2026). The user: "discount rates are *not* part of any world
    model. they only enter in specific metrics. in the current candidate metrics from the adt
    paper, the robot has one discount rate for itself, and another one for all humans alike.
    but other candidate metrics might allow different rates for different humans, or even for
    different states. this should stay flexible."
    - This refines ruling 20 (ii): a rate is still a rate per real time, and the factor of a
      duration d is e^(−ωd), but a metric may have a rate for each human, and a rate that
      depends on the state. The paper's candidate has two: ω_r for the robot's sum in equation
      (4), and one ω_h for all humans in equation (1). (Until ruling 38 this point derived the
      factor "of a model" from the rate and "the model's time unit"; there is no time unit.)
    - Reading: the general objects take discounting in a form that allows all of this (a weight
      for each move, computed by the metric from its rate rule and the duration law of the
      move). A record with exactly two rates is a parameter of the paper's
      candidate, not of the general objects. How a rate that depends on the state is read on a
      coarse model against a finer one is a consistency requirement for later (as in ruling 25).
28. **Changing populations** (5 December 2026). The question: inside equation (4), is the list
    of humans counted in P(s_u) the one fixed at s_t, or the relevant humans at each s_u? The
    user: "again, this will be different for different candidate metrics. in the paper, we do
    not consider a changing population, so that candidate's domain is restricted to world models
    with constant population. extensions to domains with varying population should vary in how
    they treat this, ideally governed by axioms, as everything else as well." Three candidates
    named by the user:
    - (A) "always sum over all humans, whether alive or not (dead humans having only one
      action, passing)";
    - (B) "sum over all humans alive at the state the sum is taken";
    - (C) "compute LP(s) from a version of PP(s') computed by summing over all humans alive at
      state s, not s'."
    Reading: the paper's candidate is defined on the domain of models with a constant
    population; who is counted is part of each candidate's definition, not a datum of a model;
    axioms are to tell the three apart.
29. **Truncation as an axiom** (5 December 2026). On the finding that for ρ ≠ 1 the value of L
    at the states behind an exit is not a sufficient boundary value, the user: "should be
    turned into an axiom that requires that upon truncation of the world model, the metric can
    be computed from the truncated world model and suitable continuation values at terminals,
    and then we should show whether this axiom implies rho = 1."
    - Reading, to be confirmed by the user: the axiom is vacuous unless it says what a
      continuation value may be. If any datum is allowed, the law of the rest of play will do;
      even "one real number per terminal", with no further condition, is vacuous, since one real
      number can encode a pair of real numbers. The version proposed: the continuation values
      are the metric's own quantities at the terminal state in the full model (for the paper's
      candidate: the capabilities C_h^g for every human and goal, and 2^(−L)), and the metric
      of the full model equals the metric of the truncated model with these values.
    - Expected result, not yet proved: in a domain rich enough, this axiom holds for the paper's
      candidate exactly when ρ = 1, apart from degenerate cases (ρ = 0, where L is constant;
      γ_r = 0, where L does not look ahead). Sketch: with prefix sum a > 0 and factor c > 0,
      the full value needs E(a + cS)^ρ = a^ρ·E φ(Y) with Y = (cS/a)^ρ and φ(y) = (1 + y^(1/ρ))^ρ,
      while the truncated model sees only E Y. This is a function of E Y for every law of Y only
      if φ is affine, and φ(y) = 1 + y for all y holds only for ρ = 1. With a vector of whole
      moments as the continuation value, every whole number ρ passes, so the axiom's strength
      depends on what it admits.

30. **How a metric uses numbers at a blind spot is not fixed in advance** (5 December 2026).
    The main session had described Version 2.1's input at a skipped step, a pair (c*, K*) that
    the formula of a metric uses in place of the coarse model's own landing law and duration,
    as the form in which such numbers are fed into a metric. The user: "as always, that is not
    anything we specify upfront but let emerge from axioms. you may at most propose several
    axioms and candidates."
    - Ruling 16 says where the numbers at a blind spot come from (a finer model of the same
      modeller, or the modeller's estimate) and that they are not part of the model. Which
      numbers a metric needs there, and how it combines them, is not fixed by the framework.
      It is part of each candidate metric, constrained by axioms; theorems show which forms
      the axioms force.
    - The specification may propose axioms (for instance: computing the metric on a coarse
      model with numbers taken from a finer model of one step gives the same as computing it on
      the model in which the finer one is spliced in; truncation, ruling 29, is the special
      case of a cut at the exits) and candidate forms (the replacement (c*, K*); the factor on
      the coarse landing law; for ρ ≠ 1 a vector of moments), with what each satisfies. The
      common types fix no form.
    - Reading, as a general rule ("as always"): wherever the specification fixes how a metric
      behaves, rather than what a model or a goal set contains, this is a candidate or an
      axiom, and is to be marked as one.

31. **What a continuation value may be; how the specification is reviewed** (5 December 2026).
    The user, to the two proposals: "(a) and (b) as you suggested."
    - (a) In the truncation axiom (ruling 29) and the refinement axiom (ruling 30), the datum
      handed across the boundary consists of the metric's own quantities at the boundary
      states, as they are in the full model. For the paper's candidate: the capabilities
      C_h^g for every human and goal, and 2^(−L). Without such a restriction both axioms are
      vacuous (the datum could be the whole finer model, and even one real number per state
      can encode a pair of numbers). With it, the expected result is that the truncation axiom
      holds for the paper's candidate exactly when ρ = 1, apart from ρ = 0 and γ_r = 0; this is
      to be proved.
    - (b) The user reviews a short summary of the specification (the types, the laws, the
      named properties, the axioms and the candidates, in mathematical notation, three to four
      pages), with `notes/model-design.md` as the reference. Superseded on 6 December 2026 as to
      length and audience: after reading that summary the user asked to "rewrite it completely
      from scratch for someone who has no idea what all this is about. make it very thoroughly
      and systematically"; the summary is now an introduction for newcomers, without a limit of
      pages.

32. **Principles of the project** (6 December 2026). The user: "maybe add a few principles for
    this project, like leaving the framework sufficiently flexible for later extensions, and not
    committing to specific metrics unless absolutely necessary, following an axiomatic approach
    similar to responsibility_theory, going forward carefully, etc. think about it!" The four
    named by the user are ruled (P1, P2, P3, P8 below). The others are the main session's
    proposal, each drawn from earlier rulings, to be confirmed:
    - P1 *Axioms before candidates* (ruled; as in the responsibility library). Desired properties
      are axioms, predicates on abstract objects; candidates are tested against them; the aim is
      theorems on which candidate satisfies which axiom, which axioms force a form, and which are
      incompatible. The user, 6 December 2026: "the axiomatic approach applies not only to
      responsibility, steerability, and power metrics, but also to world model properties, model
      updating rules, decision rules (also for CIRL), and so on." So the objects that axioms
      constrain are metrics of every strand, properties of world models (and of families of
      models), rules for updating models, and decision rules, those of assistance games
      included. Each library keeps its axioms apart from its candidates (for metrics: `Axioms`
      and `Metrics`).
    - P2 *No commitment to a specific metric unless necessary* (ruled; ruling 30). Where the
      framework must say how a metric behaves, it is a candidate or an axiom, marked so; a
      candidate is adopted only when axioms force it or a use cannot proceed without it, with the
      reason recorded.
    - P3 *Flexible for later extensions* (ruled). Types as general as the theory needs; special
      settings (the Round domain, the paper's setting) are named subclasses or assumptions, not
      the definition; a choice that a later extension would have to undo is avoided, and where a
      choice is made the extension point is named.
    - P4 *Generality stops at vacuity* (proposal; rulings 29 to 31). A freedom that would make
      every axiom trivially true is restricted, and the restriction is recorded.
    - P5 *What belongs where* (proposal; rulings 1, 2, 23, 24, 27). The world model says what can
      happen; the modeller's record says how the others behave; the metric says what is valued
      (goals and their aggregation, discounting, who counts); the decision procedure says how to
      act (uncertainty about the present, ambiguity, combining metrics). Normative choices are
      explicit parameters or arguments, never hidden in a model.
    - P6 *Every model is someone's* (proposal; rulings 9, 17, 25). The analyst and each robot
      hold their own models; the analyst's finest model is taken as reality.
    - P7 *No hidden laws* (proposal; rulings 15, 19, 25, 26). Relations between data are named
      properties, assumed by the statements that need them; simplifying assumptions are named,
      with their limits.
    - P8 *Carefully, the basis first* (ruled; ruling 14). Specification before code; independent
      checks by a second route before a specification is relied on; nothing enters the code that
      does not compile; small steps, each recorded, committed and pushed.
    - P9 *Honest status* (proposal). Every statement is labelled ruled, reading, proposal, open,
      proved or checked; a reading is never presented as a ruling.
    - P10 *Faithful to the sources, explicit about departures* (proposal; ruling 22).
    - Confirmed for now (ruling 45, 10 December 2026): P4 to P7, P9 and P10.

33. **No results in the abstract or introduction of the introduction** (6 December 2026). The
    user, on the whitepaper version of `model-design-summary.md`: "you seem to be obsessed with
    those three "results". the have *no business* in the abstract or intro! nobody will be able to
    understand them there or care for them!" The abstract and Section 1 say what the document is
    about and what it does; results are stated only in the sections that develop them. The user,
    next: "the abstract fails to mention steerability, responsibility, and assistance games." So
    the abstract names the strands that the models serve, not only power.
    Plan Section 5.1 ("Design principles") and Section 7.1 ("Principles behind the order of
    work") hold technical principles. Of 5.1, parts of four are overtaken by rulings and are to
    be revised in the batch; the rest of each stands:
    - 1: "one mover per move" and simultaneity as hidden information stand; the default that a
      chance sub-move draws a recommendation for each mover is overtaken by ruling 12 (a joint
      law of the believed players, read from their information states).
    - 3: "discounting lives inside the capabilities" stands, in the sense the user gave on
      6 December 2026: "a candidate capability metric might or might not use some form of
      discounting" (discounting is part of a candidate, not of a model; P2). Overtaken is only
      how: per-rate kernels built from discount weights that are stored with the model (rulings
      1 and 27).
    - 4: the content stands (the believed players' information acts inside their capabilities;
      the modeller's own credence is aggregated outside, as in ruling 23); the words "non-AI
      players" and "AI player" are overtaken by ruling 17 (own movers and believed players).
    - 7: "every model terminates" stands; "continuation values at terminal states are annotations
      like any other" is overtaken by ruling 16 (numbers at blind spots are not part of a model).
    The main session had first said that these four principles are "contradicted" by the
    rulings; that was too strong.

34. **Laws of motion of continuous models** (7 December 2026). The user asked which kinds of
    dynamical laws the continuous models should allow ("finite dimensional systems of ODEs, but
    do we also need SDEs or DAEs or SDAEs or PDEs"), at a level that admits realistic models
    without blocking the Lean work. The main session proposed a design and asked four questions:
    (1) should the core read continuous dynamics only through the pre-event kernel
    κ(x; dτ, de, dy) and an occupation kernel, on standard Borel state spaces, with named
    properties (measurability, time consistency, no accumulation of events); (2) should flows of
    ordinary differential equations with event intensities, guards and jumps
    (piecewise-deterministic Markov processes) be the only class built for now; (3) should
    stochastic differential equations be admitted now as assumed kernels, without a construction,
    or left out until the Lean libraries support them; (4) does any intended application need a
    spatially continuous reality (a partial differential equation), or is a finite-dimensional
    finest model, possibly a fine discretisation, acceptable. The user: "1,2 yes. 3 admit as
    assumed kernels. 4 spatial discretisation is fine, but note all that somewhere". So (1) and
    (2) as asked; (3) a model may posit the two kernels with the named properties without
    constructing them, and a constructor waits for the libraries; (4) partial differential
    equations enter by spatial discretisation, as models of finite dimension. The design is
    recorded in `model-design.md` Section 2.13, with what it changes in the plan (Section 2.4,
    the entry for κ in Section 5.1, tasks 7.1, 7.3 and 7.6); the batch makes those changes. The
    occupation kernel there holds no rate (ruling 1); a metric applies its own.

35. **Aspiration-based rules and active inference are placed** (7 December 2026). The user asked
    what had happened to "the aspiration stuff", whether it is still in the plan and whether it
    is in the summary. The main session's answer: it stands unchanged in the plan (Section 2.2,
    test case 2 of Section 5.11, the caution of Section 5.6, task 2.16, Stage 9, questions C26,
    C27, C29), no ruling touched it, and neither the specification nor its introduction mentions
    it or active inference. It proposed a section of the specification on decision rules with
    memory and a sentence or two in the introduction. The user: "yes, add both". Recorded in
    `model-design.md` Section 7.5 and in Sections 1.2 and 7 of `model-design-summary.md`. The
    ruling asks for the placement only; the content of Section 7.5 is set in the plan or proposed
    there.

36. **Orders of aggregation** (9 December 2026). The user asked whether there are types for all
    the possible levels of aggregation of power, "also the alternative ones where we first
    aggregate individual power along time and uncertainty and only then across humans? the
    latter might be useful if we want to distinguish between a human trading their own future
    power for present power vs trading a future cohort's power for the present cohort's power."
    The main session's answer: no; the twelve objects follow the paper's order (goals, humans at
    each state, time, trajectories); the final aggregate of the other orders has the type of
    `LPObject`, but the levels per human are missing, and the paper's order cannot tell the two
    trades apart (its long-term power reads a trajectory only through aggregate power, which is
    symmetric in the humans). On the proposal to add the objects per human and name the other
    orders, the user: "yes, add both, with a short motivation citing the corresponding literature
    in welfare theory that discusses these two alternative aggregation orders". Recorded in
    `model-design.md` Section 6.7 (with the literature) and Section 8.1 (four objects per human,
    compiled), and in Section 8 of `model-design-summary.md`. The user also asked whether the
    alternative order "might also be easier to make consistent under refinements of the time
    step"; Section 6.7 answers, as a derivation done once: it is more modular (summaries per
    human), not more consistent (both need the sum over time weighted by real time).
37. **The implementation starts** (9 December 2026). The user: "we have 4 hours left until the
    reset, and we should use those tokens well and fast. [...] would like to ask to start with
    the implementation, parallelizing effectively, but very carefully so that we don't lock in
    things we might later regret. go ahead!" This lifts the hold of ruling 14 on the batch of
    `model-design.md` Section 10: the batch starts before the user has answered the questions of
    Section 11.3 of that note. What those questions, the readings and the proposals leave open
    stays open in the code: an argument, a hypothesis or a named property, never a silent
    choice; a choice that compiling forces is listed for the user.

38. **No time units; durations are non-negative real numbers** (10 December 2026). The user, on
    reading the introduction: "you say durations are whole multiples of a unit, but that
    contradicts that time is continuous. can we fix that? when did you introduce the idea of a
    time unit and why? i don't think i requested or sanctioned that." And: "if we want to enable
    some events being triggered by some dynamic variable crossing a threshold, then that can
    happen at any real time, not only at multiples of some unit. you should never introduce
    things on your own that directly contradict something i said (like time being continuous)."
    The ruling: "scrap all talk of time units. the whole project measures time in a single
    universal time unit. durations are arbitrary non-negative (or positive?) numbers (generally
    real unless you see a use for more general ordered fields for time values)."
    - Recorded: time is one real variable, measured on a single scale for the whole project; no
      model states a unit of its own; a duration is a non-negative real number; a fixed duration
      is not a whole number of anything.
    - The main session's answers to the two questions in the ruling (the user: "ok.
      acceptable."): non-negative and not positive, because the sub-moves inside one event take
      no time (a positive duration can be asked of whole events, as a named property, where a
      statement needs it); and real numbers suffice for time: the general ordered field of the
      library is needed for values (probabilities, powers, discount factors), so that examples
      can be checked exactly over the rational numbers, and not for time.
    - Where the time unit came from. The plan has real holding times (the kernel κ(x; dτ, de, dy)
      and the discount E e^(−ωτ)) and no unit. The main session introduced "each model says how
      long its time unit is" on 4 December 2026 and put it to the user inside the question that
      became ruling 20, under the heading "Real time is common to all models"; the user answered
      "right on both accounts". The restriction of fixed durations to whole numbers of the unit
      (`model-design.md` Section 2.3, `WaitLaw.units`) was added the same day. It was never
      asked in the chat: it stood in that note's list of choices for the user (Section 11.1,
      item 9) as "recommended", and was not answered; the introduction then presented it as
      decided, and step 2 of the batch implemented it. The reason was computation: a general
      ordered field has no exponential function, and γ^j is available in it where e^(−ωd) is
      not. A convenience of computation became a
      restriction on what a model can say; it should have been put to the user as its own
      question.
    - What this supersedes: in ruling 20, the sentences "Each model says how long its time unit
      is in real time" and "the factor for one time unit of the model i is γᵢ = e^(−ω uᵢ)". What
      stays of ruling 20: the duration belongs to the whole step; real time is common to all
      models; a metric has one discount rate ω, which serves all models of a robot. The factor
      of a move with the duration D is E e^(−ωD).
    - Revised on 10 December 2026: the introduction (Definitions 4.6 and 7.2);
      `model-design.md` (its header lists the sections); `SafeAgents/Core/Wait.lean`, the toy
      example and the Round domain. Still to revise: the drafts of the batch (steps 4 to 8) and
      the plan passages of batch step 1.
    - How an exact computation over a field without an exponential function is given the
      factors of its moves is a technical choice. The revision proposes: a duration is a number
      of the model's field; a metric's weight takes, beside the rate ω, a *factor function* χ,
      where χ d stands for e^(−ωd); over the real numbers χ is defined by ω, and elsewhere it
      is supplied (`model-design.md` Section 2.7, and items 9 and 10 of its Section 11.1). It
      is not decided.
    - The user also asked why the rank is a natural number and whether it is a technical trick.
      The main session's answer: yes. The rank counts moves, not time; it is the plan's device
      (decision 11, 2 December 2026) for "every play ends", which allows definitions backwards
      from the end; a natural number, because it bounds the number of moves that can still
      follow. What is required is only that no play is infinite. Definition 4.7 of the
      introduction now says so.
39. **The product of two models is formed along a matching of the movers** (10 December 2026).
    The batch found that the Round domain as a predicate is not closed under the product of two
    models as the library defines it (`model-design.md`, Section 11.1, item 21): the product of
    two signatures has pairs of movers, and a pair that mixes the roles, such as a human of one
    component with the robot of the other, breaks the clause that nobody but the owner of a
    sub-move learns from it. The main session put three repairs to the user: (a) ask the clause
    of the robot and the listed humans only; (b) form the product along a matching of the
    movers; (c) leave both, and state the axioms about products on the Round domain as a type.
    It recommended (b). The user: "1b."
    - Recorded: the product of two models has the movers of the first component; the robot is
      matched with the robot, and the humans with the humans in their listed order, as axiom
      (I7) pairs them. No player of the product is a pair that mixes the roles.
    - What follows: `GameSig.prod` and what is built on it change (the product of event game
      forms, of joint policies, of records and of world models, and the statement
      `IsRound.prod`). The specification is revised first (its Sections 8.3 and 8.4; plan rule
      35), then `Trial/Power/Operations.lean`.
    - Applied (10 December 2026): Sections 8.3 and 8.4 of the specification are revised, and
      `Trial/Power/Operations.lean` has the product in this form. Proved in the library: the
      clause holds for the product along a matching (`IsRound.prod_hidden`), and the product of
      two members of the Round domain as a predicate is a member (`IsRound.prod`). The
      hypothesis `NoOwnRecord` is gone. The hypotheses of `IsRound.prod`: the matching sends the
      robot to the robot and the listed humans to the listed humans in order, and the owners
      of simultaneous draws are matched. For the movers of the kind chance the last is a
      hypothesis of its own, because the predicate admits several of them
      (`model-design.md`, Section 8.4).
    - Read by the main session, to be corrected if wrong: the ruling names the robot and the
      humans; the movers of the kind chance are matched as well (`model-design.md`, Section
      11.2).
    - Not affected: the product on the Round domain as a type (`RoundModel.prod`), where the
      humans of both components have the same indices already.
40. **`GoalSpec`, `GoalPolicy`, `AimPolicy` and the core's `capability` stay in the main library for
    now** (10 December 2026). Since step 8 of the batch nothing outside their own file
    (`SafeAgents/Metrics/Goals.lean`; since task 2.18 `SafeAgents/Models/Goals.lean`, with
    `capability` in `SafeAgents/Power/Metrics.lean`) uses them: a goal family and a goal set replace
    `GoalSpec`, the believed behaviour is a field of the modeller's record, and the capability of a
    goal is read from the record. The main session asked whether they leave the main library now, or
    stay until the trial layer is moved into it (plan task 2.18), and gave "stay" as the working
    default. The user: "2 keep."
    - Recorded: they stay where they are until task 2.18, which splits that file. Nothing new
      is built on them.
41. **ρ = 1 for the candidates that are to satisfy the truncation axiom** (10 December 2026).
    Question 1 of Section 11.3 of `model-design.md`, put to the user with its explanation: the
    paper's long-term power is L = −log₂ V with V = E[S^ρ], where S is the discounted
    powerlessness added up along a trajectory. For ρ = 1, V(x) = 2^(−ηP(x)) + γ_r E[V(x′)], so
    the value before a cut follows from V at the cut. For other ρ it needs the law of S beyond
    the cut and not only E[S^ρ] (example for ρ = 2 and γ_r = 1: S′ = 3 for sure, or S′ = 2 with
    probability 7/12 and 4 with probability 5/12; both have E[S′²] = 9, and E[(1 + S′)²] is 16
    and 47/3). The options: (a) the candidates that are to satisfy the truncation axiom have
    ρ = 1, and ρ ≠ 1 stays in the list as a candidate known to fail it; (b) ρ ≠ 1 is kept on a
    par by handing over more at a cut (for a whole number ρ ≥ 2 the moments E[S′^k], k = 1, …,
    ρ); (c) something else, for example not asking the axiom of long-term power. Recommended:
    (a). The user: "a."
    - Recorded: the truncation axiom keeps its datum, the metric's own quantities (rulings 29
      and 31). Of the paper's candidates, those that are to satisfy it have ρ = 1; the
      degenerate cases ρ = 0 and γ_r = 0 satisfy it too. Candidates with ρ ≠ 1 stay in the
      verdict matrix as candidates that are known to fail the axiom for long-term power.
    - The cost, as put to the user: those candidates have no aversion to uncertainty across
      trajectories; η and ξ are untouched.
    - Not decided by this: no formula is adopted as a metric (plan decision 16). Option (b) was
      not taken: the moments stay a proposal on paper for candidates with ρ ≠ 1
      (`model-design.md`, Section 7.2, candidate (iii)), and they are not a datum of the axiom.
      Whether the refinement axiom is asked was not part of the question.
    - Status of the result behind it: that in the paper's ranges (ρ > 0, 0 < γ_r < 1) the
      paper's long-term power satisfies the truncation axiom exactly when ρ = 1 is proved on
      paper and checked by computation (`model-design.md`, Section 8.7), and not yet in Lean.
42. **Who is counted: the choice of axioms is deferred; the datum at a cut is taken for the set
    of humans of the evaluation** (10 December 2026). Question 2 of Section 11.3 of
    `model-design.md`, put to the user with the three candidates of ruling 28 and the table of
    the four proposed axioms (Section 6.6 there): (i) a human alive at no state changes nothing;
    (ii) a death does not raise L before it; (iii) L(s) does not depend on humans not alive at
    s; (iv) truncation, with ρ = 1. The table said that candidate (C) fails (iv) where someone
    is born or dies between the state and the cut. The user: "decide later. note that in order for
    (C) to fulfill (iv), we only need that the values at the cut represent the continuation values
    computed from an arbitrary H. this is still one value per state (if rho=1). this should be
    allowed by the framework. these values at the cut then of course need to be reestimated whenever
    someone dies or gets born. also note somewhere that unborn people's welfare can still be taken
    into account indirectly via the goals and choices of those alive."
    - Recorded: which of the four axioms are required is decided later, once the table is
      complete. All four stay proposals. (Withdrawn by ruling 46: no axiom is required.)
    - Recorded: the datum of the truncation axiom is the continuation value for the arguments
      of the evaluation, among them the set H of the humans whose power counts. The framework
      must allow this. Write L^H for long-term power computed with the same set H at every
      state, and V^H = 2^(−L^H); candidate (C) is L(s) = L^{H(s)}(s), with H(s) the humans
      alive at s. The axiom is asked of the family H ↦ L^H, and the datum at a cut state c is
      V^H(c) for the H of the evaluation, not the value V^{H(c)}(c) that (C) assigns when it
      evaluates at c. For ρ = 1 it is one value of V for each cut state.
    - What follows (derived once by the main session, 10 December 2026): with this datum, (C)
      satisfies (iv) for ρ = 1, because for a fixed H the recursion
      V^H(x) = 2^(−ηP^H(x)) + γ_r E V^H(x′) reads only the next states. The table entry is
      corrected. Of the four proposed axioms, (C) then fails none that has been examined; (ii)
      is not examined for it.
    - Recorded: the values at a cut have to be estimated anew whenever someone dies or is
      born, because the set of the evaluation changes then.
    - Recorded, and noted where axiom (iii) and candidate (C) are described: the welfare of
      people who are not yet born can still be taken into account indirectly, through the
      goals and the choices of those alive.
    - Open, to complete the table: the capability of a human who is not alive; it decides the
      entries of (ii) for (A) and (C). Noted and not examined: the robot's rule (5) under (C).
      If the robot's later choices are made with the set alive at the later state, the values
      before a cut depend on the values at the cut for every set that can occur before it.
43. **A player's information state records its own action within a round** (10 December 2026).
    Question 3 of Section 11.3 of `model-design.md`, put to the user with its explanation: by
    ruling 12 the believed behaviour of several humans who choose in the same round is one
    joint law, which may be correlated; the core has one mover per move, so a round is written
    as hidden sub-moves, and a correlated law needs a later draw to depend on an earlier one,
    while a joint policy reads information states only. The options: (a) the record: after
    choosing, each player's information state records its own action for the rest of the
    round; nobody else's information contains it, the player's own choice never reads it, and
    only the joint law reads it, for the later draws; (b) a group mover that draws the joint
    action of the round in one move, with either the members no longer players, their power
    then an input, or a new kind of mover in the core. Recommended: (a). The user: "a."
    - Recorded: (a). This is what the library has since step 7 of the batch
      (`RoundState.info`, `Trial/Power/Round.lean`); it was a choice of the specification
      (Section 11.1, item 16) and is now a ruling.
    - The cost, as put to the user: an information state then holds an entry that is
      bookkeeping and not knowledge; and it is what made the product of models fail on the
      Round domain as a predicate, which ruling 39 repairs.
    - Status, as put to the user: for the example "both go or both stay" the library proves
      that the game written with records gives back the joint law; the general statement is
      checked by computation on random laws and stands in the library without proof.
44. **The axioms that fail as printed: weaker forms now, the full forms as limit theorems
    later** (10 December 2026). After the private report on three failures of the paper's
    axioms (composition additivity (I7) and (P8); the one-shot composition axioms (T8) and
    (L5); the delay axioms (I6) and (P5)), the user: "find out which plausible weaker forms of
    I7, P8, T8 enforce the paper's formulas or pin down other formulas uniquely. similarly for
    the other failures. if necessary, focus on trajectory goals for now. and plan to later
    prove theorems about when the full versions hold in the limit of gamma_h-->1 under special
    conditions, like under same-length trajectory goals or presistent goals."
    - Recorded: for each axiom that fails, the plausible weaker forms are listed, and for each
      form it is settled (a) whether the paper's formulas satisfy it and (b) whether, with the
      remaining axioms, it singles out the paper's formula or another formula. Where goals as
      sets of states are intractable, the question is settled for trajectory goals first.
    - Recorded: the plan gets a task with statements to prove later, on when the full forms
      hold in the limit γ_h → 1 under special conditions (trajectory goals of one length;
      persistent goals).
    - Status: done for now (10 December 2026). The private report (it quotes the unpublished
      paper), checked independently and corrected, was sent to the user; the plan has task
      3.11 (the limit theorems); the free parameters of the forms are in
      `normative-parameters.md`, Section 3a.
45. **The proposed principles are confirmed for now** (10 December 2026). Question 4 of
    Section 13 of `model-design-summary.md`: confirm or correct the proposed principles P4
    (generality stops at vacuity), P5 (what belongs where), P6 (every model is someone's), P7
    (no hidden laws), P9 (honest status) and P10 (faithful to the sources). The user: "on 4:
    those principles are good for now."
    - Recorded: all ten principles of ruling 32 now stand, P4 to P7, P9 and P10 "for now":
      they may be revised later like any ruling, and until then they bind as the four ruled
      ones do. Their wording is that of ruling 32 and of Section 3 of the introduction.
    - Nothing changes in the plan or the library: the principles state what the earlier
      rulings they are drawn from already require.
46. **Goals do not end at death; a dead human does not choose; no axiom is required** (10
    December 2026). Put to the user after the table of births and deaths was completed: which of
    the proposed axioms on who is counted are required (rulings 28 and 42), with the bystander
    and the strong form of "no gain from a death". The user: "goals are independent of being
    alive, they can refer to being alive of course, but they can be fulfilled when dead. e.g. i
    want my great great grandchildren to have a good life etc. a dead person has either no
    decision nodes at all, or only one action ("remaining dead") if that is technically
    necessary. we *do not* require axioms, we prove which candidates fulfill which axioms, which
    axioms require which functional forms, and which are incompatible."
    - Recorded: a goal does not depend on whether its holder is alive; it may refer to being
      alive and can be attained after the holder's death. A dead human has no decision nodes,
      or one action, "remaining dead". Recursion (1) runs on unchanged after a death, so the
      capability of a human who is not alive is given by the same formulas (the rule PASS of the
      private catalogue, part AG, Section 4.2). Rules that end goals at death (STOP) or set the
      capabilities to 0 (ZERO) do not fit; the catalogue keeps them only for comparison.
    - Recorded: no axiom is required; the aim is theorems on which candidate satisfies which
      axiom, which axioms force which forms, and which are incompatible (P1). The question of
      ruling 42 is withdrawn; the table is a result. The candidates (A), (B), (C) and the other
      terms for a human who is not alive in the sum (FIX, AVG, OUT) all stay candidates.
    - Derived in catalogue part AG, Section 4.4 (checked independently on 11 December 2026; the
      statements stand): the bystander
      form of "no gain from a death" holds with equality under (A) and (C) and fails under (B)
      for ηρ > 0; the strong form fails under all three.
    - Added by the user the same day: "personally if course i do have an opinion about which
      axioms are more desirable than others, and that leads me in the search for candidates.
      but ultimately society must choose axioms and this theory will then tell us what metrics
      result from those choices."
      Recorded: the user's views on which axioms are more desirable guide the search for
      candidates and are recorded as working views; the choice of axioms is society's, and the
      theory says which metrics result from each choice.
47. **No sequential composition in the composition axioms; independent parallel evolution** (11
    December 2026). The user: "I rule out the sequential composition of models as an operation
    for the composition axioms." A model whose play ends while the world goes on is truncated;
    its terminal states carry the boundary data of rulings 29 to 31, which already account for
    the later future, and attaching a second model there refines that data: the subject of the
    truncation and refinement axioms, not of (I7), (P8), (T8), (L5).
    - Recorded: the weaker forms (I7-Q) and (P8-Q) of the private review of weaker forms are
      removed with every claim resting on them; the serial product of the replaced session's
      notes (the human chooses which component moves, the other is frozen) is rejected, and
      (I7-N) with it. In the user's model nature determines when a human can decide.
    - Recorded: the product that the user's model calls for is the *independent parallel
      evolution*: two models on one continuous time axis, side by side, with a race between
      their decision points. The family of waiting-time laws must be closed under the race of
      composite laws (a task of the plan).
    - To examine (a proposal, not a ruling): the synchronous product as a coarsening of the
      parallel evolution sampled at ticks k·Δ; and which weakenings of (I7) and (P8) with a
      realistic composition pin down functional forms.
48. **A fully general type of duration law; the world time in the state** (11 December 2026).
    The user: "the framework must use a fully general type of duration law. the current world
    time can easily be assumed part of the state since models are acyclic anyway."
    - Recorded: the laws of waiting times are not restricted to a family; the finite family of
      pieces is one instance (exact arithmetic), not the definition. Closure of a family under
      races is no longer a requirement of the framework.
    - Recorded: the current world time may be part of the state; then the age of a pending wait
      is read from the state, and the product needs no separate record of ages.
49. **Task 2.3 takes the embedding of the library's trees** (12 December 2026). The user: "yes,
    add the wrapper".
    - Recorded: the embedding of the responsibility library's trees into event game forms (plan
      Section 5.7) is part of task 2.3, so that the library's worlds are models of the framework
      without being rewritten; the trial reads and builds the library and never edits it.

**The plan contradicted itself.** Section 3.3 lists γ_h and γ_r among "the normative parameters"
(plan 350–351), and design principle 9, the user's decision, says that the event game form carries
no payoffs (plan 1088). Yet choice L4 lets a model store a discount weight for every discount rate
(plan 2724–2727), the type of the game form has a parameter for the rates, and two of its fields
hold a metric's numbers. The motive was computational, in this review's reading of L4: a generic
field has no exponential, so E[e^(−ωτ)] cannot be computed from a stored duration, and the finite
layer stored the result for each rate instead of the duration ("In the finite layer holding times
enter only through the discount weights and the occupation kernels", plan 1230–1231). A convenience
of the computation thus defined the world model. The same confusion produced a discount factor and
an occupation mass as parameters of the Round domain (part (c) of task 2.1; undone in commit
`08953be`) and the goal-averaging measure as "explicit model data" (plan 694).

## 2. The classes

1. **World model**: the event game form. Who the movers are; what the states are; what each mover
   can do and what it observes; what happens next; how long it takes; where a joint step ends; when
   play ends. No payoffs, no discounting, no goals, no weights.
2. **The modeller's model of the humans**, beside a world model of the same modeller. The modeller
   is a robot, or the analyst when the analyst evaluates a metric (ruling 9); there is one such
   model per modeller, not one for all agents. Who is an AI player; for each human the goal set
   and the meaning of each goal; the behaviour that is given and not derived: π_h(g_h), π_{−h}(g_h)
   and π_H, which are the modeller's belief about human behaviour and not facts of the world; the
   goal measure (answer to question 1, 4 December 2026), of which the precision p₀ sets the unit
   for trajectory goals (answer to question 2). The importance measure Ψ belongs to the world
   model (answer to question 2).
3. **Arguments of a metric that no model stores.** The policy of the AI players under which power is
   evaluated (decision 13); the aiming map; the list of the humans whose power a metric counts.
   (Ruling 9 names the set of relevant humans among the things that are per robot. Whether it is
   a part of the modeller's model of the humans, or an argument of a metric that is read from
   it, is a matter for the specification.)
   The values at terminal states (corrected with ruling 11; until then in class 4): an argument
   of every single-level formula. At a state where a model's description ends although reality
   goes on, the value comes from another model of the same robot, or it is only bounded; where
   the world ends, it follows from the metric's rule (`model-design.md`, Section 6.4).
4. **Parameters of a metric.** Discount factors or rates (γ_h, γ_r; ω_h, ω_r) and what is derived
   from them (κ); the exponents ζ, ξ, η, ρ; the importance measure Ψ (this review's reading;
   question 2); scale constants.
5. **Parameters of a decision rule.** β_r; the tie rule.
6. **Preference models** (assistance games only). Utility or reward, and the human's own discount
   factor.

A domain (decision 16) is then a set of pairs of a world model and a modeller's model of the humans.
No number of class 4 belongs to a domain.

After ruling 8 (4 December 2026; this review's reading, Section 5.1): the types of class 2 are
common to all strand libraries, and class 2 is no data "of power" (this is about the code, not
about who holds the model; ruling 9); and class 6 is not a class of its own, because a utility
function is one kind of goal. A preference model is then a goal of that kind, and the human's own
discount factor in an assistance game is part of that goal, not of the world model.

## 3. The sorting

| Item | Belongs to | Today | Change |
|---|---|---|---|
| Movers and their kinds, states, event types and owners, menus, information maps, the law of the next draw, the landing kernel | world model | as it should be | none |
| How long a step takes | world model | not stored; in its place discount weights and occupation kernels per rate (`disc`, `occ`, type parameter `Rate`) | store the duration; remove the three (Section 4) |
| Where an event (a joint step) ends: the waypoint flag | world model (this review's reading, Section 7) | field `wp`; the glossary defines a waypoint first by its role for goals (plan 483) | reword the entry: the flag marks the end of an event; that goals are attained only at waypoints (decision 1) is a rule about goals that reads it; question C6 (register ST-16) stays open |
| Rank | world side: bookkeeping that certifies that play is finite | field `rank`; the glossary entry "Layered model" also uses it as the number of remaining steps (plan 794–796) | none; noted |
| Terminal states; the terminal hazard | world model | as it should be; but "the count at the discount rate ω_h + λ_∂" adds a hazard to a rate (plan 2505, 4212) | restate as a statement about a metric's rule (Section 4) |
| Who is an AI player; goal sets with their meanings; π_h(g_h), π_{−h}(g_h), π_H | the modeller's model of the humans (a robot's, or the analyst's; ruling 9) | one record `PowerData` in the trial, with a probability for averaging over goals | averaging out, the two primitives in; the type of the record is common to all strand libraries (`Models/Goals`), under a name that does not say "power"; a record is one modeller's (Sections 5 and 5.1) |
| Whose power counts | argument or parameter of a metric: "a normative choice, made outside the formal model" (plan 407–408); "a normative input" (plan 4814–4815); per robot (ruling 9) | field `humans` of `PowerData` | the list becomes an argument of the metrics that aggregate over it, or stays a part of the modeller's model of the humans from which it is read (ruling 9; the specification compares the two) |
| The policy of the AI players under which power is evaluated; the aiming map | argument of a metric | as it should be (decision 13); of the aiming map the glossary says it "is neither a new primitive of the model nor only a derived object" (plan 606–607) | none; the class of the aiming map is to be said plainly |
| γ_h, γ_r (ω_h, ω_r), κ; ζ, ξ, η, ρ | parameters of a metric | rates are "listed by the model" (plan 1456; `DECISIONS.md` 145, 153); γ and κ were parameters of the Round domain until commit `08953be` | out of every model and every domain |
| Values at terminal states (continuation values) | an argument of a single-level formula (corrected with ruling 11; before: parameters of a metric) | the code has them as an argument `cont` of each metric (`NAMES.md` 284), which is what ruling 11 needs; the text says "truncated models carry continuation values" (plan 4755–4756) and lists them under `Core/Fin` (plan 3114) | keep the argument; reword "carry" |
| State weight w = Ψ/p₀ | Ψ: world model; p₀: a specification of the goal set (the user, 4 December 2026; Section 7, question 2) | `PowerData.stateWeight`, per human; "Finite models store only the weight" (plan 1636; glossary, plan 685) | after the answer |
| Goal measure: the volume of a goal, with which a metric integrates over goals | the modeller's model of the humans, given with the goal set (the user, 4 December 2026; Section 7, question 1) | `GoalSpec.weight`, a general function into the scalars | after the answer |
| β_r; the tie rule | parameters of a decision rule | as it should be (design principle 8) | none |
| Utility, reward and the human's own discount factor | a goal of the utility-function kind, in the goal data of the common module (ruling 8; Section 5.1) | there since phase 2 of task 2.4 (14 December 2026, trial): `UtilMeaning` holds the reward, the factor, the final value and the discount `disc : D → K`, a weight on laws of waits (ruling 86 (a)); a `UtilFamily` is a `GoalFamily` without a volume; `utilValue` reads the discount from the meaning through `EventGameForm.weight`, and the form has no discount weight (`SafeAgents/CIRL/Utility.lean`; `notes/assistance-games.md`) | none in the code; the plan's text on task 2.4 (plan 3629; Section 5.7, plan 1906) can say that the discount is the goal's |
| Domain | a set of pairs (world model, a modeller's model of the humans); no numbers | trial files and glossary entry are in line since commit `08953be` (plan 862–873) | the rest of the plan text follows; "the models carry no durations" (plan 872–873) is to be corrected (Section 4) |

## 4. Time: the proposed design

Proposed; to be applied in the batch unless the user objects.

**Superseded in one point by ruling 38 (10 December 2026): there is no time unit.** Where the text
below counts a constant wait in a time unit (c = n units, g = γ^n, γ = e^(−ω · unit)), read: a
constant wait has a duration c ≥ 0, any real number, and its factor is g = e^(−ωc). In a generic
field the metric gives, beside its rate ω, a factor function χ, and χ(c) stands in the place of
e^(−ωc) (`model-design.md`, Sections 2.3 and 2.7).

**Corrected on 4 December 2026**, after the user's objection: how long a step takes is determined
by when the next event occurs, and that is determined by an event rate that depends on the
continuous state. A duration is therefore not a primitive of the world model. The event rates are,
together with the evolution of the continuous state; the waiting time and the next event both
follow from them. Three facts about the present code:

- `Rate` in `SafeAgents/Core/Fin.lean` is the type of *discount* rates, the index of the stored
  discount weights. It never held an event rate, and removing it removes discount rates only.
- No Lean file holds an event rate: a search for "intensit" and "hazard" in `SafeAgents/` and
  `Trial/` finds one sentence, in `SafeAgents/Core/Linear.lean`, which says that none is needed.
- The finite game form stores the law of the next event type and pre-event state with the waiting
  time integrated out (`pre`); the only trace of the waiting time was the discount weight. Event
  rates, the continuous state and its flow occur in plan Section 5.1 as examples of the pre-event
  kernel, for the measurable layer, which Stage 7 writes.

What a finite model holds, having no continuous state, was put to the user on 4 December 2026 and
is open:

- (a) Event rates per state: every event type e has a rate λ_e(x) in the state x, constant until
  the next event. Then the next event is of type e with probability λ_e(x)/λ(x), where λ(x) is the
  sum of the rates; the waiting time is exponential with rate λ(x); and a metric with the discount
  rate ω has the factor λ(x)/(λ(x) + ω), a field operation. Two further kinds of step are needed:
  a step of fixed length (the rounds of the EMPO paper) and a step that takes no time (sub-moves).
- (b) For each draw, a description of the law of the waiting time, whatever produced it: the label
  hold(x; e, y) of the bullets below. It covers a continuous model cut into cells, in which the
  rate varies during the wait.

This review first recommended (a) as the finite world model, taking a description of kind (b) for
a summary that belongs beside the model. **Withdrawn** after the user's statement of 4 December
2026: the discrete models *are* meant to be summaries of the finer continuous models, so what they
can say about the duration of a step must be rich enough to fit the true law sufficiently well; a
pure exponential may not suffice; the user asks about finite mixtures of exponentials. So the
choice is (b), with a concrete class of laws in place of an opaque label.

The user's requirement (4 December 2026), in answer to a first proposal of mixtures of sums of
exponential stages: the true continuous model has events governed by a rate and also events that a
state triggers for sure. The family of laws of a discrete model must therefore at least express
D = min(D_1, …, D_k), where each D_i is exponential or constant. The first proposal does not
contain these laws (they have an atom and a bounded support), so it is replaced.

Accepted by the user on 4 December 2026 as the general family, to be specialised later where
necessary ("race with sums and mixtures"):

- **The race.** The minimum of exponentials with rates λ_i is exponential with rate Λ = Σ_i λ_i,
  and the minimum of constants is the smallest, c. So D = min(Exp(Λ), c). Write s = e^(−Λc), the
  probability that the triggered event comes first, and g = e^(−ωc), the factor of a metric with
  the discount rate ω for the fixed time c. Then
  - the triggered event comes with probability s, with the factor g;
  - the event of clock i comes with probability (λ_i/Λ)(1 − s), with the conditional factor
    Λ/(Λ + ω) · (1 − s g)/(1 − s), the same for every i;
  - in total E[e^(−ωD)] = (Λ + ω s g)/(Λ + ω), and the discounted length of the step is
    (1 − s g)/(Λ + ω). Without a constant, s = 0; without a clock, Λ = 0 and s = 1.
- **What exact arithmetic needs.** Given s and g, every formula above is a field operation. s is a
  fact of the world: the model states it, and it is the probability of the triggered draw in the
  law of the next draw (`pre`). g is the metric's: with constants counted in a time unit, c = n
  units, g = γ^n for the factor γ of one unit, which is the γ_h of the EMPO paper for one round.
  A metric thus brings a rate ω for the clocks and a factor γ for the time unit; over the real
  numbers γ = e^(−ω · unit). A model in which s is exactly e^(−Λc) needs a field that contains
  that number, which the rational numbers do not: over them a model with both clocks and constants
  is an approximation, while a model with clocks only or with constants only is exact.
- **The family.** The laws built from races by "one after another" (sums of independent waits) and
  "one or the other" (finite mixtures). Reasons: (i) the wait of a coarse step that summarises
  several fine steps is the sum of the fine waits along the path taken, mixed over the paths, so
  the family is closed under the elimination of states, the framework's own way of making a summary;
  (ii) a rate that changes during the wait is covered by cutting the wait into pieces of constant
  rate, each a race against the end of its piece; (iii) fixed steps (the rounds of the EMPO paper)
  and sums of exponential stages are special cases. Factors multiply along a sum and are averaged
  over a mixture.
- The law of the waiting time is attached to each draw (x; e, y), not to the state, because the
  wait and what happens next are dependent: in a race the triggered draw has the constant, and the
  clock draws have the exponential cut off at the constant.
- A summary with fitted laws is a fit. It no longer depends on the metric, but it is approximate;
  summaries that are exact for one metric stay per metric, as the plan has them (Section 5.4, "What
  a coarse step must record"; Section 5.9).

The bullets below were written for an opaque label hold(x; e, y) with a rule supplied by the
metric. Those that do not depend on the class of laws stand: the fields `disc` and `occ` and the
parameter `Rate` go, and the wording changes. "A rule δ from duration labels to scalars" is
replaced by the formulas above, with ω and γ as the metric's two parameters.

- The event game form records how long a step takes: a label hold(x; e, y) for each draw, in a type
  of duration laws. That type is a type parameter of the game form, in the place of `Rate`. The
  fields `disc` and `occ` and the parameter `Rate` go.
- A metric that discounts takes a rule δ from duration labels to scalars. In discrete time a label
  is a number n of time steps and δ(n) = γ^n. Over the real numbers δ(law) = E[e^(−ωτ)], which is
  the per-event discount of the trajectory-power note (glossary entry "Discount rate", plan
  498–503); the record of L4 already reads the stored weight as this conditional expectation
  (`DECISIONS.md` 145–147). Where a metric integrates over time (LP under the time integral of
  decision 2), a second rule gives the discounted length of a step; for one time step it is the κ =
  (1 − γ_r)/ω_r of plan Section 5.6.
- Why a rule and not a rate: a generic field has no exponential. The rule is a parameter of the
  metric; its laws (values in [0, 1]; the value 1 at the label "no time") are hypotheses of the
  statements that need them.
- `InstantSubmoves` is stated on durations (the label "no time"), not through `disc = 1`
  (`SafeAgents/Core/Fin.lean` 358–362).
- The Round domain: the first move of a round takes one time step, its sub-moves take none. The
  sentences "the models carry no durations" (plan 872–873) and "carries no time data" (plan 3546)
  are then to be corrected: a model of the Round domain carries durations, and it carries no
  discount factor.
- `RoundForm.toGame` loses its arguments `factor` and `mass` (`Trial/Power/Round.lean` 268,
  423–431).
- The product of two game forms no longer takes discount weights and an occupation "from the first
  component", which the trial file calls an arbitrary choice (`Trial/Power/Operations.lean` 69–70,
  472). Expected, and to be checked in the batch: in the Round domain the durations of the two
  components agree move by move, so nothing is left to choose.
- The terminal hazard: "the count with the hazard is the count at the discount rate ω_h + λ_∂" (plan
  2505, 4212; question C25) becomes a statement about a metric's rule, namely that the count with
  the hazard is the count without it under a rule that also discounts for the hazard. In the present
  design it cannot be stated at all, because `Rate` has no arithmetic.
- The agreement of the finite layer with the measurable one (`Core/Agree`, plan 3117; task 7.2, plan
  4199–4200) is stated through the law of the durations, not "via R^ω and O^ω".
- Wording: "the undiscounted pre-event kernel" becomes "the pre-event kernel"; "discount rate 0" as
  a condition of the bridge into GameTheory becomes "without discounting"; the landing kernel is no
  longer called "rate-free".
- Not affected: the definitions that already take no rate (`moveLaw`, `step`, `pathLaw`,
  `pathLawFrom` in `SafeAgents/Core/Fin.lean`) and, by a search for the names only, `Core/Linear`,
  `Core/Eval` and `Core/Dist`. Section 6.3 lists what is affected.

## 5. Behaviour: the user's ruling, with this review's reading

- The modeller's model of the humans has two behaviour primitives of one type, a joint policy of
  all non-robot agents (answers to question 3, 4 December 2026). They are the modeller's belief
  about human behaviour (ruling 9). The primitives: for each human h and each goal g_h of h the
  joint policy conditioned on g_h, of which π_h(g_h) and π_{−h}(g_h) are the two parts; and π_H,
  which is not conditioned. A joint policy may be correlated. Today's `PowerData.pol` holds only
  the part π_h(g_h), as a profile.
- Where they enter, read off the equations of plan Section 3.3 (this review's reading). The
  capability of h for g_h is evaluated under π_h(g_h), π_{−h}(g_h) and the policy of the AI players
  (equation (1), where the paper writes π_{−h} and says "averaged"). Long-term power and the robot's
  action value are evaluated under π_H and the policy of the AI players (equations (4) and (5),
  where the paper writes π_ℋ).
- Removed from the trial files: `avg`, `avg_prob`, `avg_goals`, `Flat.avg_uniform` and
  `AvgReadsInfo` (`Trial/Power/Data.lean` 158, 185–187, 200–201, 208–209), with their uses
  (`Trial/Power/Round.lean` 351, 489; `Trial/Power/Operations.lean` 402–418, 508) and the remark
  that "the humans average over their goals" (`Trial/Power/Objects.lean` 35).
- With them the awkward spot "the goal-averaging measure is indexed by the state" disappears (header
  of `Trial/Power/Data.lean`; L11, plan 2926–2930): a profile reads information states by its type.
- The open point of L11 that encodes joint goal-conditioned policies "by a chance move that draws
  the profile of goals into the state" lapses (plan 2923–2925; core-design question 8,
  `DECISIONS.md` 462–463). Such a move needs a probability law over goals, which contradicts the
  ruling on goal integration and the plan's own sentence that the robot "neither knows nor forms
  beliefs about the humans' actual goals" (plan 319).
- Superseded, to be reworded in the batch: in decision 6 "there is no separate behaviour map" and
  "models without it use the goal average" (plan 2376–2378), with its amendment GO-3 (plan
  2384–2390); the glossary entry "Goal weight and goal-averaging measure" (plan 690–696); Section
  5.5 (plan 1591–1594, 1645–1657); part (ii) and the default of question C1 (`notes/questions.md`
  375–397); tasks 2.1 (a), 3.5 and 3.1 (c) (plan 3524, 3849, 3866–3868); `NAMES.md` 90 and 290. The
  term "goal-averaging" goes.
- Answered by question 3 (4 December 2026): joint policies may be correlated, so the hypothesis of
  the embedding theorem that the paper's joint human policy is a product of per-human policies
  (plan 1691–1695, 2402) falls away.
- Depends on question 1: where the goal measure lives. It is a measure and not a probability either
  way.

### 5.1 The types of goals are common to all strand libraries (ruling 8, 4 December 2026)

"Shared" in this section is about the code: the types live in a module common to the libraries. It
does not mean one model common to all agents; goal sets and policies are per robot (ruling 9).

- What is common, as types: for each human the goal set, with the meaning of each goal, and the
  goal-conditioned policies π_h(g_h) and π_{−h}(g_h), with π_H beside them. No library owns them.
  The strand libraries differ in the kinds of goals they use: `Power` state-set goals and trajectory
  goals; `Steerability` prevention goals; `CIRL` goals of the type of a utility function; later
  `Responsibility`, for the question who is responsible for a goal being reached or missed.
- Where the plan already agrees: the row `Models/Goals` of Section 7.3 holds goal labels, meaning
  maps and the humans' policy models, "shared by the strand libraries" (plan 3134).
- Where the trial and the plan do not agree with the ruling:
  - The trial has these data in a record named `PowerData`, in `Trial/Power/Data.lean`, described as
    "the data that the power metrics read". Name and place say "power". The type of the record
    is to be common to the libraries, and what only power metrics read leaves it: the list of the
    humans counted and, after the answers, the goal measure and the state weight.
  - A meaning has two kinds in the code, a state set and a sequence of waypoint cells (L6;
    `SafeAgents/Models/Goals.lean`). Prevention goals need meanings given by sets of history
    prefixes, since they refer to actions, and these are "not yet in the design" (plan 1533). A
    meaning of the type of a utility function does not exist.
  - Section 5.5 says that undesired outcomes of the responsibility strand "are not human goals"
    (plan 1590). That stays true of the library as it is. The ruling adds that responsibility for a
    goal being reached or missed is to be expressible later with the same types of goals.
  - Section 5.5 presents a goal as the special case of a utility function (plan 1592) and gives
    utility functions a type of labels and a meaning map of their own (plan 1534). Under the ruling
    the order is the reverse: a utility function is one kind of goal. The two views agree on the
    mathematics: the utility of a goal that is reached or missed is the indicator that it is
    reached.
- This review's reading, to be corrected if wrong: state-set, trajectory and prevention goals are
  goals that are reached or missed, and a capability is the probability of reaching one; a goal of
  the utility-function kind has a value in place of that probability. The goal measure is given
  with the goal set (answer to question 1, 4 December 2026), so it is part of the common goal data
  for the kinds of goals that are reached or missed; goals of the utility-function kind carry none.
- Not in the batch: the meanings for prevention goals and for goals of the utility-function kind
  are designed with the trials of the strands that use them (tasks 2.2 and 2.4). The batch moves
  the type of the record out of `Power` and corrects the wording.

## 6. Findings

### 6.1 Plan Sections 3.3, 5.1 to 5.10 and 7.3, read in full

| Plan | Passage | What is in the wrong place |
|---|---|---|
| 930–932 | "The finite layer does not store κ. It stores what the metrics need of it": per discount rate, discount weights and an occupation kernel | a metric's numbers in the world model |
| 983–984 | "holding times enter there only through discounting" | the duration is dropped from the finite world model |
| 994 | well-formedness: "the discount weights lie in [0, 1]" | a law of the world model about a metric's numbers |
| 1066–1068 | design principle 3: discounting lives inside the capabilities; "only R⁰ and the weights are stored" | the first half is right (a metric's matter); the second stores it in the model |
| 1185–1196 | "Per-rate kernels": "it stores only R⁰ and the discount weights d^ω" | the kernels are derived objects of a metric and of the law of the durations; the storage is wrong |
| 1198–1210 | "The undiscounted kernel": "A finite model therefore stores R⁰ and, for every rate ω in use, a discount weight" | as above |
| 1212–1215 | "Rates in use"; "The core allows one rate per human" | rates belong to metrics, not to the core |
| 1230–1232 | "In the finite layer holding times enter only through the discount weights and the occupation kernels" | as above |
| 1245–1246 | terminal states "carry continuation values, one per metric and discount rate" | an argument of a formula described as carried by the model (corrected with ruling 11; before: "a metric's parameter") |
| 1452–1457 | natural ρ ≥ 2: the discount weights at the rates jω_r, "listed by the model" | the model lists a metric's rates |
| 1591–1594, 1645–1657 | the goal average and the goal-averaging measure, "explicit model data" | not a concept (Section 5) |
| 1632–1640 | "Ψ and p₀ are normative inputs, like ζ"; "Finite models store only the weight"; against "the note calls p₀ a feature of the human" | the plan gives p₀ two classes; question 2 |
| 1691–1695 | the embedding theorem under the hypothesis of a product of per-human policies | question 3 |
| 1906 | assistance games: the value "is an expected discounted sum" | the discount is part of the preference model |
| 3114 | `Core/Fin`: "continuation values" | a metric's parameter listed with the core |
| 3117 | `Core/Agree`: "via R^ω and O^ω" | to be stated through the law of the durations |
| 3118 | `Models/Instances` | the word; done, now `Models/Flows` (commit `010964c`) |
| 3136 | `Bridges/GameTheory`: "discount rate 0" | "without discounting" |

Found right in these sections: the exponents and β_r are nowhere stored in a model; "the game form
does not mention goals" (L6); annotations of a coarse model are stated per metric (plan Sections
5.4, 5.8 and 5.9); Ψ, ζ and the other normative inputs are "labels from one common vocabulary" (plan
Section 5.10).

### 6.2 Glossary, decisions register, stages, requirements, Appendix A, registers, Lean core

From a second, read-only pass by a helper; the locations were checked again at commit `520b97e`. "M"
is class 4 of Section 2, "W" class 1.

| No. | Location | Item | Finding |
|---|---|---|---|
| 1 | `SafeAgents/Core/Fin.lean` 94–102 | type parameter `Rate`, fields `disc`, `occ` of `EventGameForm` | M stored in W |
| 2 | `SafeAgents/Core/Fin.lean` 257–260, 273, 1150 | laws `disc_unit`, `occ_nonneg` of `WF`; `wfB` needs an enumeration of `Rate`; `mapK` carries both fields | laws of W about M |
| 3 | `SafeAgents/Core/Fin.lean` 358–362 | `InstantSubmoves`, defined through `disc = 1` | a property of W stated through M |
| 4 | plan 2724–2731 (L4); `DECISIONS.md` 126–131 | the model stores a discount weight for every rate, and an occupation kernel per rate | M stored in W |
| 5 | plan 2693 (L2); `DECISIONS.md` 84; `NAMES.md` 139, 258–259 | `Rate` as a type parameter of the game form | M in the type of W |
| 6 | plan 504–512 (glossary) | "For every discount rate ω in use it stores a discount weight"; the occupation kernel | M stored in W |
| 7 | plan 3384–3399 (task 1.2); 2810–2813 (L7); 5115–5125 (Appendix A) | the same fields and laws, repeated | M stored in W |
| 8 | `DECISIONS.md` 143–153 | "the model must supply `disc` at every rate a metric uses"; "the model must then list these rates itself" | W lists the rates of M |
| 9 | plan 3872 | "the core keeps one rate per human" | M in the core |
| 10 | `SafeAgents/Examples/Toy.lean` 67, 81–84 | the toy model fixes a discount of 9/10 | M in an example of W |
| 11 | `Trial/Power/Round.lean` 268, 423–431; plan 3549–3550 | `toGame F factor mass`: the interpretation takes "the time model of its image" as two arguments | M as arguments of a construction of W |
| 12 | plan 690–696; 2384–2390; `NAMES.md` 90, 290; `notes/questions.md` 375–397 | the goal-averaging measure, "explicit model data", a probability | not a concept; behaviour primitives instead |
| 13 | `Trial/Power/Data.lean` 158, 185–187, 200–201, 208–209; `Round.lean` 351, 489; `Operations.lean` 402–418, 508; `Objects.lean` 35 | `avg`, `avg_prob`, `avg_goals`, `Flat.avg_uniform`, `AvgReadsInfo` | to be removed |
| 14 | plan 2795–2796 (L6); 2926–2930 (L11); 3524; 3849; 3866–3868 | the same concept in results and tasks | to be reworded |
| 15 | plan 2376–2378 (decision 6) | "there is no separate behaviour map"; "models without it use the goal average" | the behaviour of the others is a primitive |
| 16 | plan 679–689; 3525; `NAMES.md` 132; `Trial/Power/Data.lean` 162, 189, 203 | the state weight w = Ψ/p₀: "normative inputs", yet "Finite models store only w" | question 2 |
| 17 | plan 4755–4756 (R11); 495–497; 3114 | continuation values "carried" by truncated models; listed under `Core/Fin` | M; the code already has them as an argument |
| 18 | plan 3628–3629 (task 2.4) | the assistance-game value takes its discount from the game form | the discount belongs to the preference model |
| 19 | plan 2923–2925 (L11); `DECISIONS.md` 462–463, also 215, 434 | joint goal-conditioned policies through a chance move that draws the goal profile into the state | needs a probability over goals (Section 5) |
| 20 | plan 2613–2616, 879–882, 3179 (decision 17); `PowerData` | "the model-like data that metrics read", one record | the record mixes who is who, goals, behaviour and M |

### 6.3 Lean definitions that take the rate through the game form

- `SafeAgents/Core/Fin.lean`: `preAt` (129); `moveLawAt` (483), `stepAt` (495); `Staged.linear`
  (1049), `linConst` (1080), `linKernel` (1084), `linValue` (1090); `mapK` (1150); with their
  lemmas.
- `SafeAgents/Metrics/Goals.lean` (since task 2.18 `SafeAgents/Power/Metrics.lean`): `gacBelow`
  (65), `gac` (70), `gacKernel` (74), `gacStaged` (108), `gacTable` (118); `gacMinOver` (140),
  `gacMaxOver` (145), `gacChoiceTable` (150); `seqKernel` (260), `seqCap` (276), `capability` (322);
  with their lemmas on tables and on changes of scalars.
- `SafeAgents/Bridges/Mathlib.lean`: `stepAtPMF` (172).
- `SafeAgents/Examples/Toy.lean`: the game form (67–84) and every value computed from it.
- `Trial/Power/`: `nextWaypointAt` (`Waypoints.lean` 32); `RoundForm.toGame` and what is stated
  about it; `EventGameForm.syncProd`; `IsRound.prod_nextWaypointAt`, which commit `08953be` states
  at a rate where neither component is discounted.

### 6.4 Wording that presupposes discounting inside the world model

- The landing kernel "does not depend on the discount rate (L4)" (plan 470–471); "rate-free"
  (`NAMES.md` 69; plan 2729, 3389).
- "The undiscounted pre-event kernel" for the plain kernel (plan 490, 494, 506, 516, 1200, 2725,
  2810, 5120, and more; `DECISIONS.md` 126–139, 525–526).
- The entry "Discount rate" stands in glossary Section 4.2, "States, events and time" (plan
  498–503), not in Section 4.4, "Values and metrics".
- "Discount rate 0" as a condition of the bridge into GameTheory (plan 849, 2444, 3057, 3136, 3668)
  and for steerability (plan 4749; requirement R9, which also cites design principle 3).
- `InstantSubmoves` as "a hypothesis of the theorems that compare discounting per move and per
  event" (plan 2844–2845; `DECISIONS.md` 460–461).
- The waypoint flag. The glossary gives both readings in one entry: "A state at which progress
  towards goals is counted" and "saying whether it ends an event" (plan 483–485). How goals are
  attained through the stored flag is decided in core-design question 5 (plan 2798–2800), in `hit`
  (`SafeAgents/Metrics/Goals.lean` 55; since task 2.18 `SafeAgents/Power/Metrics.lean`) and in
  question C25 ("the waypoint flag is data of each move, so the core allows both",
  `notes/questions.md` 757–758).
- No entry calls the waypoint flag, the rank or the terminal hazard a parameter of a metric.

### 6.5 The word "instance" for a specific model or a class of models

**Done** (3 December 2026; commits `010964c`, `fb45020` and the commit of the notes that follows
them). The planned module is `Models/Flows`, with `Models/Diffusions` beside it when task 7.6
reaches diffusions; plan Section 4.7 has the entry "Model, example, class of models"; "the discrete
instance" of the measurable layer reads "the discrete case". In the notes the word was replaced
where it named a specific model: four places of `notes/power-axiomatics.md`, one of
`notes/gametheory.md` (the compilation of the tiny model) and two of
`notes/responsibility_theory.md` (the library's two group-information models). Left as they are:
requirement R3 ("a finite, computable instance" of a definition, the design document's wording) and
"its canonical instance" of the aiming map in task 3.2, which speak of no model; the old module name
`Instances/` in the registers of Stage 0 (`notes/discrepancies.md`, S3-12; `notes/gametheory.md`),
which `notes/README.md` explains; and "used in all instances" in `notes/revealing-goals.md`, whose
meaning was not clear enough to reword. `notes/discrepancies.md` and `notes/materials.md` were read
at every hit and contain no use of the word for a model. The list below is that of the review.

- `plan.md`: 137–138, 879, 2613, 3118, 3181, 3185, 4201, 4220 (`Models/Instances`; "special cases,
  instances and views"; task 7.3). "The discrete instance" of the measurable layer: 3067, 3117,
  4199. Requirement R3, "a finite, computable instance": 4722.
- `HANDOVER.md` 142; `notes/README.md` 21; `notes/power-axiomatics.md` 333, 368, 435, 552;
  `Trial/Power/Round.lean` 514, 544, 546. In `notes/discrepancies.md`, `notes/gametheory.md` and
  `notes/materials.md` the hits were counted, not read (10, 4 and 7 lines with the word in any
  sense).
- The other hits in the plan (42 lines in all) and those in `DECISIONS.md` mean an instance of the
  recursion on the rank or of a Lean type class; they stay.

### 6.6 Other contradictions

- Durations. The glossary has "Holding time" as a term of the model (plan 453), while the entry
  "Domain" says of the Round domain "the models carry no durations" (plan 872–873). In the finite
  layer time exists today only as `disc` and `occ`; once these go, the finite world model has no
  time data at all unless the duration is stored (Section 4).
- The aiming map. Its class is left open: "neither a new primitive of the model nor only a derived
  object" (plan 606–607, 1707). In Section 2 it is an argument of a metric.
- Whose power counts. "A normative choice, made outside the formal model" (plan 407–408), yet
  `PowerData.humans` stores the list beside the form.
- Continuation values. The text says the model carries them; the code has them as an argument of
  each metric (row 17).

### 6.7 Borderline

- The actual goal or utility label as an optional component of the state (decision 6; requirement
  R4; plan Sections 5.1 and 5.5). It puts a goal or a preference into the state of the world. It is
  the user's decision, and a mental state is arguably part of the world; this review proposes no
  change.
- p₀. A fact about the human or a parameter of the metric (question 2); in either case it also gives
  a law on the game form (Assumption A of the trajectory-power note; in the trial
  `EventGameForm.LandingBound`).
- The goal weight `GoalSpec.weight`. As the goal measure it belongs with the goals; the plan
  identifies it, for a target set, with (Ψ(A)/p₀)^(1−ζ) (plan 1653), which contains parameters of a
  metric (question 1).
- Decision 13. A policy model of the AI players "that is a function of the power metrics": behaviour
  that depends on a metric, by design.
- Decision 2 and task 3.1 (d), κ = (1 − γ_r)/ω_r. These quantities of a metric read time between
  events, which only the durations of the world model can supply (Section 4).
- File placement. `Meaning`, `GoalSpec`, `GoalPolicy` and `AimPolicy` stood in
  `SafeAgents/Metrics/Goals.lean` with metrics; task 2.18 split that file, and they stand in
  `SafeAgents/Models/Goals.lean`.

### 6.8 What was read, and what was not

- Read in full by the main session: plan Sections 3.3, 5.1 to 5.10 and 7.3; the fields of
  `EventGameForm` and the record `PowerData` with its laws.
- Read in full by the helper: plan Sections 4, 6, 9.6, 10 and Appendix A; in `DECISIONS.md` the
  entries L2, L4, L6, the core-design questions and the constraint table; in `notes/questions.md`
  the entries B4, C1, C25, E12 and the hits of a search.
- By keyword only: plan Sections 1, 2, 3.1, 3.2, 5.11, 7.1, 7.2, 7.4, 8, 9.1 to 9.5 and 11;
  `NAMES.md`; the rest of `DECISIONS.md`; the other notes; `Core/Linear`, `Core/Eval`, `Core/Dist`,
  `Examples/Lumping` and `Trial/`. No proof was read.
- Sources: of the trajectory-power note only the lines found by a search for its inputs (importance,
  precision, waypoint, discount) were read again; the EMPO paper was not read again for this review.
- The review is therefore a sorting of the data the plan names and a list of the passages found, not
  a proof that no other passage is affected. The batch searches again.

## 7. Open questions to the user

Four questions, in plain words, each with the evidence on either side. The batch of Section 8 waits
for the answers. In `questions.md` they are B9 to B12, in this order.

1. **The goal measure.** Is the measure with which a metric integrates over a human's goals given
   together with the goal set, as part of the description of the human, or is it chosen with the
   metric?
   - For "given with the goal set": the axioms vary the goal set (adding a goal, products), and a
     measure must then be at hand on every goal set; `Models/` is to hold "the model-like data that
     metrics read (goals, …)" (plan 880–881).
   - For "chosen with the metric": in the trajectory-power note the weight of a target set A is
     (Ψ(A)/p₀)^(1−ζ) (plan 1653), which contains the metric's exponent ζ and the importance measure;
     in the EMPO paper it is plain counting (weight 1 for every goal; plan Section 3.3, equation
     (2)); and the user has called the goal set itself a parameter that trajectory goals were
     introduced to remove (question B4).
   - **Answered (the user, 4 December 2026): given with the goal set.** Goals are lumpy objects
     with a kind of volume, and the volumes add up when goals are merged into a more general goal.
     This is intuitive at least for state-set goals and trajectory goals. For goals of the
     utility-function kind no weights are hoped to be needed: they occur only in `CIRL`, which
     needs a prior belief over them instead. Consequences, in this review's reading: the measure is
     part of the common goal data for the kinds of goals that are reached or missed, and it is
     additive under merging; a prior over utility functions is a different object, a probability,
     and belongs to `CIRL`; the weight (Ψ(A)/p₀)^(1−ζ) of a coarse target is derived from the
     volume Ψ(A)/p₀ and the metric's exponent, and is not the measure. The entry B9 of
     `questions.md` and plan Section 10 are brought in line by the batch.
2. **Ψ and p₀.** Is the importance measure Ψ (how much a region of states matters) the evaluator's
   choice, and the precision p₀ (how precisely a human can aim) a fact about the human?
   - The plan calls both normative: "Ψ and p₀ are normative inputs, like ζ" (plan 1632; glossary,
     plan 679–681).
   - The plan also reports that the note calls p₀ a feature of the human (plan 1640), and p₀ is a
     bound on every landing distribution (Assumption A), which is a statement about the world.
   - This review's reading: Ψ is a parameter of the metric; p₀ belongs to the model of the agents;
     Assumption A is a law that links the world model to both.
   - **Answered in part (the user, 4 December 2026).** Ψ is the analyst's choice and can be part of
     the continuous world model. p₀ is, by Assumption A, a bound on the world's transition kernel;
     as the user reads the note, any p₀ that fulfils the assumption for the given kernel will do.
     The user asks whether the choice of p₀ is only a convention for a scale, without consequence
     for, say, the robot's policy.
   - **Checked (4 December 2026): it is not only a scale.** The count kernel is K(x, s′) =
     (Ψ(s′)/p₀)^(1−ζ) q^ω(s′ | x)^ζ (plan Section 5.5), so K = p₀^(ζ−1) K₁ with K₁ free of p₀, and
     the count V = Σ_n K^n 1 is Σ_n p₀^(n(ζ−1)) K₁^n 1. So p₀ is a factor per event and not a factor
     on V. A common factor on every V_h at every state would cancel in the robot's policy, which is
     normalised; p₀ is not of that kind, because of the constant 1 of the empty goal and because a
     goal with n events gets the factor n times.
     - Example, computed exactly (`ξ = η = ρ = 1`): two humans, one event each, then the end. In
       state A they have 1 and 9 targets that they reach for certain, in state B 3 and 3; write θ
       for p₀^(ζ−1) relative to the largest admissible p₀. The sum over the humans of 1/V_h is
       1/(1 + θ) + 1/(1 + 9θ) in A and 2/(1 + 3θ) in B: 0.6 against 0.5 at θ = 1, equal at θ = 1/3,
       about 1.908 against 1.942 at θ = 1/100. The robot prefers B above θ = 1/3 and A below.
     - With steps of equal length p₀ cannot be told apart from the discount: only
       γ_h^ζ (p₀/Ψ(s′))^(ζ−1) enters, so dividing p₀ by c is the same as replacing γ_h by
       γ_h c^(−(ζ−1)/ζ). With unequal waiting times p₀ is a discount per event, γ_h one per time.
     - "Any admissible p₀ will do" holds for Assumption A (with p₀ every smaller value is
       admissible) but not for the count, which depends on the value. The largest admissible value
       is determined by the world model and Ψ: it is the smallest ratio Ψ(y)/μ(y) over the landing
       distributions μ and the states y. With that convention nobody chooses p₀; but it is one
       number for the whole model, so one very precise action anywhere lowers it and thereby
       discounts every event everywhere.
     - Where p₀ enters (the user asked, 4 December 2026, since the kernel seemed only to be bounded
       by it): the note uses p₀ in two roles. One is the bound of Assumption A on the world's
       landing distributions. The other is the calibration (W1), W(p₀) = 1: condition (W2) alone
       gives the weight W(p) = c p^(1−ζ) with a free constant c, and (W1) sets c = p₀^(ζ−1). The
       count kernel is defined with this weight, so it carries the factor through its definition,
       not through the bound. The landing kernel of the world does not depend on p₀.
     - Proposed, in line with the answer to question 1: no separate p₀. The goal volume is
       μ_h = Ψ/p₀, given with the goal set; the count kernel is μ_h(s′)^(1−ζ) q^ω(s′ | x)^ζ; and
       Assumption A reads q^ω(A | x) ≤ μ_h(A), no target is hit with a probability above its
       volume. The calibration is then the unit of volume: a target of volume 1 counts as one goal.
       The count depends on that unit (multiplying μ_h by c multiplies the kernel by c^(1−ζ)).
     - Open, put to the user: is the unit of volume given freely with the goal set, subject to
       Assumption A, or fixed by a rule, namely the smallest volumes that Assumption A allows (the
       largest admissible p₀, derived from the world model and Ψ)?
   - **Answered (the user, 4 December 2026).** Ψ is treated as a feature of the world model. p₀ is
     a specification of the goal set: it sets the size of the trajectory targets. There is to be a
     type "goal set", not only a type "goal"; the trajectory-power note is then read as defining a
     subtype of it, the precision-defined trajectory goal set, with the parameter p₀.
   - What exists today (checked, 4 December 2026): no type of goal sets. `Meaning X` is the meaning
     of one goal (a state set, or a sequence of waypoint cells); `GoalSpec Γ X K` gives every label
     of one label type a meaning and a weight, for all humans at once; a human's goal set is only
     a list of labels in the trial record (`PowerData.goals`); and the trajectory goals are in no
     goal set at all, since the count is defined by its kernel with a weight on the states
     (`PowerData.stateWeight`).
   - This review's reading of the type, to be specified in the batch: a goal set of a human over a
     world model consists of the goals, each with a meaning, and of a volume μ on them, a measure
     that is no probability and that adds up when goals are merged. A goal g of volume μ(g) that is
     reached with capability C(g) contributes μ(g)^(1−ζ) C(g)^ζ to the integration over goals; with
     volume 1 for every goal this is the sum of the EMPO paper. Two subtypes to begin with: a
     listed set of state-set goals (the paper's; volume 1 each, or given volumes), and the
     precision-defined trajectory goal set with the parameter p₀, whose goals are the finite
     sequences of targets and in which the volume of a sequence is the product of Ψ(A_i)/p₀ over
     its targets A_i (the empty sequence has volume 1). The count of the note is the integration
     over this goal set at the finest resolution, since the capability of a sequence and its volume
     both factorise over its events. Assumption A becomes a named property of a goal set over a
     world model: no goal is reached with a capability above its volume. The stored quantity is
     the volume, which is additive; today's `GoalSpec.weight` is described as the weight in the
     sum, which is μ^(1−ζ) and not additive.
   - **Confirmed (the user, 4 December 2026):** the goal question is settled in this way.
3. **Joint policies.** May the choices of the agents within one step be correlated, or is a joint
   policy one independent policy per agent?
   - The paper has a joint policy π_ℋ(s, g) on the humans' action profiles for goal profiles, while
     its equations use per-human policies (plan 317–321).
   - The plan's default so far is independence (question C1): independent hidden moves give product
     distributions only, and a correlated choice needs a chance sub-move that draws a recommendation
     for each mover (design principle 1, plan 1059–1062). In the event game form a profile gives one
     policy per mover; in the Round domain written as a type, a correlated joint policy would need a
     different law of the next state.
   - **Answered (the user, 4 December 2026): they may be correlated.** A coarse-grained model may
     not resolve some of the possibilities of correlation that the agents have. Only on the
     analyst's finest continuous model must they be uncorrelated, because that model is taken to be
     the full reality.
   - Consequences, in this review's reading, to be specified in the batch:
     - A joint policy of a group of agents is a law of the group's joint action at each step, not
       a tuple of independent policies. The default of question C1 (independence) and the
       hypothesis of the embedding theorem that the paper's joint human policy is a product (plan
       Section 5.6) are superseded: the paper's π_ℋ(s, g) is admitted as it stands. The product of
       per-agent policies is the special case, and a named property.
     - In the Round domain written as a type, the law of the next state takes a law on the humans'
       action profiles in place of one policy per human (`RoundForm.stepLaw`).
     - In the event game form a profile gives every mover a policy that reads its own information
       only, which yields products. A joint policy of a group needs more: within an event a later
       sub-move of the group may depend on the group's earlier sub-moves. This is an addition to
       the core, or a chance sub-move that draws a recommendation (design principle 1); which of
       the two is a matter for the specification.
     - Decision 9 (information is shared only by explicit message actions) is then a statement
       about individual policies and about the finest level. A coarse joint policy may stand for
       communication that the coarse model does not resolve.
     - "Uncorrelated at the finest level" is a named requirement on the analyst's finest model, and
       a correlated joint policy of a coarse level should be realisable by policies of the finer
       level (as plan Section 5.1 asks of the behaviour of an entity).
     - **Answered (the user, 4 December 2026): one joint policy conditioned on g_h.** The action of
       h may be correlated with the actions of the others; π_h(g_h) and π_{−h}(g_h) are the two
       parts of one joint policy of all non-robot agents conditioned on the goal g_h of h, and the
       uncorrelated cases are special cases. The behaviour primitives are therefore two, of one
       type, a joint policy of all non-robot agents: one for each human h and each goal g_h of h,
       and the unconditioned π_H.
4. **"All non-robot agents".** Does this mean every player that is not an AI player, including
   players whose power no metric counts?
   - This review's reading: yes. Chance stays part of the world model (its law is fixed there), and
     so does the ambiguity agent, which the power strand leaves aside until Stage 6 (question C23).
   - **Answered (the user, 4 December 2026): yes.** Background given by the user: to avoid problems
     of population axiology such as repugnant conclusions, a metric may compute PP(s) at every
     future state s by summing only over the humans alive at the current state s_now, so that
     LP(s_now) does not depend on the future power of humans who are not yet born.
   - Consequences, in this review's reading:
     - The set of the humans counted is an argument of the metrics that aggregate over humans. It
       may be read off the state at which the metric is evaluated, and it is then held fixed along
       the future. (Ruling 9 names the set of relevant humans among the things that are per
       robot; the specification says where it is kept.)
     - "Who is alive at a state" is a feature of the states of the world model.
     - The recursion of LP (equation (7) of plan Section 3.3) relates values for one fixed counted
       set. A metric that reads the set afresh at each state has no such recursion between its
       values at different states. This is an observation to be taken up with the T and L axioms,
       not a decision.

**This review's readings, to be corrected if wrong.**

- Superseded by the answer to question 3: π_h(g_h) is no primitive of its own but the part of h in
  the joint policy conditioned on g_h. Equation (1) of the paper evaluates the capability of h for
  g_h under that joint policy and the policy of the AI players.
- The waypoint flag is world-side: it marks where an event, a joint step, ends. That goals are
  attained only at waypoints (decision 1) is a rule about goals that reads the flag.
- The ruling on γ_h holds for γ_r and for the occupation mass κ of one step as well.
- Time belongs to the world model, through the event rates and the evolution of the continuous
  state, from which the waiting time follows (corrected on 4 December 2026; head of Section 4).
  What a finite model holds of it: a law of the waiting time for each draw (the user, 4 December
  2026); the class of laws is the race with sums and mixtures (head of Section 4; accepted by the
  user on 4 December 2026).

## 8. What the batch will touch

One recorded batch under the step protocol of plan Section 8.7, after the answers; each item is
committed and pushed by itself. Part (e) of task 2.1 waits for it, because its statements depend on
the behaviour primitives and on where time lives.

1. Specification: the design of Sections 4 and 5 with the user's answers, as a section of
   `notes/power-axiomatics.md` or of this note, before any code.
2. Plan and registers: Sections 4.2, 4.4, 4.5, 4.7, 5.1 to 5.6, decision 6 with GO-3, decision 11,
   L2, L4, L6, L7, L11, tasks 1.2, 2.1, 2.4, 3.1, 3.5, 7.2 and 7.4, requirements R9 and R11, Section
   7.3, Appendix A; `DECISIONS.md` (L2, L4, core-design questions 6 to 8); `NAMES.md`;
   `notes/questions.md` (C1, C25); a new "What changed" entry of the plan.
3. Core: `SafeAgents/Core/Fin.lean` (event rates or duration labels, after the answer on Section 4,
   in place of `Rate`, `disc`, `occ`; the laws; `InstantSubmoves`; the definitions of Section 6.3),
   then `SafeAgents/Models/Goals.lean`, `SafeAgents/Power/Metrics.lean`,
   `SafeAgents/Bridges/Mathlib.lean` and `SafeAgents/Examples/Toy.lean`.
4. Trial files: `Trial/Power/Data.lean` (the record without averaging and with the two primitives;
   state weight and the list of humans after the answers; the type of the record common to the
   libraries and renamed, ruling 8; one record per modeller, ruling 9), `Waypoints.lean`,
   `Round.lean` (`toGame` without `factor` and `mass`), `Objects.lean`, `Operations.lean`; the
   sections of `notes/power-axiomatics.md` that specify them.
5. The word "instance": `Models/Instances` gets a name for what it holds (flows; diffusions later),
   and the prose says "model", "class of models" or "example" (Section 6.5). Done first (3 December
   2026; Section 6.5), since it depends on none of the questions.

## 9. Corrections to this note from Version 2 of the specification (4 December 2026)

Version 2 of `notes/model-design.md` was written after rulings 12 to 22 and after three
independent checks of Version 1. Where it differs from Sections 3 to 8 of this note, Version 2
holds, subject to the user's review. The differences:

1. **Arguments of an evaluation that the sorting of Section 3 lacks.** (i) The inputs at a
   model's blind spots (ruling 16). (ii) The robot's belief about the present state. (iii) The
   rule by which ambiguity is resolved. Item (ii) is settled by ruling 23: the belief is a
   separate item of the modeller's state, not an argument of an evaluation. For item (iii)
   ruling 24 holds: no rule is fixed. For item (i) rulings 30 and 31 hold: which numbers a
   metric takes at a blind spot, and in what form, is fixed by each candidate.
2. **The time unit is a datum of the world model** (ruling 20): each model states its unit in
   real time. Section 4 does not have it. *Superseded by ruling 38: there is no time unit.*
3. **"Who is an AI player" becomes "which movers are the modeller's own"** (ruling 17). The row
   of Section 3 that begins with these words is read so.
4. **"Weight at most 1" is a hypothesis of statements, not a law of a world model.** Where
   Section 4 speaks of discount weights that are at most 1, this is a condition under which a
   statement holds (for the cut clock: the fit of the survival factor to the rate and the
   length), and no world model is excluded for failing it.
5. **Ruling 12 in the Round domain.** A joint policy that reads the tuple of the information
   states can correlate the humans' actions of one round only if each mover's information state
   records that mover's own sub-move of the round. Without this, the literal ruling admits only
   products. Version 2 adds the own sub-move to the owner's information state.
6. **The input at a skipped step** (ruling 16) is a pair (c*, K*) per move of the coarse model
   that replaces the step: c* is what the metric's formula collects inside the step, and K* is
   a discounted landing kernel, a finite measure of mass at most 1 on the coarse landing
   states. The value is c* plus the sum over the landing states x′ of K*(x′) times what the
   metric does on arrival at x′ through the coarse move, without the move's discount weight
   (for a capability: if the coarse draw is a waypoint, the target is checked at x′). The
   input replaces the coarse landing law and the weight of the duration; it keeps the coarse
   move's own arrival. K* need not lie inside the coarse
   model's own landing law, since two descriptions may disagree (ruling 15). Version 2 had a
   factor on the coarse landing law instead; the independent check showed that it loses mass
   where the coarse law gives 0 and that it can exceed 1. The factor is the special case in
   which K* lies inside the coarse landing law. By ruling 30 neither form is fixed by the
   framework: both are candidates, to be told apart by axioms.
7. **The paper's policy for a whole profile of goals.** Version 1 said that it "is admitted as
   it stands". This is withdrawn (ruling 22): it is not a datum.
8. **Section numbers.** References in this note to the batch plan of the specification and to
   its section on models of partial scope meant Version 1's Sections 8 and 6.4. In Version 2
   these are Sections 10 and 9.

Added with Version 2.1 of the specification (4 December 2026), after the independent checks of
Version 2 (conformance and mathematics; Version 2.1 itself has not yet been checked):

9. **The tie between the discount factors of two models of one modeller** (ruling 20): in a
   generic field it is the named hypothesis γ₁^a = γ₂^b whenever a·u₁ = b·u₂ for the time units
   u₁ and u₂; over the reals it is a theorem. (The main session had the exponents swapped when
   it first stated this.) *Superseded by ruling 38: there is no time unit and so no tie; in a
   generic field the metric gives one rate with one factor function for all models.*
10. **Legality of a believed policy** is one notion: at the draws of the form. For the record of
    the Round domain one clause remains unproved (that the interpreted laws are probabilities
    at the draws).
11. **"The others do not react to the goal of h"** is a property of the joint law of an event,
    stated through the marginal law of the actions of all players but h. The order of the
    hidden sub-moves of a round has no meaning and no property depends on it. That a mover's
    information state records its own sub-move is bookkeeping of the encoding. The setting of
    the paper's equation (1) is this property together with "uncorrelated": with equal
    marginals of the others, a correlated joint law can still give h another capability than
    every product does (the independent check of Version 2.1).
12. **A value at a belief b** (ruling 23) is the mean over b only for quantities that are
    linear in the law of the start, such as a capability and 2^(−L). A belief is not modelled
    as a chance move put before the model: no convention for such a move gives the mean for
    all quantities.
13. **Long-term power across an exit.** For ρ ≠ 1 the value of L at the states behind an exit
    is not a sufficient boundary value; the formula needs the law of the discounted sum beyond
    the exit (for a whole number ρ, its moments up to ρ). For ρ that is no whole number no
    finite boundary datum is known.
14. **Readings of Version 2.1, not rulings.** One rate per real time for each place where a
    metric discounts: ω_h in equation (1) and ω_r in equation (4), each the same in all models
    of one modeller. Inside equation (4) the list of the humans counted is the one fixed at the
    state s_t at which L is evaluated. Both are put to the user.
15. **Names.** Version 2.1 renames `others` to `believed`, `Stage` to `Leg`, `stage` to `aimed`
    and `Inputs.exit` to `boundary`, so that each name has one meaning.

Added with Version 2.2 of the specification (5 December 2026; not yet checked independently):

16. **Item 14 is superseded.** The rates of a metric are flexible per human and per state
    (ruling 27); who is counted inside equation (4) is each candidate's rule (ruling 28). The
    row of Section 3 on whose power counts is read so.
17. **"Players other than h"** includes the robot, chance and the agent that resolves
    ambiguity, not only the other humans.
18. **The truncation theorem** (rulings 29 and 31), proved on paper and checked with exact
    arithmetic in Version 2.2, not yet in Lean: with γ_r > 0, the paper's candidate satisfies
    truncation and refinement for ρ = 0 and ρ = 1 on every domain whose play ends; for any
    other ρ truncation fails on every domain that contains a few small models (one human whose
    only goal contains every state, one action each, one chance move with a probability p
    strictly between 0 and 1, paths of 2, 3 and 4 states); for γ_r = 0 it holds for every ρ.
    Smallest pair: ρ = 2, γ_r = 1, p = 7/12; at the cut 2^(−L) is 9 in both models, one step
    earlier 16 against 47/3. (An earlier example in the conversation, tails "2 for sure"
    against "0 or 4", cannot occur: the discounted sum beyond a cut contains its own first
    term, which is positive.) For metrics given by linear recursions, refinement requires
    exactly the replacement data (c*, K*); the factor on the coarse landing law suffices only
    where the two models land on the same states.
