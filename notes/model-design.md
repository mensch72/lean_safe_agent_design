# Models after the rulings of 3 to 5 December 2026: specification, Version 2.3

Status: a specification for the user's review (plan Section 8.7, rule 35: specification before
code). It is applied: the batch of Section 10 changed the Lean files, the plan and the registers
on 9 and 10 December 2026 (ruling 37), before the three questions of Section 11.3 were answered;
what they leave open stays open. Version 2.3 replaces Version 2.2 (commit `0e0a208`),
which replaced Version 2.1 (commit `4abc979`), Version 2 (commit `6410b3d`) and Version 1
(commit `d7766eb`). It follows rulings 1 to 31 of `what-belongs-where.md`; Section 2.13, added
later, records ruling 34 (7 December 2026), and Section 7.5, added with it, places the
aspiration-based decision rules (ruling 35); Section 6.7 and four objects of Section 8.1 record
ruling 36 (9 December 2026), the orders of aggregation. It takes up every
finding of the three independent checks of Version 1 (Section 12), of the two independent
checks of Version 2 (Section 13), of the check of Version 2.1 (Section 14) and of the check of
Version 2.2 (Section 15). What it does not resolve is listed in Section 11.2. The changes of
Version 2.3 were checked independently; the edits made after that check, recorded at the end of
Section 15, have not been. An introduction for readers new to the project, to
be read first, is `model-design-summary.md`; it has no page limit (ruling 31 (b), superseded on
6 December 2026 as to length and audience), and it states the principles of ruling 32, which
came after this version. The batch that applies the specification is described in Section 10;
it was started on 9 December 2026 (ruling 37), and its nine steps are done: Section 10.4 says
what each step chose where this note is silent, and what it found.

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

**Revised for ruling 38 (10 December 2026): there are no time units.** Time is one real
variable on a single scale for the whole project, and a duration is a non-negative real number.
Versions up to 2.3 gave each model a time unit, stated fixed durations as whole numbers of it
(`units`), tied the factors of two models to each other, and let a round of the Round domain
take "one time unit". The user had not asked for any of this (the ruling says how it came in).

- *What is rewritten*: Sections 2.1, 2.3, 2.4, 2.7 to 2.9, 2.11, 4.2 and 8.1 to 8.3, and items
  9 to 11 of Section 11.1; single sentences elsewhere. A piece of a waiting-time law carries a
  duration d ≥ 0, a number of the model's field. A metric's weight takes a *factor function*
  χ, in which χ d stands for e^(−ωd). No model has a unit, and nothing ties two models'
  factors: both are given the same rate and the same function.
- *What stays*: the duration belongs to the whole move; the discount factor of a move with the
  duration D at the rate ω is E e^(−ωD); the machinery takes a factor per move as an argument.
- *The library follows*: `SafeAgents/Core/Wait.lean`, the toy example and the Round domain.
  The statements of Sections 2.3, 2.4 and 2.7 to 2.9 are proved in
  `Trial/Models/Discount.lean` (step 4 of the batch).
- *Marks.* The world model of Section 4.2 and the records of Sections 8.1 and 8.2 are in the
  library in the new form (`SafeAgents/Models/World.lean`, `SafeAgents/Power/Axioms/Objects.lean`,
  `Trial/Power/Round.lean`; steps 5, 7 and 8 of the batch).
- *The record of the earlier checks*, Sections 12 to 15, speaks of the time unit, of `units`,
  of `FactorFits` and of tied factors as they stood in those versions.

**Revised for ruling 39 (10 December 2026): the product of two models is formed along a
matching of the movers.** The product has the movers of the first component, and a matching
says with which mover of the second component each of them is matched. Sections 8.3 and 8.4
are rewritten for it; item 21 of Section 11.1 and a reading in Section 11.2 record it. The
library was changed after this revision (plan rule 35) and has the product in this form
(`Trial/Power/Operations.lean`; Section 10.4, "Ruling 39 applied"). The record of the earlier
checks, and the entries of Section 10.4 on steps 7 and 8, speak of the product as it was first
defined, with pairs of movers.

How to read it.

- Each section first says, in mathematics and plain words, what is defined and what each
  statement says; then it gives the Lean shape; then it says what changes in the files.
- **The Lean code of this note is compiled**, except the snippets marked as restated for
  ruling 38. Every other snippet stands, as printed, in a scratch file outside the repository
  that type-checks against the built library, without `sorry`. The scratch files are in
  private storage, folder `reviews/2026-12-04-model-design/`. They were written before ruling
  38: where they state time, they do so with units.
  - Folder `lean-scratch-v2/`, written for this specification: `V2Time` (Sections 2.4, 2.7 to
    2.9), `V2Form` (Sections 2.5, 2.6, 3.2, 3.4, 3.5, 4.2, 5.3, 7.2), `V2Goals` (Sections 5,
    6), `V2Sync` (Sections 3.3, 8.2), `V2Objects` (Sections 2.5, 7, 8.1, 9.1: the discount
    rule and the objects), `V21Sync` (Section 8.2, the laws of the record of the Round domain)
    and `V21More` (Sections 2.8, 3.5, 6.3 and 7.2: the versions of `SameDiscount` for two
    units, `UncorrelatedAtDraws` and `PaperSetting`, the replacement candidate at blind spots
    with its defining equation, and the small statements of Section 7.3); and `V3Orders`
    (Section 8.1: the four objects per human of Section 6.7).
  - Declarations that no statement in the scratch files reads yet, because they are signatures
    or named properties for later statements: the twelve objects and `GACObjectAt`; `Link`;
    `PeopleInputs`; `LandsBelow`; `PaperSetting`; `DiscountRule.Fits`; `GoalSet.IsMerge`,
    `CapBelowVolume` and `TrajectoryGoals`; `WorldModel.meanDuration`.
  - Folder `lean-scratch/`, the Lean reviewer's port of the core, on which these build. Some
    snippets stand only there: the pieces and laws of waiting times with `weightOf`, `discount`
    and `length` (`SpecWait`); `StatePolicy` (`SpecFinP`); `InfoPolicy` and `ReadsInfo`
    (`SpecInfo`); `info'` (`SpecInfo2`); `MergedAlong` (`SpecModels`); `IsJoint` and `stepLaw`
    (`SpecSync`).
  - In the scratch files the part of the core that does not read waiting times is the port,
    reached through a coercion; in the batch there is one form and no coercion.
- Marks. **[compiled]**: the snippet type-checks. **[proved in scratch]**: the statement is
  proved there without `sorry`. **[checked]**: verified by a second route, which is named.
  **[proved in the library]**: the statement is proved in the named file of the repository,
  which passes the commit gate. **[proved on paper]**: a proof is written out in this note,
  step by step. **[one route]**:
  derived by hand once and not checked otherwise. A design statement without a mark is a
  proposal.
- "Today" is the state of `plan.md`, `DECISIONS.md` and the Lean files at commit `5584934`
  (unchanged since). "Plan n" is line n of `plan.md` there.
- Notation: K the scalars; S a signature (`GameSig`); X the states; G an event game form; W a world
  model; x a state; (e, y) a draw, that is an event type and a pre-event state; a an action;
  m = (x; e, y, a, x′) a move; σ a state policy; d a duration, on the one time scale; ω a
  discount rate of a metric, per unit of time (ω_h in equation (1), ω_r in equation (4)); χ its
  factor function, where χ d stands for e^(−ωd) (Section 2.7); ν a joint law of the Round
  domain, one law of the humans' joint action for each state (the two declarations `IsJoint`
  and `stepLaw`, quoted from the port, write σ for it).
- Two groups are kept apart. The **believed players** of a record are the movers of the kind
  "player" except the modeller's own movers; chance and the ambiguity agent are no players and
  are not believed. The **players other than h**, in the properties of Section 6.3, are all
  movers except the human h: the other humans, the other robots, the modeller's own movers,
  chance and the ambiguity agent (`othersPart` keeps every move that h does not own).
- The two believed behaviours (ruling 22). **π_H(g_h)** is the believed joint behaviour of the
  believed players given the goal g_h of the human h; in the record it is the field `cond`
  (Section 6.1). **π⁰_H** is the believed joint behaviour that is not conditioned on any goal;
  it is the field `joint`. π_r is the modeller's own policy, the argument of the metrics.

## 0. Who holds what (rulings 9, 10, 13, 17, 23, 25)

- **A modeller** is the analyst or a robot. Each of them holds a hierarchy of models
  (ruling 25, which reads ruling 9 as "per modeller"). Every model is one modeller's: its own
  world model, goal sets for the humans, relevant humans and beliefs about behaviour. Nothing
  is one model that all agents have in common. The analyst's finest model is taken as reality.
  A robot's models are attributes of that robot's state in it (how they are stored there is the
  work of Stages 5 and 6 and is not designed here).
- **What a modeller holds** (`model-families.md`, Section 2): models, each a world model
  (Section 4) with a record of the other players (Section 6; that there is one record for each
  model is a reading, Section 9.3); links between its models (Section 9); numbers at the blind
  spots of its models, held next to the metric that it uses (Section 7.2); and for each model
  its belief about the present state, a separate item of its state (ruling 23; Section 7.3).
- **Whose behaviour is open** (ruling 17; the user's words are "a robot models other robots the
  same ways it models humans. it might not even be sure which agents are humans and which are
  robots"; what follows in this item is a reading of that ruling, to be confirmed). In a
  modeller's model only the policy of the modeller's own movers is open: it is the argument of
  the metrics, π_r. The behaviour of every other player,
  human or robot, is believed and stands in the record, as π_H(g_h) and π⁰_H; these are the
  believed players. For the analyst the
  own movers are those whose policies the analyst varies (decision 13); in the Round domain this is
  the one robot.
- **Who is a human** may depend on the state, and a robot may be unsure of it. The relevant
  humans are therefore a function of the state (Section 6), and the uncertainty is part of the
  robot's belief about the present state (Section 7.3).
- **A metric** is a function of one modeller's models and of the metric's own parameters. It may
  read the modeller's whole family of models (ruling 10). A metric that reads one model is the
  special case that this note types; Section 9 says what was examined beyond it.
- **Each robot has its own decision procedure** (ruling 10), which may combine several metrics.
  Reading, to be corrected if wrong: the metrics a robot uses, and their parameters, are then per
  robot too. No type depends on this reading. What the robot does when it is unsure of the
  present state, and how it treats ambiguity, are rules of its decision procedure or of its
  metrics; no common type fixes them (rulings 23 and 24).
- **"Shared"** is used of code only: a type in a module common to the libraries `Power`, `CIRL`,
  `Steerability` and later `Responsibility` (ruling 8). It never means a model common to agents.

## 1. What a model contains (rulings 7, 13, 15, 16, 18)

### 1.1 A model is a summary of a part of reality

Two independent things describe a model (ruling 13): the part of reality that it covers (the
situations from which it starts and those at which it stops, its exits), and how coarsely it
describes that part (which states it lumps, which agents it lumps into groups or leaves to
chance, which small events it skips).

### 1.2 Where each datum belongs

| Datum | Belongs to | Section |
|---|---|---|
| Movers, states, event types, menus, information maps, the law of the next draw, the landing kernel, the waypoint flag, the rank | world model | 2.5 |
| The law of the duration of every move | world model | 2 |
| The weight on the states: the importance measure Ψ, in a discrete model a vector of weights. Every model has its own (ruling 25) | world model | 4 |
| Which movers are the modeller's own; the relevant humans; for each human a family of goals (meaning, aims, and for goal sets their volume; cells and p₀ of a trajectory goal set); the believed behaviour of the other players: π_H(g_h), one joint policy for each aim of each human, and π⁰_H, one that is not conditioned | the modeller's record of the other players | 5, 6 |
| The modeller's own policy; the numbers at blind spots, in the form that the candidate metric fixes (rulings 16, 30) | arguments of an evaluation | 7 |
| The belief about the present state, one for each model | a separate item of the modeller's state, beside its models; what is done with it is the rule of the decision procedure (ruling 23) | 7.3 |
| Whose power counts | an argument of the metrics that aggregate over humans, a function of the state, by default the record's relevant humans (ruling 12) | 6.6, 7.1 |
| Which of those humans are summed at which state (all, those alive at the state of the sum, those alive at the state of evaluation, or otherwise) | the rule of each candidate metric, acting within that argument (ruling 28; the combination is a reading) | 6.6 |
| How ambiguity is treated (worst case, best case, a bracket, a given resolution, or otherwise) | the rule of each metric or policy; no common type fixes one (ruling 24) | 7.4 |
| Discount rates per unit of time: in the paper's candidate ω_r for the robot and ω_h for all humans alike; in other candidates a rate for each human, or for each state (ruling 27); the exponents ζ, ξ, η, ρ; scale constants; in a generic field the factor function of each rate | parameters of a metric, never data of a world model; the rate rule is the same in all models of one modeller (ruling 20 (ii)) | 2.7, 6.6 |
| β_r; the tie rule | parameters of a decision rule | none |
| Where a finer model starts beneath a coarser one (its entry law), to which coarse state each of its exits belongs, and where one model takes over from another (ruling 24) | a link between two models | 9 |

Corrections of the sorting of `what-belongs-where.md` (its Section 3): the aiming map is believed
behaviour and belongs to the record (ruling 19); the numbers at blind spots are added as
arguments of an evaluation, in a form that each candidate fixes (rulings 16 and 30); the belief
about the present state is a separate item of the modeller's state (ruling 23); the treatment
of ambiguity is a rule of a metric or policy (ruling 24); whose power counts is an argument of
the aggregating metrics (ruling 12), and which of those humans are summed where is the rule of
each candidate (ruling 28).

### 1.3 Behaviour inside a coarse world model (ruling 18)

- A coarse model cannot avoid containing assumed behaviour: that of agents which it leaves to
  chance, and whatever agents do inside the steps that it skips. "No behaviour in the world
  model" (rulings 4 and 7) means: none at the model's own decision points.
- What the model does not resolve is folded into its chance laws and its durations, or, where no
  probabilities are believed, into **ambiguity**: a set of possibilities, the moves of the
  ambiguity agent. Three things of this note are the same idea: the special case "contained" of
  two descriptions (Section 1.4), an input that is only a bracket (Section 7.2), and the
  treatment of ambiguity in an evaluation (Section 7.4).
- If a human h is a player of the coarse model, and what h does inside a skipped stretch depends
  on the goal of h, then that dependence must appear as a coarse action of h. Otherwise the
  coarse world model would differ from goal to goal. If h is left to chance, the power of h
  cannot be computed in that model and enters as an input at a blind spot (Section 7.2).
- **An action of a discrete model stands for a partial strategy on the finer level.** It may use
  the information that arrives during the coarse step. Two consequences: "simultaneous" is about
  the selection of coarse actions only (Section 3.1), and an action runs for a while, so that the
  duration belongs to the whole step (Section 2.5).
- Hence the dynamics and the durations of a summary depend on the behaviour at the states that
  were eliminated (the mathematics review, item 12; the conformance review, item 14). This is
  what ruling 18 says and no defect. It does exclude one thing: eliminating a state at which a
  player of the coarse model has a choice that depends on its goal.

### 1.4 Two models of one modeller (rulings 15, 25)

The types put no constraint on two models of one modeller that describe a common part of
reality: they are separate beliefs and may disagree, and a metric that reads both says which
one it uses where. Two named special cases:

- *consistent*: the coarse description of the common part is exactly the summary of the fine
  one;
- *contained*: the coarse description is a set of possibilities, and the summary of the fine
  one is one of them.

The user ruled this for the descriptions of a part of reality (ruling 15) and for the weights
on the states (ruling 25: whether two weights agree "is a possible later consistency
requirement"). That the same holds of everything else that two models both have (durations,
goal sets, relevant humans, believed behaviour, beliefs about the present state) is a reading
of this note, to be corrected if wrong.

What *consistent* and *contained* say for each datum is defined in `model-families.md`,
Section 8. The definitions that are Lean statements in this note: `MergedAlong` for Ψ and for
two beliefs about the present state (Sections 4.1 and 7.3), `GoalSet.IsMerge` for goal sets
(Section 5.5), and `SameDiscount` for the durations of a summary (Sections 2.8 and 2.10). The
discounting of one metric in two models needs no statement: the rule is the same in both
(Section 2.7).

## 2. Time (rulings 1, 2, 20)

### 2.1 The rulings

- A world model holds no number of a metric: no discount weight, no occupation mass (ruling 1).
  It says how long things take. Discounting is the metric's (ruling 2).
- **Ruling 20 (i).** The law of the duration is attached to the whole step: start state, event,
  action, end state. In a coarse model an action is a partial strategy that runs for a while.
  The finest model is the special case in which the action takes no time and the duration
  depends on the state and the event only.
- **Ruling 20 (ii)**, confirmed by the user, as ruling 38 corrects it. Real time is common to
  all models. A metric has one discount rate ω per unit of time for all models of a modeller;
  the factor of a duration d, e^(−ωd), is not a separate choice. "A metric is not free to
  discount differently in different models of one robot."
- **Ruling 38.** Time is one real variable on a single scale for the whole project. No model
  has a time unit of its own. A duration is a real number that is not negative: zero for the
  sub-moves of an event, and any real time for an event, for example the time at which a
  quantity crosses a threshold. Versions 1 to 2.3 of this note gave each model a time unit and
  stated fixed durations as whole numbers of it (the recommendation of items 9 and 10 of
  Section 11.1, which the user had not answered); the user had not asked for it.
- **Ruling 27.** Discount rates are no part of any world model; they enter only in specific
  metrics. The paper's candidate has one rate for the robot, ω_r in equation (4), and another
  for all humans alike, ω_h in equation (1) (Section 6.6), with γ_h = e^(−ω_h) and
  γ_r = e^(−ω_r) for a round, which has the duration 1. Other candidates may give different humans
  different rates, or rates that depend on the state; this stays flexible (`DiscountRule`,
  Section 8.1).
- **Both together.** Ruling 27 refines ruling 20 (ii) and does not withdraw it. A rate is per
  unit of time, and the metric's rate rule is the same in all models of one modeller; by
  ruling 27 the rule may depend on the human and on the state. A rate that does not depend on
  the state, such as each of the two of the paper's candidate, is therefore the same in every
  model of the modeller. Only how a rate that depends on the state, read at a coarse state,
  relates to the rates at the finer states that the coarse state summarises is a consistency
  requirement for later (the reading recorded with ruling 27). Where this note writes ω and γ
  without an index, it speaks of one rate.

### 2.2 The race

At a state there are clocks i = 1, …, k with rates λ_i > 0 per unit of real time, and possibly one
event that the state triggers for sure after the time c. The clocks are independent and
exponential; Λ = Σ_i λ_i. The first clock rings at a time that is exponential with the rate Λ, and
it is clock i with probability λ_i/Λ, whatever the time. So the waiting time is
D = min(Exp(Λ), c). Write s = e^(−Λc) for the probability that no clock rings before c, and
g = e^(−ωc).

1. The triggered event comes with probability s; its waiting time is c, its factor g.
2. Clock i comes first with probability (λ_i/Λ)(1 − s). Given that a clock comes first, the
   waiting time has the density Λ e^(−Λt)/(1 − s) on [0, c), the same for every i, and the
   factor E[e^(−ωD) | a clock first] = Λ/(Λ + ω) · (1 − s g)/(1 − s).
3. In total E[e^(−ωD)] = (Λ + ω s g)/(Λ + ω), and the discounted length of the step is
   E[∫₀^D e^(−ωt) dt] = (1 − s g)/(Λ + ω).
4. Without discounting: E[D] = (1 − s)/Λ; given that a clock comes first the mean is
   1/Λ − c s/(1 − s).

Limits: c → ∞ gives the factor Λ/(Λ + ω) and the length 1/(Λ + ω); Λ → 0 gives the factor g and
the length (1 − g)/ω; ω = 0 gives the factor 1. **[checked]** by the mathematics review:
quadrature at four parameter sets and a simulation of 2 000 000 draws.

### 2.3 The family of laws

Given the move, the wait of a race is one of three *pieces*:

- **a fixed duration d**: any real number d ≥ 0 (ruling 38);
- **a clock of rate Λ**: an exponential time;
- **a clock of rate Λ cut off before the time d, with survival probability s**: an exponential
  time, given that it is shorter than d; s is the probability that the clock does not ring
  before d, over the real numbers e^(−Λd). The model states s as a number, since a field has no
  exponential.

A **law of a waiting time** is a finite mixture of finite sequences of pieces: with the listed
probabilities one of the sequences is taken, and its pieces are waited for one after another,
independently. The empty sequence is "no wait".

```lean
inductive WaitPiece (K : Type) : Type
  | fixed (d : K)
  | clock (rate : K)
  | cut (rate : K) (d : K) (surv : K)

abbrev WaitLaw (K : Type) : Type := FinDist K (List (WaitPiece K))

def none [One K] : WaitLaw K := FinDist.pure []
def fixed [One K] (d : K) : WaitLaw K := FinDist.pure [WaitPiece.fixed d]
def seq [Mul K] (l₁ l₂ : WaitLaw K) : WaitLaw K := l₁.bind fun p => l₂.map fun q => p ++ q
def mix [Mul K] {ι : Type} (d : FinDist K ι) (l : ι → WaitLaw K) : WaitLaw K := d.bind l

def WaitPiece.WF [Zero K] [One K] [Preorder K] : WaitPiece K → Prop
  | .fixed d => 0 ≤ d
  | .clock Λ => 0 < Λ
  | .cut Λ d s => 0 < Λ ∧ 0 < d ∧ 0 < s ∧ s < 1

def WaitLaw.WF [Semiring K] [PartialOrder K] (l : WaitLaw K) : Prop :=
  l.IsProb ∧ ∀ ps, l.Charges ps → ∀ p ∈ ps, p.WF
```

**[compiled]** in the library (`SafeAgents/Core/Wait.lean`, revised for ruling 38; the four
operations are in the namespace `WaitLaw`; `WaitPiece.mapK` and `WaitLaw.mapK`, the change of
scalars, are there too and map the durations with the other numbers).

- *Durations are numbers of the field K*, like probabilities and rates: over the real numbers
  any real d ≥ 0. Versions up to 2.3 had a whole number n of a model's time unit in the place
  of d (ruling 38 says how that came in). An example that computes over the rational numbers
  has rational durations.
- `seq` and `mix` of well-formed laws are well-formed, `none` is well-formed, and `fixed d` is
  well-formed for 0 ≤ d, in an ordered semiring (`IsOrderedRing K`).
  **[proved in the library]** (`WaitLaw.WF.seq`, `WaitLaw.WF.mix`, `WaitLaw.none_wf`,
  `WaitLaw.fixed_wf`; `Trial/Models/Discount.lean`).
- A sum of mixtures is a mixture of sums, so the laws built from pieces by sums and mixtures are
  exactly the type above.
- *How a race is written.* The triggered move has the probability s and the law `fixed c`; a
  move of clock i has the probability (λ_i/Λ)(1 − s) and the law `pure [cut Λ c s]`; without a
  triggered event the probabilities are λ_i/Λ and the law is `pure [clock Λ]`.
- *The number s occurs twice*: as a probability in the law of the next draw and inside the
  pieces. That the two agree is a named property of a state that is one race, not a law of the
  type: it is lost under sums and mixtures (the conformance review, item 5). The property
  *the race at x is stated coherently*: if a move from x has a law that contains a piece
  `cut Λ d s`, then the draws from x whose moves have the law `fixed d` have the total
  probability s in `pre x`. It is defined here in words only. That s stands for e^(−Λd) is a
  statement about the real numbers, like the fit of a factor (Section 2.7).
- *A rate that changes during the wait* is covered: with the rate λ₁ until the time d and λ₂
  afterwards, the law is the mixture of `[cut λ₁ d s₁]` with the weight 1 − s₁ and of
  `[fixed d, clock λ₂]` with the weight s₁.
- *Not in the family*: the race of two composite laws, for example the minimum of a sum of two
  clocks and a fixed time. **[checked]** by the mathematics review for the fixed time 1; other fixed
  times were not checked. It would be needed for a product of models without common steps.
  **Superseded (rulings 47 and 48, 11 December 2026):** the product that the user's model calls for
  is the *independent parallel evolution*, two models side by side on one time axis with a race
  between their events (ruling 47). Under ruling 48 the framework uses a fully general type of
  duration law (the user: "the framework must use a fully general type of duration law"): the type
  of laws is a parameter of the event game form, read through the weight (Section 2.7), and this
  finite family is one instance of it, so its closure under races is a result about the instance,
  not a requirement of the framework. The world time is part of the state (the models are acyclic),
  so the age of a pending wait is read from the state. Section 2.14 specifies the change of the
  core; plan task 2.19 has the task and the results about this family.
- *Also not in the family*: a random duration with another law, for example the first time at which
  a random motion crosses a threshold. (A threshold that a deterministic motion crosses is a fixed
  duration, any real d.) In a continuous model such a law is part of the pre-event kernel (Section
  2.13); under ruling 48 it is a law of the general type (for example in the instance of probability
  measures on [0, ∞)), and the finite family need not be extended for it.

### 2.4 The mean duration

Rates and durations are measured on the one time scale (ruling 38). The mean duration of a piece
is d for a fixed duration, 1/Λ for a clock, and 1/Λ − d s/(1 − s) for a cut clock (item 4 of
Section 2.2 with c = d).

```lean
def WaitPiece.mean [Field K] : WaitPiece K → K
  | .fixed d => d
  | .clock Λ => 1 / Λ
  | .cut Λ d s => 1 / Λ - d * s / (1 - s)

def WaitLaw.mean [Field K] (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map WaitPiece.mean).sum

theorem cut_mean_nonneg_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Λ d s : K}
    (hΛ : 0 < Λ) (hs : s < 1) :
    0 ≤ (WaitPiece.cut Λ d s).mean ↔ Λ * d * s ≤ 1 - s
```

**[proved in the library]** (`Trial/Models/Discount.lean`). So the mean of a cut clock is a
duration only under the condition Λ d s ≤ 1 − s, a link between three numbers of the model (the
mathematics review, item 10: Λ = d = 1, s = 9/10 gives −8; an example in the file). The true
value s = e^(−Λd) satisfies it (`exact_fit_mean_nonneg`, **[proved in the library]** over the
real numbers). In a generic field it is a named property of the model.

### 2.5 The law is attached to the whole move

The world model has one law of a waiting time for each move m = (x; e, y, a, x′): the law of the
time that the step takes, given where it starts, which event comes, what is done and where it
ends.

```lean
structure EventGameForm (S : GameSig) (X : Type) (K : Type) where
  info : S.M → X → S.B
  pre : X → FinDist K (S.E × X)
  land : S.E → X → S.A → FinDist K X
  hold : Move S X → WaitLaw K
  wp : S.E → X → Bool
  rank : X → ℕ

structure WF [PartialOrder K] : Prop where
  base : G.toBase.WF
  hold_wf : ∀ m, G.IsMove m → (G.hold m).WF

def DrawOnly : Prop :=
  ∀ m m', G.IsMove m → G.IsMove m' → m.src = m'.src → m.e = m'.e → m.y = m'.y →
    G.hold m = G.hold m'
```

**[compiled]** `base` stands for the clauses of today's `WF` that are not about discounting
(in the batch they are listed, as today). The type parameter `Rate` and the fields `disc` and
`occ` go.

- *The finest model* is the named special case `DrawOnly`: the law depends on the state and the
  draw only. The form of Version 1, which had the law per draw, is this case: `ofDraw` maps such
  a form to one of Version 2, with `ofDraw_drawOnly`. **[proved in scratch]**
- *An event of several sub-moves has one duration, and it sits on the move that ends the event*
  (the waypoint move): only that move knows the joint action and where the event lands. The
  sub-moves before it take no time.

```lean
def EventGameForm.InstantSubmoves [Semiring K] (G : EventGameForm S X K) : Prop :=
  ∀ m, G.IsMove m → G.wp m.e m.y = false →
    G.hold m = WaitLaw.none ∧ ∀ p, (G.pre m.dst).Charges p → p.2 = m.dst
```

**[compiled]** In words, two clauses: a move that does not end an event takes no time; and
every draw from the state that such a move reaches has that state as its pre-event state, so
that nothing happens between the sub-moves of one event.

This changes Version 1 and today's code, where the first draw of an event is the one that is
discounted. A form of today, whose event has the factor d on its first draw, is carried over by
putting the law on every move that ends the event. What then stays the same, and under which
conditions (the mathematics review of Version 2, items A7 and B1):

- **Linear values agree at the states between events**, for any contribution and any factor
  per move: so the kernel to the next waypoint, the capability of a state-set goal and of a
  sequence, and the kernel of the count. At a state inside an event the new value is d times
  the old one. This holds under three conditions:
  1. the law of an event is the same on all the moves that end it, that is, a function of the
     state at the start of the event and of the first draw only (today's design can express
     nothing else);
  2. the quantity collects only at moves that end an event;
  3. boundary values stand only at terminal states between events, or are 0 inside an event.

  **[checked]** by the mathematics review of Version 2 with its own scripts (300 random models for
  each case; no mismatch at 900 states between events and at 2421 states inside events).
- *Each condition is needed.*
  - Without 2: the event b₀ → mid → b₁ with the law `fixed 1`, the factor 1/2 and the contribution 1
    at the sub-move gives 1/2 today and 1 here (714 of 900 states differ).
  - Without 3: a play that ends inside the event with the boundary value 1 gives 1/2 today and
    1 here (332 of 900).
  - Without 1 there is nothing to compare. With `fixed 1` to p and `fixed 2` to q, each with
    the probability 1/2, and the factors 1/2 and 1/4 of the two durations, the weighted landing
    law is {p: 1/4, q: 1/8} here; a factor d on the
    first draw can only give {p: d/2, q: d/2}.
- *The new placement* is the one that ruling 20 gives: the sub-moves are the selection of the
  coarse actions, which happens before the time of the step passes. So what is collected at a
  sub-move is collected before the duration. No metric of the plan collects at sub-moves; a
  later one that does must say which it means.
- *`DrawOnly` and several sub-moves.* At the move that ends an event the source state is a
  state inside the event, which records the earlier sub-moves. So `DrawOnly` lets the duration
  of an event depend on the actions selected earlier in that event. This is weaker than
  condition 1, and than "the state and the event only" of ruling 20. `DrawOnly` is the named
  special case of the finest model for forms in which every event is one move. For forms with
  several sub-moves the special case is condition 1; it is defined here in words only.
- *`ofDraw` and several sub-moves.* `ofDraw` puts the law of a draw on every move of that draw.
  Applied to a form of Version 1 whose events have several sub-moves, it leaves the law on the
  first sub-move, and the result does not satisfy `InstantSubmoves`. It is the map for forms
  with one move per event. The map that moves the law to the moves that end the event is not
  written in Lean; it belongs to the batch.

### 2.6 The metric's side: a weight for every move

A metric brings a **weight function** δ on laws of waiting times, in mathematics
δ(l) = E[e^(−ωD)] for D with the law l. The weight of a move is δ of its law:

```lean
def weight (δ : WaitLaw K → K) : Move S X → K := fun m => δ (G.hold m)

def moveLawAt (w : Move S X → K) (σ : StatePolicy S X K) (x : X) : FinDist K (Move S X) :=
  (G.moveLaw σ x).reweight w

def stepAt (w : Move S X → K) (σ : StatePolicy S X K) : FinKernel K X X := fun x =>
  (G.moveLawAt w σ x).map Move.dst

def UnitWeight [PartialOrder K] (w : Move S X → K) : Prop :=
  ∀ m, G.IsMove m → 0 ≤ w m ∧ w m ≤ 1

theorem moveLawAt_isSubProb [PartialOrder K] [IsOrderedRing K] (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : G.UnitWeight w)
    (x : X) : (G.moveLawAt w σ x).IsSubProb

noncomputable def linValue [AddCommMonoid V] [Module K V] (w : Move S X → K)
    (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) : X → V :=
  G.toBase.linValue (fun _ => 1) σ (fun m => w m • cm m) (fun m => w m * κ m) cont

theorem linValue_eq [AddCommMonoid V] [Module K V] (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (x : X) :
    G.linValue w σ cm κ cont x
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLawAt w σ x).expect fun m => cm m + κ m • G.linValue w σ cm κ cont m.dst
```

**[proved in scratch]** (both theorems, and `stepAt_isSubProb`). σ is a policy that reads the
pre-event state (Section 3.2); `G.moveLaw σ x` is the law of one move without discounting;
`IsPolicyAtDraws` is the one notion of legality of this note (Section 3.4).

**The decision, and what it costs.** The machinery takes a weight w for every move, and the
world model's `hold` is read in one place, `weight`.

- With the law on the whole move, the weight is known only when the landing state is drawn. So
  the reweighting of the draw (`preAt`) goes, and `moveLawAt` reweights the finished move.
- The linear recursion needs no weight of its own: the value with the weight w is the value
  without discounting for the contribution w(m)·cm(m) and the factor w(m)·κ(m). This is option
  (c) of Section 9.1, item 1, of Version 1, with one wrapper (`linValue`) so that no metric
  multiplies by hand. `linValue_eq` is the defining equation in the form that the metrics use.
- On a form with the law per draw the two designs agree: every expectation of one move is the
  same (`ofDraw_expect`, **[proved in scratch]**; it needs a commutative semiring).
- A weight per move is also what an input at a skipped step is (Section 7.2): no further
  argument of the core is needed for it.
- Cost. The sub-probability lemmas get the hypothesis `UnitWeight w` over moves. The lemmas on
  the change of scalars get the hypothesis `∀ m, w′ m = φ (w m)`, which is simpler than a link
  between two weight functions. `Staged.linear`, `linConst`, `linKernel` lose their rate
  argument. What was compiled is this layer on the reviewer's port at the weight 1: the
  definitions, sub-probability, the defining equation, the agreement with the form per draw, and
  the capabilities of Section 5.
- *Not ported:* the lemmas on updates of a group, on tables and on choices by `min` and `max`.
  None of today's statements uses a property of the discount: each holds for the linear recursion
  with any contribution and factor per move, so the scaled arguments give it (the mathematics
  review of Version 2, item A1, which read the statements). That the value at the weight w is the
  value at the weight 1 with the scaled contribution and factor is the definition of `linValue`,
  and **[checked]** (900 cases, exact).
  - *The choice lemmas get a hypothesis.* With the weight per move the weight stands inside
    the choice. The value is today's, where the weight stands outside the choice, only if
    w ≥ 0 and the weight depends on the draw alone, as on a `DrawOnly` form (with w = −1:
    min(−1, −2) = −2 against −min(1, 2) = −1).
  - *A staged choice is a bound.* It chooses for each source state, and a policy reads the
    pre-event state. Where several states share a pre-event state, the staged `min` or `max` is
    not the value of one policy (6 of 1800 random cases). This is so today as well and is no
    effect of the weight per move.

### 2.7 The standard weight, and how a model's numbers fit a metric's

```lean
def WaitLaw.weightOf [CommSemiring K] (w : WaitPiece K → K) (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map w).prod

def WaitPiece.discount [Field K] (ω : K) (χ : K → K) : WaitPiece K → K
  | .fixed d => χ d
  | .clock Λ => Λ / (Λ + ω)
  | .cut Λ d s => Λ / (Λ + ω) * ((1 - s * χ d) / (1 - s))

def WaitLaw.discount [Field K] (ω : K) (χ : K → K) : WaitLaw K → K :=
  WaitLaw.weightOf (WaitPiece.discount ω χ)

def WaitLaw.length [Field K] (ω : K) (χ : K → K) (l : WaitLaw K) : K :=
  (1 - l.discount ω χ) / ω
```

**[compiled]** in the library: the first three in `SafeAgents/Core/Wait.lean`, `length` in
`Trial/Models/Discount.lean`. `weightOf w` is multiplicative: it gives a sequence the product and a
mixture the average of the weights, and `none` the weight 1. `discount ω χ` is the weight function
of a metric with the rate ω, where χ is the metric's *factor function*: χ d stands for e^(−ωd), the
factor of a wait of the duration d. (Versions up to 2.3 had one number γ here, the factor of a
model's time unit, and γⁿ where χ d stands now.)

- At ω = 0 with χ constant 1 every well-formed law has the weight 1
  (`WaitLaw.discount_zero_one`).
- Weights are not negative for ω ≥ 0 and a factor function with 0 ≤ χ d ≤ 1 for all d ≥ 0
  (`WaitLaw.discount_nonneg`). A clock has a weight of at most 1, and so has a fixed duration
  whose factor is at most 1.
- `length` is the discounted length of the wait; along a sequence the lengths add up with the
  earlier weights as factors (`WaitLaw.length_seq`). It is meant for ω ≠ 0: at ω = 0 the Lean
  term is 0, by the division by 0, and not the mean duration.
- The weight commutes with a change of scalars, for two factor functions that correspond
  under it (`WaitLaw.discount_mapK`).

**[proved in the library]** (the multiplicativity of `weightOf` and the four items;
`Trial/Models/Discount.lean`).

**One rate for each place of discounting, for all models of a modeller (ruling 20).** Over the
real numbers the factor function is defined by the rate:

```lean
noncomputable def expFactor (ω d : ℝ) : ℝ := Real.exp (-(ω * d))

theorem expFactor_zero (ω : ℝ) : expFactor ω 0 = 1
theorem expFactor_add (ω a b : ℝ) : expFactor ω (a + b) = expFactor ω a * expFactor ω b
```

**[proved in the library]** The function `expFactor ω` does not mention a model. So a metric is not
free to discount differently in two models of one modeller, and there is nothing to state for it:
both models are given the same rate and the same function. (With a time unit for each model,
Versions up to 2.3 needed a statement here: the tie of the two models' factors, `FactorsTied`. It is
withdrawn with the units.) The exact survival probability of a clock of rate Λ cut off before d is
the same function, `expFactor Λ d`.

In a generic field, which has no exponential, χ is a function supplied with the rate, and that
it stands for d ↦ e^(−ωd) is a hypothesis (`Discount.Fits`, Section 8.1, over the real
numbers).

- *What an example over the rational numbers states.* It needs χ at the durations that occur
  only. In the Round domain every round has the duration 1 (Section 2.11), and χ 1 is the
  paper's γ.
- *Sums of durations.* A function χ : K → K with χ 0 = 1 and χ (a + b) = χ a · χ b for all
  a, b ≥ 0 exists over the real numbers (`expFactor ω`). Over the rational numbers there are
  two only, the constant 1 and the function that is 1 at 0 and 0 elsewhere: χ 1 is an n-th
  power of the number χ (1/n) ≥ 0 for every n, and a rational number of this kind is 0 or 1.
  **[by hand]** So in a statement over a generic field the equation χ (a + b) = χ a · χ b is a
  hypothesis for the durations a and b that it concerns (Section 2.8), not a law of χ.
- *Both a clock and a fixed duration.* For rational ω ≠ 0 and d > 0 the number e^(−ωd) is not
  rational (Lambert's theorem on e^r for rational r ≠ 0). So an example over the rational
  numbers with a positive rate and a positive fixed duration at that rate is an approximation
  of a model over the real numbers, or it satisfies the relations of items 2 and 3 below,
  which are exact for another, irrational, duration.

**Where the rate and the factor function occur.** Discount rates are the metric's (ruling 27).
A general object takes a discount rule (`DiscountRule`, Section 8.1): for the robot and for
each human, at each state, a rate and its factor function. The weight of a move is computed
from the rate and the factor function at its start state, for the person whose quantity is
computed, and the duration law of the move. A pair of one rate and its factor function
(`Discount`) is one entry of such a rule; the paper's candidate has two, and its rule gives
the robot one and every human the other (`DiscountRule.paper`).

- The factor function χ is read by the pieces `fixed` and `cut`. The rate ω itself is read by
  the pieces `clock` and `cut`, and by `length`. In a model whose laws are made of `fixed`
  only, as in the Round domain, the rate does not occur.
- In the paper's candidate the capability of equation (1) reads the humans' entry, (ω_h, χ_h);
  so do GAC, IP, the count and PP, which are built from it. TP and LP read in addition the
  robot's entry, (ω_r, χ_r), for the sum of equation (4) (Section 6.6). Other candidates may
  read a different entry for each human, or for each state; all objects take the whole rule.
- Over the real numbers the rule fits if every factor function is d ↦ e^(−ωd) for its rate
  (`DiscountRule.Fits`). Across two models of one modeller the rule is the same (ruling
  20 (ii)): a rate that does not depend on the state is the same in both, and so is its factor
  function. How a rate that depends on the state relates at a coarse state to the rates at the
  finer states that it summarises is a consistency requirement for later (ruling 27,
  Section 2.1).

**The weight of a cut clock.** Write g for χ d. The weight is at most 1 exactly if
Λ s (1 − g) ≤ ω (1 − s), for ω ≥ 0 (`WaitPiece.discount_cut_le_one_iff`; with Λ = 1,
s = 9/10, ω = 1/10, g = 1/2 the weight is 5).
So `UnitWeight` for a standard weight is a link between the numbers of the model and those of
the metric.

1. *The exact values fit.* With g = e^(−ωd) and s = e^(−Λd) the weight is at most 1 for every
   ω ≥ 0, and the mean is not negative (`exact_fit_cut_le_one`, `exact_fit_mean_nonneg`).
2. *The algebraic form.* If ω b = Λ a for natural numbers a, b, the exact values satisfy
   s^a = g^b (`exact_fit_pow`). For rational rates such a, b always exist, so there are
   rational pairs (s, g) that satisfy this relation.
3. *The bound from the algebraic form, in every ordered field.* If s = t^p and g = t^q for some
   0 ≤ t ≤ 1, and ω p = Λ q, then the weight is at most 1:

```lean
theorem cut_discount_le_one_of_fit {ω Λ d s t : K} {χ : K → K} {p q : ℕ} (hω : 0 ≤ ω)
    (hp : (WaitPiece.cut Λ d s).WF) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hs : s = t ^ p) (hχ : χ d = t ^ q) (hlink : ω * p = Λ * q) :
    (WaitPiece.cut Λ d s).discount ω χ ≤ 1
```

   The link ω p = Λ q is needed: t = 1/2, p = q = 1, Λ = 10, ω = 1 gives 5/2 > 1/2
   (**[checked]**, the mathematics review).
4. *What stays an approximation.* A pair (s, g) of rational numbers that satisfies item 2 or 3
   is the exact pair of the duration −ln s/Λ, which is not rational for rational Λ ≠ 0 and
   0 < s < 1. A piece `cut Λ d s` over the rational numbers states a rational d, for the mean
   duration. So over the rational numbers the three numbers Λ, d and s of a cut clock are
   never exact together; over the real numbers they can be.
5. `UnitWeight` is a hypothesis of statements, not a law of the world model, so no world model
   is inadmissible because of a metric. It is sufficient and not necessary: at a race state the
   total discounted mass is (Λ + ω s g)/(Λ + ω) ≤ 1 even where the cut clock has a weight
   above 1 (**[checked]**, the mathematics review).

**[proved in the library]**: the criterion, the example with the weight 5, and items 1 to 3
(`Trial/Models/Discount.lean`).

No measure of the quality of a fit is specified.

### 2.8 When two laws count as the same

Literal equality of two laws is too fine: it separates two fixed durations in a row from their
sum, and a clock from the mixture "it survives the time d and starts afresh, or it rings
before" (the mathematics review, item 15). "The same weight under every multiplicative weight
function" (Version 1) separates them too. The equivalence proposed is that of the standard
weights, over the real numbers:

```lean
def WaitLaw.SameDiscount (l₁ l₂ : WaitLaw ℝ) : Prop :=
  ∀ ω : ℝ, 0 ≤ ω → l₁.discount ω (expFactor ω) = l₂.discount ω (expFactor ω)
```

**[compiled]** in the library (`Trial/Models/Discount.lean`; it is reflexive, symmetric and
transitive, `WaitLaw.SameDiscount.refl`, `.symm`, `.trans`). In words: the two waits have the same
discount factor at every rate. Two laws over another field are compared after the change of scalars
(`WaitLaw.mapK`) along its embedding into the real numbers.

- *What it means.* For a law whose cut clocks state the exact survival probabilities,
  `l.discount ω (expFactor ω)` is the expectation of e^(−ωτ) for the waiting time τ, its
  Laplace transform. Two probability laws on the non-negative numbers with the same Laplace
  transform are the same law (a standard theorem; it is not formalised here). So for such laws
  `SameDiscount` says that the two waits have the same distribution.
- *The two pairs.* It identifies both pairs of the first paragraph. The identities behind
  them hold in every field:

```lean
theorem fixed_seq_discount [Field K] (ω : K) {χ : K → K} {a b : K}
    (h : χ (a + b) = χ a * χ b) :
    ((WaitLaw.fixed a).seq (WaitLaw.fixed b)).discount ω χ = (WaitLaw.fixed (a + b)).discount ω χ

theorem clock_split [Field K] (ω : K) (χ : K → K) {Λ d s : K} (hs : s ≠ 1) :
    WaitLaw.discount ω χ ⟨[([.cut Λ d s], 1 - s), ([.fixed d, .clock Λ], s)]⟩
      = WaitLaw.discount ω χ (FinDist.pure [WaitPiece.clock Λ])
```

  **[proved in the library]** The first needs the equation χ (a + b) = χ a · χ b for the two
  durations (Section 2.7), which `expFactor ω` satisfies; the second holds for every χ. Over
  the real numbers they give `fixed_seq_sameDiscount` and `clock_split_sameDiscount`.
- `InstantSubmoves` and the clauses of the Round domain keep literal equality
  (`= WaitLaw.none`, `= WaitLaw.fixed 1`), which the images of the interpretation satisfy by
  definition.
- *Withdrawn with the time units:* `SameDiscountTied` and `SameDiscountReal`, the versions for
  two models with different units. On one time scale a wait of sixty seconds is the same law in
  every model.

### 2.9 The terminal hazard

Decision 11 speaks of "the count at the discount rate ω_h + λ_∂". Restated: a hazard that ends
the world at the rate λ acts on the kernels between waypoints, on capabilities and on counts as
a change of the weight function from (ω, χ) to (ω + λ, χθ). Here θ d = e^(−λd) is the
probability that the hazard does not strike within the time d, and χθ is the product of the two
functions. The change does not act so on the discounted length of a step (last item).

- *Piece by piece*: the probability that the hazard does not strike during a piece, times the
  weight at (ω, χ) of the piece's law given survival, is the weight of the piece at
  (ω + λ, χθ). Given survival, a fixed duration d stays d, a clock of rate Λ becomes one of
  rate Λ + λ, and a cut clock (Λ, d, s) becomes (Λ + λ, d, s · θ d).
  **[proved in the library]** (`hazard_piece`, in every field, for pieces with Λ + λ ≠ 0 and
  1 − s · θ d ≠ 0. Without these a division by 0 gives another value: for a clock of rate 1
  with λ = −1 and ω = 1 the left side is 0 and the right side 1.) Over the real numbers the
  product of the factor functions of ω and λ is that of ω + λ (`expFactor_mul`).
- *Law by law*: the same identity for sequences and for mixtures, whose weights are reweighted
  by the survival. **[checked]** by the mathematics review of Version 2 (8000 random laws, exact).
- *Move by move*: multiply the probability of every move by its survival probability, replace its
  law by the law given survival, and send the remaining mass to a new terminal state. Then kernels
  between waypoints, capabilities and counts at (ω, χ), at the old states, are those of the model
  at (ω + λ, χθ). **[checked]** with the law per draw by the mathematics review of Version 1 (60
  random models, exact), and with laws on whole moves by the mathematics review of Version 2 (2800
  states of random chains: the kernel to the next waypoint, the capability of a state-set goal and
  of two cells).
- *When the result is a form.* The survival probability depends on the whole move
  (x; e, y, a, x′). A form has two places for a probability: the law of the next draw, which
  depends on (x, e, y), and the landing law, which depends on (e, y, a, x′). So the hazard
  model is a form on the same states and pre-event states exactly if the survival probability
  is a product f(x, e, y) · g(e, y, a, x′) on every draw. Sufficient and not necessary:
  - `DrawOnly` (all of it goes into the law of the next draw);
  - a survival that depends on (e, y, a, x′) only, in particular where every pre-event state
    is reached from one state (all of it goes into the landing law). **[checked]** on 120
    random models, 840 states (exact).

  It can fail: two states share a draw with two landings, the four moves have the laws `fixed 1`,
  `fixed 2`, `fixed 2`, `fixed 1`, and θ 1 = 1/2, θ 2 = 1/4. The survival probabilities are 1/2,
  1/4, 1/4, 1/2, and for a product the two products across, 1/4 and 1/16, would be equal. The
  hazard model is then a form only on pre-event states that record the state they were reached
  from. **[one route]** for that construction.
- *The hazard move and waypoints.* Where the law of the next draw carries the survival, the
  move to the new state is a draw of its own and is no waypoint. Where the landing law
  carries it, the hazard is one more landing of the model's own draw and has the waypoint
  flag of that draw; "not a waypoint" cannot be asked (in the checks the new state received
  waypoint mass at 760 of 2800 and at 473 of 840 states). The statement then holds at the old
  states under this condition: the new state lies in no target and in no cell, and has Ψ = 0.
- *Further hypotheses.* Every capability is 0 at the new state (boundary value 0 there).
  `UnitWeight` holds at (λ, θ), or else the hazard move has negative mass. With the old laws
  in place of the laws given survival the statement fails (59 of 60 models). It does not
  extend to the discounted length of a step (4/21 against 2/7).

### 2.10 Summaries

When states are eliminated, a coarse move stands for a set of fine paths. Its law of the waiting
time is the mixture, over those paths, of the `seq` of their waits, with the conditional
probabilities of the paths as weights (division is needed). The family is closed under this:
the mixture is finite and there are no cycles, by the rank law.

- This is exact because the law is attached to the whole move, which fixes the landing state.
  **[checked]** by the mathematics review for the law attached to the pair of start and landing
  state (40 random models, three weight functions), and for the law attached to the coarse move,
  which fixes in addition the first draw and action, by the mathematics review of Version 2 (150
  random models, 2691 coarse moves, exact; without the landing state 929 of them fail). Only the
  waiting times were tested; what a summary does to the waypoint flags is not claimed here.
- Attached to the first fine draw only, as in Version 1, it is not exact: {t₂: 1/4, t₁: 1/2}
  against {3/8, 3/8} (the mathematics review, item 12).
- The conditional probabilities depend on the behaviour at the eliminated states (Section 1.3).

### 2.11 The Round domain, and products

- In the Round domain the move that ends a round has the law `fixed 1`, the sub-moves before it
  `none` (`toGame_hold_waypoint`, `toGame_hold_sub`, `toGame_hold_wf`, `toGame_instantSubmoves`,
  **[proved in scratch]** for the interpretation of Section 8.2, with no hypothesis).
- Every round of a model of the Round domain has the duration 1 on the one time scale
  (ruling 38): this is a clause of the interpretation (`toGame`, Section 8.2) and of the
  predicate `IsRound` (Section 8.3). The paper's factor per step, γ, is the factor of the
  duration 1: χ 1 for a factor function χ, and e^(−ω) for a rate ω over the real numbers. A
  domain whose rounds have another duration d is the same with `fixed d`; it is not specified
  here.
- Products exist for models with equal horizons only (ruling 5). The product has a move only
  where both components have one at the same stage, and the two laws agree there (`fixed 1` or
  `none`); it takes the law of the first. The kernel of a round of the product is
  δ(`fixed 1`) times the product of the kernels without discounting: the factor enters once, not
  twice. **[checked]** by the mathematics review (it uses only δ(`none`) = 1) and
  **[proved in scratch]** by the Lean review for the agreement of the laws, both with the law
  per draw. Outside the domain the choice "of the first" would be arbitrary; the true law, a
  race of two composite laws, is not in the family (Section 2.3). The product of models without
  common steps is the independent parallel evolution of ruling 47 (plan task 2.19). The
  sequential composition of models is not a product: attaching a model at the terminal states of
  another refines the boundary data of Section 8.7 (ruling 47).

### 2.12 What changes in the files

| Declaration (today) | After |
|---|---|
| `EventGameForm S X Rate K`; fields `disc`, `occ` | `EventGameForm S X K`; field `hold` on moves |
| `WF.disc_unit`, `WF.occ_nonneg`; `wfB`, `wfB_iff` with `[Enum Rate]` | `WF.hold_wf` over moves; the checker without `[Enum Rate]` (it needs `WaitLaw.wfB`, which the Lean review supplies) |
| `InstantSubmoves` (through `disc = 1`) | on `hold`, for the moves that do not end an event (Section 2.5) |
| `preAt ω x` | goes |
| `moveLawAt ω π x`, `stepAt ω π` | `moveLawAt w σ x`, `stepAt w σ`: reweightings of `moveLaw` |
| `moveLawAt_isSubProb`, `stepAt_isSubProb`, `stepAt_toFinsupp_isSubProb` | with the hypothesis `G.UnitWeight w`, and legality at the draws in place of `IsPolicy` (Section 3.4) |
| `moveLawAt_updateGroup`, `stepAt_updateGroup`, `stepAt_update`, `moveLawAt_charges` | w in place of ω; no hypothesis on w |
| `Staged.linear`, `linConst`, `linKernel`, `linValue`, `linKernel_rankDecreasing`, `linValue_eq`, `Staged.linear_step`, `Staged.linear_value` | without a rate; `linValue w` is the wrapper of Section 2.6 |
| `mapK`, `wf_mapK_iff` | `hold` is mapped by `WaitLaw.mapK`; `WaitLaw.wf_mapK_iff` and `isProb_map_iff` are new core lemmas |
| `moveLawAt_mapK`, `stepAt_mapK`, `linValue_mapK`, `Staged.linear_withChoice_step_mapK` | with weights w, w′ and `∀ m, w′ m = φ (w m)` |
| `moveWeight`, `pathWeight`, `PrefixWeightAgrees` and their `mapK` lemmas | take a state policy (they read the policy, not the rate) |
| `Power/Metrics.lean`: `gacBelow`, `gac`, `gacKernel`, `gacStaged`, `gacTable`, `gacMinOver`, `gacMaxOver`, `gacChoiceTable`, `seqKernel`, `seqConst`, `seqCap`, `capability` and their lemmas | w in place of ω; `seqKernel` and `seqCap` take legs (Section 5.3); `seqConst` takes boundary values by the number of cells passed (Section 7.2) |
| `Bridges/Mathlib.lean`: `stepAtPMF` | with `hw : G.UnitWeight w` and a state policy that is legal at the draws |
| `Examples/Toy.lean`: `disc`, `occ` | `hold` (`fixed 1` on the move that ends the event, `none` before); under `WaitLaw.discount 0 fun _ => 9/10` the same values at the states between events; inside the event the values carry the factor of the move that ends it (`gac` at `sL` and `sR`: 9/20 and 9/25, formerly 1/2 and 2/5) |
| `Trial/Power/Waypoints.lean`: `nextWaypointAt ω π`, `nextWaypointAt_eq` | `nextWaypointAt w σ`; the same equation |
| `Trial/Power/Round.lean`: `toGame F factor mass` and its statements | `toGame F` (Section 8.2); no hypotheses on `factor` and `mass`; `toGame_nextWaypointAt` with the factor δ(`fixed 1`) |
| `Trial/Power/Operations.lean`: `syncProd`; `IsRound.prod_nextWaypointAt` | `hold` of the first component; the statement without discounting |

Corrections of the counts of Version 1 (the Lean review, item 12): the fields `occ` are also
filled in `Trial/Power/Round.lean` and read in `Trial/Power/Operations.lean`; of the 141
declarations of `Core/Fin.lean`, 24 have no parameter `Rate`; the table of Version 1 named 32
declarations with a rate, not 27, and five of them change in substance (`EventGameForm`, `WF`,
`InstantSubmoves`, `mapK`, `wf_mapK_iff`).

### 2.13 Continuous models: the laws of motion (ruling 34)

Sections 2.1 to 2.12 concern the finite layer, in which only finitely many things can happen
next. In a *continuous model* the states form a continuum, for example positions and speeds, and
change between events. Such models belong to the measurable layer of plan Stage 7. Ruling 34
decides what the core reads of their laws of motion, which class of laws is built, and how the
other kinds enter. This section records the design. Nothing of it is in Lean yet, so it has no
snippets; what ruling 34 does not settle is marked as a proposal or as open.

**Between events nobody chooses.** A player chooses only at an event and holds its action until
the next one (plan Stage 7, pitfalls: control that acts continuously between events makes counts
degenerate). A held action may be a feedback law z ↦ a(z), a rule fixed at the event and read
continuously after it. The held actions are components of the state, so the evolution between
two events is fixed by the state at the first, up to chance.

**What the core reads (ruling 34 (1)).** The space X of states is standard Borel. The core reads
the laws of motion through two kernels and nothing else:

- the *pre-event kernel* κ(x; dτ, de, dy), a law on [0, ∞) × E × X: the joint law of the waiting
  time τ until the next event, the event's type e and the pre-event state y, the state just
  before the event. In the measurable layer it takes the place of the law of the next draw
  together with the law of the duration. The duration of a move (x; e, y, a, x′) is τ, and its
  law given the move is its law given (x, e, y): the action and the landing state come after
  the wait and depend on it only through y. So ruling 20 holds, the law is attached to the move;
  it is only no longer in the finite family of Section 2.3.
- the *occupation kernel* O(x; ds, dz), a measure on [0, ∞) × X with
  O(x; A × B) = E_x ∫_0^τ 1(s ∈ A) 1(X_s ∈ B) ds: the expected time that the state spends in B,
  at times in A after x, before the next event. It holds no rate. A metric with the rate ω reads
  O_ω(x; dz) = ∫ e^(−ωs) O(x; ds, dz). Only quantities that accumulate between events need it.
  One is long-term power added up over real time, ∫ e^(−ω_r t) 2^(−η P(x_t)) dt (plan decision 2,
  task 7.5), which reads the states passed between events.

Standard Borel spaces are asked because conditional laws are needed: the law of the wait given
the draw, above, and beliefs updated on observations (Section 7.3). Mathlib constructs them
(`ProbabilityTheory.Kernel.condKernel`, folder `Probability/Kernel/Disintegration/`) when the
conditioned component lies in a standard Borel space (`StandardBorelSpace`). A finite set of
modes times an open subset of ℝⁿ is standard Borel.

The plan already says that continuous time "enters only through κ" (plan 1062). It also names
occupation kernels, but stored with the model for each discount rate (plan 938–940), which
ruling 1 removed (Section 2.12). Here the occupation kernel is derived from the laws of motion,
or posited with them, and has no rate.

**Named properties** (asked by the statements that need them, as in Section 3.5; ruling 34 (1)
decides that there are such properties, and their form below is proposed):

1. *Measurability*: κ and O are measurable kernels (Mathlib's `ProbabilityTheory.Kernel`).
2. *Agreement of the two*: O(x; ds × X) = κ(x; (s, ∞) × E × X) ds. The time spent before the
   event, at times near s, is the probability that no event has come by s.
3. *Time consistency*: let M_s(x; dz) be the law of the state at time s on the event that no
   event has come before s (a sub-probability), so that O(x; ds, dz) = M_s(x; dz) ds. Then
   M_(s+t) = M_s M_t, and κ(x; (s + A) × B) = ∫ M_s(x; dz) κ(z; A × B) for measurable
   A ⊆ [0, ∞) and B ⊆ E × X. Cutting a wait at time s and continuing from the state reached then
   gives the same law. Refinement and splicing need this when a cut falls inside a wait
   (Sections 7.2 and 8.7).
4. *No accumulation of events*: almost surely there are only finitely many events in every
   bounded time.

M_s is the density of O in s, so O determines it for almost every s. Whether the core takes the
family M_s as a third kernel, or states time consistency for almost every s, is open (Stage 7).

**Termination.** In the measurable layer, too, every play ends after a bounded number of moves
(plan task 7.1). A continuous model in which the number of events in a bounded time has no bound
is cut after n events: the state counts events, and play ends at the n-th. Task 7.4 bounds the
error of such a cut for bounded metrics, under a terminal hazard or a time horizon. With either,
property 4 makes the probability of more than n events before the end, and so the error, tend
to 0 as n grows.

**Targets entered between events (proposal).** As in the finite layer, an event ends at a
waypoint and goals count at waypoints. A target that the state enters and leaves between two
events is therefore not reached. A modeller for whom entering a region should count gives the
model a guard on that region (below), so that the entry is an event. This ties the events of a
model to the targets of the modeller's goal sets, which are not part of the model (Section 1.2).
Whether that is acceptable, or a third kernel for the first entry into each target is needed
instead, is open.

**The class that is built (ruling 34 (2)).** Piecewise-deterministic Markov processes (Davis
1984, as cited in the plan), with players:

- states x = (q, z), with q in a finite set Q of modes, which holds the held actions and every
  discrete component, and z in an open set U ⊆ ℝⁿ;
- for each mode a vector field f_q : U → ℝⁿ, locally Lipschitz; with a held feedback law the
  field is z ↦ f(q, z, a(z)), and this composite must be locally Lipschitz; the flow φ_(q,t)(z)
  solves z′ = f_q(z) (Picard–Lindelöf) up to the exit from U;
- event intensities λ_(q,e) : U → [0, ∞), continuous, with Σ_e λ_(q,e) ≤ Λ;
- guards, closed sets: when the flow reaches the guard of a type e, an event of type e is forced;
  leaving U is a forced event too; ties between guards are broken by a fixed order (plan
  Stage 7, pitfalls);
- at an event, its mover chooses from its menu and a landing kernel gives (q′, z′), as in the
  finite layer;
- the data make the wait finite almost surely, for example through a clock component of z with a
  guard at the horizon.

From x = (q, z), let t* be the first time at which the flow reaches a guard or leaves U, and
H(t) = Σ_e ∫_0^t λ_(q,e)(φ_(q,s) z) ds. Then P(τ > t) = e^(−H(t)) for t < t*, and τ ≤ t*; given
τ = t < t*, the type is e with probability λ_(q,e)(φ_(q,t) z) / Σ_e′ λ_(q,e′)(φ_(q,t) z), and at
τ = t* it is the forced type; y = (q, φ_(q,τ) z); and M_s(x; ·) = e^(−H(s)) δ_((q, φ_(q,s) z))
for s ≤ t*, and 0 after t*.

The statement to be proved (task 7.3; proposed): these data give κ and O with properties 1 to 3,
and property 4 holds if, in addition, no forced event comes within a fixed time δ > 0 after any
event (then at most T/δ + 1 forced events fall in a time T, and the others are dominated by a
Poisson process of rate Λ). With f = 0 and no guards the class gives continuous-time Markov
chains, whose waits are the clocks of Section 2.3; task 7.2 relates the finite layer to the
measurable one.

The pinned Mathlib has existence of solutions (`Analysis/ODE/PicardLindelof.lean` and
`Analysis/ODE/ExistUnique.lean`), their uniqueness (`ODE_solution_unique_of_mem_Icc_right` and
its variants there), Grönwall's bound (`Analysis/ODE/Gronwall.lean`), abstract flows
(`Dynamics/Flow.lean`), and kernels with disintegration and the Ionescu-Tulcea theorem
(`Probability/Kernel/`). To be built: the flow up to the exit from U with its measurability in
(t, z), the survival function, measurable first times of reaching closed guards, and the two
kernels.

**Stochastic differential equations (ruling 34 (3)).** The pinned Mathlib has Brownian motion
(`Probability/BrownianMotion/`) and the Kolmogorov–Chentsov condition
(`Probability/Process/Kolmogorov.lean`), but no stochastic integral, so a solution of
dZ = b(Z) dt + Σ(Z) dW cannot be constructed. A model whose state moves by diffusion between
events is admitted as an *assumed kernel*: it posits κ and O with properties 1 to 4, without
constructing them. Every statement proved from the properties holds for it. That the posited
kernels are those of the equation is the modeller's assumption, which no proof checks. A
constructor follows only when the libraries support it (plan task 7.6). This changes plan
Section 2.4, which admits diffusions "only at the very end": they are admitted at Stage 7 as
assumed kernels, and only their construction waits.

**Other laws of motion.** No class of its own is built for any other kind (ruling 34 (2)).

- Partial differential equations, stochastic or not (fields such as a temperature or the
  density of a crowd), enter by spatial discretisation (the method of lines), which gives a
  model of finite dimension: in the class above, or as an assumed kernel if it is stochastic.
  Such a model may be a modeller's finest model, and so the analyst's finest model, which is
  treated as reality (ruling 25). This is ruling 34 (4). The interface would admit a state of
  infinite dimension in principle, since a separable Banach space is standard Borel; none is
  built or planned.
- Differential-algebraic equations of index 1 (z′ = f(z, w), 0 = g(z, w), with ∂g/∂w
  invertible): the modeller solves the constraint, w = h(z), and gives the ordinary equation
  z′ = f(z, h(z)). Proposed.
- Equations of higher index, and stochastic differential-algebraic equations: not provided; they
  enter after reduction by the modeller or as assumed kernels. Proposed.
- Delay equations: approximated by a chain of k intermediate stages, which adds k components to
  the state, or entered as assumed kernels. Proposed.
- Right-hand sides that jump with the state (switching, dry friction): switches between modes at
  guards, that is events. Sliding along a switching surface (Filippov solutions) is excluded.
  Proposed.

**Status.** Decided (ruling 34): the core reads continuous laws of motion only through κ and O,
on standard Borel spaces, under named properties; the piecewise-deterministic class is the only
one built for now; diffusions enter as assumed kernels; partial differential equations enter by
spatial discretisation. Set in the plan: the measurable layer with bounded plays (task 7.1), the
error bounds of cuts (task 7.4), long-term power over real time (decision 2). Proposed: the form
of properties 1 to 4, the sufficient condition for property 4, guards for targets, and the routes
for the other kinds of equation. Open: whether M_s becomes a third kernel; whether guards for
targets are acceptable. Nothing in this section is compiled or proved.

**What changes in the plan** (in the batch; Section 10.2 has the row):

- Section 2.4 (plan 210–211): diffusions are admitted as assumed kernels at Stage 7, and only
  their construction waits for the libraries; partial differential equations enter by spatial
  discretisation; no other class is built.
- Section 5.1, the entry for κ (plan 935–941), and plan 1062: the core reads κ and the occupation
  kernel O, which has no rate, on standard Borel spaces.
- Stage 7: task 7.1 asks standard Borel spaces and the named properties; task 7.3 builds the
  class above and proves the statement above; task 7.6 adds the construction of diffusions,
  which are admitted as assumed kernels from task 7.1 on.

### 2.14 A general type of duration law; the world time in the state (ruling 48)

The user, 11 December 2026: "the framework must use a fully general type of duration law. the
current world time can easily be assumed part of the state since models are acyclic anyway." This
section specifies the change of the core that follows. It was checked independently on 12 December
2026, with the corrections applied here, and entered the library on 12 December 2026 through the
gate, as the core batch of Checkpoint 2 (plan task 2.19 (a)): `Trial` and `Audit` are unchanged and
pass, and the statements of the core for the finite family are unchanged (all 1246 declarations
compared in the check).

**The type of laws is a parameter.** The event game form takes the type `D` of the laws of waiting
times as a parameter, with the finite family of Section 2.3 as the default:

```lean
structure EventGameForm (S : GameSig) (X : Type) (K : Type) (D : Type := WaitLaw K) where
  ...
  hold : Move S X → D
  ...

def weight (δ : D → K) : Move S X → K := fun m => δ (G.hold m)
```

So `EventGameForm S X K` still means the form with the finite family, and every file that writes it
is unchanged. A metric reads a law only through a weight function `D → K`, as before (Section 2.6);
the machinery reads only the weights of moves, `w : Move S X → K`, and is generic in `D`
(`Core/Fin.lean` up to the change of scalars, with `Staged.value_map`; `Power/Metrics.lean` except
its six `_mapK` lemmas).

**What the core asks of `D`.** Two classes, each asked only by the statements that use it:

```lean
class NoWait (D : Type) where
  noWait : D

class WaitWF (D : Type) where
  WF : D → Prop
```

- `WF.hold_wf` reads `WaitWF.WF (G.hold m)`; the checker `wfB` and the instance `Decidable G.WF` ask
  `[DecidablePred (WaitWF.WF : D → Prop)]`; the twelve statements that assume `G.WF` ask `[WaitWF
  D]`, and so does `PrefixWeightAgrees`.
- `InstantSubmoves` reads `G.hold m = NoWait.noWait` and asks `[NoWait D]`, no order on `K`:
  `toGame_instantSubmoves` of `Trial/Power/Round.lean` holds over a semiring. With one class for
  both fields, whose instance for the finite family needs `[PartialOrder K]` (for `WaitLaw.WF`),
  that statement does not elaborate over a semiring **[checked]** (a Lean experiment with such a
  class).
- The finite family is an instance of both: `noWait` is `WaitLaw.none` (over `[One K]`), `WF` is
  `WaitLaw.WF` (over `[Semiring K] [PartialOrder K]`), and well-formedness is decidable over a
  linear order through `WaitLaw.wfB_iff` (`WaitLaw.decWaitWF`). The equations `WaitLaw.noWait_eq`
  and `WaitLaw.waitWF_iff` hold by definition.

**The world time in the state (ruling 48 (b)).** A named predicate, outside well-formedness:

```lean
def TimeInState [Sub K] (fixed : K → D) (t : X → K) : Prop :=
  ∀ m, G.IsMove m →
    (G.wp m.e m.y = true → G.hold m = fixed (t m.dst - t m.src)) ∧
    (G.wp m.e m.y = false → t m.dst = t m.src)
```

`t x` is the time at the state `x`; the law of every move that ends an event is the fixed duration
from its source to its landing state (`fixed` is `WaitLaw.fixed` for the finite family), and a
sub-move leaves the time unchanged. Under `InstantSubmoves` a sub-move has the law `NoWait.noWait`,
for the finite family `WaitLaw.none`, which is not `WaitLaw.fixed 0`; the fixed duration on every
move would, with `InstantSubmoves`, exclude every form of the finite family with a sub-move (the
toy, the Round domain) **[proved in scratch]**. A model is brought into this form by splitting its
states by the times at which they are reached and its moves by their durations: the toy reaches
`lose` at the times 1 and 3 and has no time function without the split **[proved in scratch]**. The
age of a pending wait is then the current time minus the time at which the wait began, read from the
state. A law that is not a finite mixture of fixed durations gives, with the time in the state,
infinitely many successor states; such a model belongs to the measurable layer, whose pre-event
kernel κ(x; dτ, de, dy) already carries a fully general law of the wait (Section 2.13). A form of
the finite layer has a refinement with the time in the state that is again a form of the finite
layer exactly when the law of every move is a finite mixture of fixed durations (for the finite
family: every charged sequence consists of `fixed` pieces); the models are acyclic (the rank law)
and every state has finitely many moves, so the refined states reached from one start state are
finitely many. `TimeInState` does not say that the time does not decrease; for the finite family
`G.WF` gives it (`fixed d` is well-formed only for `0 ≤ d`).

**Instances.**

- *The finite family* (Section 2.3), for exact arithmetic over an ordered field; the change of
  scalars (`mapK`, `wf_mapK_iff` and the transfer lemmas) is defined for it.
- *Probability measures on [0, ∞) over the real numbers* (`SafeAgents/Bridges/Mathlib.lean`):
  `NoWait (ProbabilityMeasure ℝ≥0)` is the point mass at 0, every measure is well-formed, and the
  standard weight of a metric with the rate ω is the Laplace transform, `laplaceWeight ω μ = ∫ e^(−ω
  t) dμ(t)`, with `laplaceWeight_fixedWait` (a fixed duration d has the weight e^(−ω d)),
  `laplaceWeight_noWait` (weight 1), `laplaceWeight_nonneg`, `laplaceWeight_le_one` (for ω ≥ 0),
  `laplaceWeight_zero` (weight 1 at the rate 0) and `EventGameForm.laplaceWeight_unitWeight` (for
  ω ≥ 0 the weights of the moves are unit weights). For ω < 0 a transform that diverges has the
  value 0 in Lean (the Bochner integral of a function that is not integrable). **[proved in the
  library]**
- The standard weight `WaitLaw.discount ω (expFactor ω)` of a well-formed law of the finite family
  over the real numbers is the Laplace transform of its measure (a fixed duration is a point mass, a
  clock an exponential law, a cut clock `cut Λ d s` the conditional law of an exponential time on
  [0, d), a sequence the convolution of its pieces, a mixture the mixture) exactly when every cut
  piece carries the exact survival probability s = e^(−Λd): the measure of a cut piece does not
  involve s, and for ω > 0 and d > 0 its discount Λ/(Λ + ω) · (1 − s e^(−ωd))/(1 − s) is strictly
  increasing in s (its derivative in s is Λ/(Λ + ω) · (1 − e^(−ωd))/(1 − s)²) **[checked]**
  (numerical quadrature). That is part of the relation of the finite layer to the measurable one
  (plan task 7.2). Not stated in Lean yet.

**The product of plan task 2.19 (b) (proposal; nothing proved in Lean).** For two forms with the
time in the state whose dynamics (pre-event kernel, landing kernel, laws) read only their own
component: from the product state, the component that moved last draws its next event (both at the
start); the component whose event comes first moves, and the other's draw stays pending in the
product state. Nothing of the product reads the pending draw: not the information maps, and not the
state policies, the staged choices (`withChoice`, `gacMinOver`, `gacMaxOver`) or the ambiguity
movers, which read the whole state; a product with an ambiguity mover and two states that differ
only in the pending draw does not satisfy `AmbiguityObservesState` as defined, and the views and
metrics that assume it need a version up to the pending draw. The movers of one component may
observe the other component's state at its last event and its time. Then the joint law of the two
streams of events is the law obtained by drawing the other's next event afresh, given its age, after
every event (ruling 48 (b)), also when the movers observe the other component; without observation
it is the law of the two forms run independently and merged by time **[checked]** (an exact
computation on two forms with fixed durations and ties, and 10⁶ draws of a fixed duration against a
clock; a construction in which the loser forgets its age gives another law). The race reads the time
of each component's next event when that event is drawn: the pre-event state of the first draw of an
event records the time of the event; under condition 1 of Section 2.5 the duration of an event is a
function of the state at its start and of its first draw, and the time of the state advances on the
move that ends the event (`TimeInState`). Forms in which every event is one move satisfy this with
the time of the pre-event state equal to the time of the event. The start states carry the same
time; the time of the product is that of its last event, and a pending draw is never earlier, so
every product move has a duration ≥ 0. Over the finite layer the product is a finite form, since a
pending draw is one of finitely many, and the sum of the two ranks is a rank. Ties need an order of
the components or one joint sub-move (task 2.19 (b)); with observing movers the law depends on the
order, and a component whose last move did not end an event moves first (no event of the other comes
between the sub-moves of one event). Between its events a component is at the state at its last
event: a mover of the other component who observes it then sees that state, not one between the two
events, which the finite layer does not represent. For forms whose every law is one clock whose rate
depends on the source state only, the product needs neither the time nor a pending draw: the race of
two clocks is a clock of the rate Λ¹ + Λ², the winner is component i with the probability
Λ^i/(Λ¹ + Λ²), and the loser's remaining wait is again its clock **[checked]** (exact integrals).
The condition on the rate is needed: if the two moves of a state have clocks of the rates 1 and 3,
each with the probability 1/2, against a clock of the rate 2, then after the other component's event
the pending move is the slow one with the probability 5/8, not 1/2.

**Results that stay with the finite family** (plan task 2.19 (a), by hand, checked independently):
its closure under races, and what a closed family over a field without an exponential needs. They
are results about one instance, not requirements of the framework.

**What changed in the files**:

| Declaration | Change |
|---|---|
| `EventGameForm S X K` | `EventGameForm S X K D`, `D := WaitLaw K` by default; `hold : Move S X → D` |
| `weight` | `δ : D → K` |
| `WF.hold_wf`, `wfB`, `wfB_iff`, `Decidable G.WF` | through `WaitWF`; the checker asks decidability of `WaitWF.WF` |
| statements with `hG : G.WF` (12), `PrefixWeightAgrees` | ask `[WaitWF D]` |
| `InstantSubmoves` | `NoWait.noWait` in place of `WaitLaw.none`; asks `[NoWait D]` in place of `[One K]` |
| `TimeInState` | new named predicate |
| `NoWait`, `WaitWF`, the two instances of the finite family, `WaitLaw.noWait_eq`, `WaitLaw.waitWF_iff`, `WaitLaw.decWaitWF` | new, in `Core/Wait.lean` |
| `Core/Fin.lean` up to the change of scalars, and `Staged.value_map`; `Power/Metrics.lean` except its six `_mapK` lemmas | generic in `D` (variables and binders; `Staged.value_map` in two law types `D`, `D'`) |
| `mapK`, `wf_mapK_iff`, the `_mapK` lemmas | unchanged, for the finite family |
| `EventGameForm.stepAtPMF` | generic in `D`, with `[WaitWF D]` |
| `Bridges/Mathlib.lean` | the instances for `ProbabilityMeasure ℝ≥0`, `ProbabilityMeasure.fixedWait`, `laplaceWeight` and its six lemmas |
| `Trial/`, `Examples/`, `Audit/` | unchanged |

### 2.15 The amendment of ruling 76 (14 December 2026)

Ruling 76 (question K1 of Checkpoint 2): two results of the Stage 2 tests enter the second core
batch before the freeze, and every file is checked again through the gate. This section specifies
the change before the code (plan rule 35). The code changes in the two core files and in the two
trial files that the additions come from; the other files that use the changed declarations stay
as they are, up to dated comments (`Trial/Examples/Grid.lean`, `SafeAgents/Mind/Belief.lean`). No
statement changes its form beyond two optional arguments of `reachableStates` and the two
implicit arguments that its three lemmas take for them.

**(a) Memory for a given set of movers** (from `SafeAgents/Aspiration/Rule.lean`, plan task 2.16).
`GameSig.withMemory S Mem mems` pairs every action of every mover with every memory of `mems`, so
a form over it with a charged chance draw is well formed only if `mems` has one element (the
finding `GameSig.withMemory_not_wf`). The variant pairs only the actions of the movers in `who`:

```lean
@[reducible] def GameSig.withMemoryFor (S : GameSig) (who : S.M → Bool) (Mem : Type)
    [DecidableEq Mem] (mems : List Mem) (μ₀ : Mem) : GameSig :=
  { S with
    A := S.A × Mem
    decA := inferInstance
    menu := fun e b =>
      if who (S.owner e) then (S.menu e b).product mems else (S.menu e b).map fun a => (a, μ₀) }

theorem GameSig.withMemoryFor_menu_length (S : GameSig) (who : S.M → Bool) (Mem : Type)
    [DecidableEq Mem] (mems : List Mem) (μ₀ : Mem) (e : S.E) (b : S.B)
    (h : who (S.owner e) = false) :
    ((S.withMemoryFor who Mem mems μ₀).menu e b).length = (S.menu e b).length

def Move.forgetMem {who : S.M → Bool} {Mem : Type} [DecidableEq Mem] {mems : List Mem}
    {μ₀ : Mem} (m : Move (S.withMemoryFor who Mem mems μ₀) (X × Mem)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a.1, m.dst.1⟩
```

The three move unchanged into `Core/Fin.lean`: the first two beside `GameSig.withMemory`, the
third after `Move`. The trial keeps the finding (`GameSig.withMemory_menu_length`,
`GameSig.withMemory_not_wf`, whose comment points at the core's variant) and `writeMem` and
`MemRule`, now on the core's variant.

**(b) The remedy of L15** (from `Trial/Examples/EvalRemedy.lean`, plan task 2.17;
`notes/design-examples.md`, Section 8.1). On the grid of 2,440 states the test of L15 applied on
both counts: `reachableStates` does not evaluate in the kernel (its sort `List.mergeSort` is
defined by well-founded recursion), and the lookups dominate the table. The trial's remedy passed
the test; it enters `Core/Eval.lean` and `Core/Fin.lean` as proposed in that file's header.

*The table* (`Core/Eval.lean`, section `Table`). `tableValue` stays the evaluator of the agreement
lemmas, that is, the specification; a table on a binary trie of buckets is added, with its
agreement for every key and every number of bits:

```lean
inductive Trie (α : Type) where
  | nil
  | node (b : List α) (l r : Trie α)

def Trie.ins (a : α) : ℕ → ℕ → Trie α → Trie α     -- file `a` under the key `k`, `d` bits of it
def Trie.bucket : ℕ → ℕ → Trie α → List α          -- the bucket of the key `k`, `d` bits of it
theorem Trie.bucket_ins_self (a : α) : ∀ d k (t : Trie α),
    (t.ins a d k).bucket d k = a :: t.bucket d k
theorem Trie.bucket_ins (a : α) : ∀ d k k' (t : Trie α),
    (t.ins a d k).bucket d k' = a :: t.bucket d k' ∨ (t.ins a d k).bucket d k' = t.bucket d k'

def lookT (bot : X → β) (key : X → ℕ) (d : ℕ) (t : Trie (X × β)) (y : X) : β :=
  lookupD bot (t.bucket d (key y)) y
theorem lookT_ins (bot : X → β) (key : X → ℕ) (d : ℕ) (x : X) (v : β) (t : Trie (X × β))
    (y : X) :
    lookT bot key d (t.ins (x, v) d (key x)) y = if y = x then v else lookT bot key d t y
def tableTrie (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ) :
    List X → Trie (X × β)                          -- the entries of `tableFix`, filed by key
def tableValueT (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ) (xs : List X)
    (x : X) : β :=
  lookT bot key d (tableTrie F bot key d xs) x
theorem lookT_tableTrie (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ) :
    ∀ xs, lookT bot key d (tableTrie F bot key d xs) = lookupD bot (tableFix F bot xs)
theorem tableValueT_eq (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ)
    (xs : List X) : tableValueT F bot key d xs = tableValue F bot xs
```

An example evaluates `tableValueT` and rewrites with `tableValueT_eq` into the agreement lemmas
(`tableValue_eq`, `linTable_eq`, `Staged.table_eq`, `gac_eq_table` and the others); no variant of
`linTable` or `gacTable` on the trie is added. With `key = rank` the buckets are the rank layers;
with a key injective on the listed states each bucket holds one entry (a search tree of depth
`d`); `d = 0` gives back the present list.

*The listing* (`Core/Eval.lean`, section `Reach`). The search frontier by frontier with a sort
gives way to a search by rounds of decreasing rank, a structural recursion on the fuel
`rank x₀ + 1`: each round lists the pending states of its rank and adds their successors not yet
seen to the pending states, so the output is in decreasing rank without a sort. The seen states are
kept in a trie. (The rounds of the search are not those of the Round domain.)

```lean
variable {X : Type} [DecidableEq X] (succ : X → List X) (rank : X → ℕ) (key : X → ℕ) (d : ℕ)

def addNew : Trie X → List X → List X × Trie X     -- the states not seen, each once; the seen set
def rounds : ℕ → List X → Trie X → List X
  | 0, _, _ => []
  | n + 1, p, s =>
      let now := p.filter fun y => rank y = n
      let r := addNew key d s (now.flatMap succ)
      now ++ rounds n (p.filter (fun y => rank y ≠ n) ++ r.1) r.2
def rankSearch (x₀ : X) : List X :=
  rounds succ rank key d (rank x₀ + 1) [x₀] (Trie.nil.ins x₀ d (key x₀))
def ClosedL : List X → Prop                        -- every successor of a listed state is listed
  | [] => True                                     -- later and has a lower rank
  | x :: xs => (∀ z ∈ succ x, z ∈ xs ∧ rank z < rank x) ∧ ClosedL xs
def Seen (s : Trie X) (y : X) : Prop := y ∈ s.bucket d (key y)

theorem rankSearch_nodup (x₀ : X) : (rankSearch succ rank key d x₀).Nodup
theorem start_mem_rankSearch (x₀ : X) : x₀ ∈ rankSearch succ rank key d x₀
theorem rankSearch_closed (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ : X) :
    ClosedL succ rank (rankSearch succ rank key d x₀)
theorem mem_rankSearch (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ y : X) :
    y ∈ rankSearch succ rank key d x₀ ↔ Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y
```

with the lemmas they rest on: `seen_ins`, `addNew_cons_of_seen`, `addNew_cons_of_not_seen`,
`addNew_spec`, `addNew_nodup`, `closedL_append`, `ClosedL.mem`, `rounds_next_rank`,
`rounds_sound`, `rounds_complete`, `rounds_closed`, `rounds_rank`, `rounds_nodup`. Removed from
the section, with nothing outside the two core files that uses them **[checked]** (a search of
`SafeAgents/`, `Trial/` and `Audit/`): `reachNew`, `reachAux`, `reach`, `reachSorted`,
`mem_reachNew`, `subset_reachAux`, `reachAux_sound`, `reachAux_closed`, `mem_reach`,
`reach_closed`, `mem_reachSorted`, `reachSorted_closed`, `reachSorted_pairwise`,
`sorted_closed_tail`.

*For a game form* (`Core/Fin.lean`, section `Reachable`):

```lean
def reachableStates (G : EventGameForm S X K D) (x₀ : X) (key : X → ℕ := fun _ => 0)
    (d : ℕ := 0) : List X :=
  rankSearch G.succStates G.rank key d x₀

theorem closedB_of_closedL (G : EventGameForm S X K D) :
    ∀ L : List X, ClosedL G.succStates G.rank L → G.closedB L = true
theorem mem_reachableStates {G : EventGameForm S X K D} (hG : G.RankLaw) {key : X → ℕ} {d : ℕ}
    (x₀ y : X) : y ∈ G.reachableStates x₀ key d ↔ Relation.ReflTransGen G.Succ x₀ y
theorem closedB_reachableStates {G : EventGameForm S X K D} (hG : G.RankLaw) {key : X → ℕ}
    {d : ℕ} (x₀ : X) : G.closedB (G.reachableStates x₀ key d) = true
theorem Staged.table_eq_reachable {G : EventGameForm S X K D} (hG : G.RankLaw) {β γ δ : Type}
    {T : Staged G β γ δ} (hT : T.Local) (bot : X → β) {key : X → ℕ} {d : ℕ} (x₀ x : X)
    (hx : Relation.ReflTransGen G.Succ x₀ x) :
    tableValue T.step bot (G.reachableStates x₀ key d) x = T.value bot x
theorem reachableStates_nodup (G : EventGameForm S X K D) {key : X → ℕ} {d : ℕ} (x₀ : X) :
    (G.reachableStates x₀ key d).Nodup
```

`closedB_of_closedL` replaces `closedB_of_sorted`, which asked the rank law, a list sorted by
decreasing rank and closed under successors; the new lemma needs no rank law, since `ClosedL`
carries the ranks. `mem_reachableStates`, `closedB_reachableStates` and `Staged.table_eq_reachable`
keep their statements, now for every key and every `d`; the two are implicit, so every present call
(`SafeAgents/Examples/Toy.lean`, `Trial/Examples/Grid.lean`, `SafeAgents/Mind/Belief.lean`,
`SafeAgents/Mind/Code.lean`) stays valid with the defaults. `reachableStates_nodup` is new. The
order within a rank may differ from that of `reachSorted`; no statement reads it. With the defaults
the seen set is one list, as in the present search, and the listing evaluates in the kernel
**[checked]** (on the toy model, by `decide +kernel`, in a scratch file).

*The trial file.* `Trial/Examples/EvalRemedy.lean` keeps what is not in the core: the key `code`,
the grid checks `grid_reach_eq_states`, `grid_closed`, `grid_gac_start` and `grid_small_gac`,
rewritten against the core's names (`reachableStates (code 40) 12` for `reachByRank`,
`tableValueT_eq` for the variants), and the measurements in its header. Its other declarations go:
the trie, the table and the listing with their lemmas move to the core under the same names (without
the namespace `EvalRemedy`); `reachByRank` is now `reachableStates`, and `closedB_reachByRank`,
`mem_reachByRank`, `reachByRank_nodup`, `start_mem_reachByRank` are covered by
`closedB_reachableStates`, `mem_reachableStates`, `reachableStates_nodup`,
`start_mem_rankSearch`; `mem_reachByRank_iff` (agreement with `reachableStates` as a set) is void;
`Staged.tableT_eq_reachByRank` and the variants `linTableT`, `linTableT_eq`,
`linTableT_eq_linSolve`, `gacTableT`, `gacTableT_eq`, `gac_eq_tableT`, `gac_eq_reachByRank` are
`tableValueT_eq` followed by a lemma of the core.

**Cost** (the proposal's estimate): about 330 lines in place of about 160, no new axiom, no
`sorry`; the proofs take under a second; an example that wants speed chooses a key and a number of
bits.

**Result** (14 December 2026; applied as specified; through the gate).
`lake build`, `lake build Trial Audit` and `scripts/audit.sh` pass; no `sorry` and no axiom was
added (the trial files keep their 123 `sorry`), and the audit reaches only `propext`,
`Classical.choice` and `Quot.sound` (1599 constants in `SafeAgents.*`, before 1498; 2232 in the
audited modules of `Trial.*`, before 2391). In the index of the source text the main library has 694
declarations (before 669), the core 541 (before 516): 38 added (34 from `EvalRemedy.lean`, with the
two constructors of `Trie` besides, the three of (a), and `reachableStates_nodup`) and 15 removed
(the 14 of section `Reach` and `closedB_of_sorted`). `EvalRemedy.lean` keeps 5 of its 53
declarations; of the 48 others 34 are in the core and 14 are covered by it, as listed above. Lines:
`Core/Eval.lean` 356 → 566 (the trie and the table 92, the listing 253 in place of 145),
`Core/Fin.lean` 1657 → 1687 (26 for (a)); `EvalRemedy.lean` 577 → 100. **[measured]** The file
`EvalRemedy.lean` takes 70 s in the build (in the trial 90 to 110 s), and the kernel listing of the
2,440 states 23 s net of the imports (one run; in the trial 26 to 50 s).

## 3. Joint policies (rulings 4, 12, 17, 18)

### 3.1 The mathematics

The modeller believes, for each aim of each human (Section 5.3) and once without any condition,
one **joint policy of the believed players**, that is of all players except the modeller's own
movers:
π_H(g_h) and π⁰_H (ruling 22). At an event it is one law of the joint action of those who select
there, given the tuple of their information states, "the product of all the information states"
(ruling 12). It reads nothing else of the state.

There is no difficulty in this. In a discrete model an action stands for a partial strategy on
the finer level; at the discrete time point the players select such actions, and what they learn
and do during the step is inside the actions and the landing (ruling 18). "Simultaneous" is about
the selection only. In a coarse model the selection may be correlated, because the model may not
resolve the means by which the agents correlate; only in the analyst's finest model must it be
uncorrelated (Section 3.5).

*Example.* Two humans, each with the actions L and R. The believed joint policy gives (L, L) the
probability 1/2 and (R, R) the probability 1/2. Each human chooses L half of the time, and the
law is not a product.

### 3.2 The type: what a joint policy reads holds by construction

```lean
abbrev StatePolicy (S : GameSig) (X K : Type) : Type := S.E → X → FinDist K S.A

abbrev InfoPolicy (S : GameSig) (K : Type) : Type := S.E → (S.M → Option S.B) → FinDist K S.A

def infoTuple (grp : S.M → Bool) (y : X) : S.M → Option S.B :=
  fun i => if grp i = true then some (G.info i y) else none

def liftInfo (grp : S.M → Bool) (τ : InfoPolicy S K) : StatePolicy S X K :=
  fun e y => τ e (G.infoTuple grp y)

def StatePolicy.ReadsInfo (G : EventGameForm S X K) (grp : S.M → Bool)
    (σ : StatePolicy S X K) : Prop :=
  ∀ e, grp (S.owner e) = true → ∀ y y',
    (∀ i, grp i = true → G.info i y = G.info i y') → σ e y = σ e y'
```

**[compiled]**

- A believed joint policy is an `InfoPolicy`: for an event, a law of the action given the tuple
  of the information states of the group (`none` for the movers outside it).
- The machinery of the core is defined on a `StatePolicy`, which reads the pre-event state. A
  profile of individual policies lifts to one (`G.lift π`, as in Version 1), and an `InfoPolicy`
  lifts by `liftInfo`.
- The law of ruling 12 is `ReadsInfo`. A lifted `InfoPolicy` has it by construction
  (`liftInfo_readsInfo`), and every state policy that has it is the lift of one
  (`readsInfo_iff`). **[proved in scratch]** (the Lean review; the second with classical choice).

### 3.3 Writing a simultaneous selection move by move

The core has one mover per move, and a simultaneous selection is written as successive sub-moves
that the movers do not see of each other (requirement R6). This is bookkeeping, and it meets
correlation at one point.

- A product is written by letting each sub-move draw from its own factor.
- A correlated selection needs the later draw to depend on the earlier one. In the example the
  first human draws L or R with probability 1/2 each, and the second human must then get the
  same action for sure. The joint policy reads information states only. So the earlier draw must
  be in the tuple of information states.
- Today nobody's information changes inside an event (`toGame.info := fun _ x => x.base`, and
  the clause `hidden` of `IsRound` holds of every mover). Then only products can be written: for
  today's interpretation "reads the information states" and "is a product" are equivalent
  (**[proved in scratch]**, the Lean review, `toGame_readsInfo_iff_uncorrelated`).
- **The repair: every mover's information state records its own sub-move of the current event,
  and nobody else's.** The tuple of the group's information states then determines the sub-moves
  made so far, and the law of the next sub-move given them is a function of the tuple. In the
  example the second human does not see the first one's draw; the *joint* policy does, because
  it reads both information states.
- *What this recording is.* It is bookkeeping of the way a simultaneous selection is written
  move by move: perfect recall of the own action within the round. A player selects once in an
  event, before its own sub-move is recorded, so the record adds nothing to what a player knows
  when it selects; it is read only by the later factors of the joint law, through the tuple of
  information states. The order in which the hidden
  sub-moves are written has no meaning; the properties of Section 6.3 are stated so that they
  do not depend on it. That the own sub-move stands in the information state, and not in a
  separate datum, is a choice of this note and not content of a ruling (Section 11.1,
  item 16). (Confirmed by the user on 10 December 2026: ruling 43.)

```lean
def info' : RoundMover n → RoundState St Ar Ah → St × Option Ah
  | .human k, y => (y.base, (subs y)[k.val]?)
  | _, y => (y.base, none)

@[reducible] def sig2 (F : RoundForm n St Ar Ah K) [DecidableEq St] [DecidableEq Ar]
    [DecidableEq Ah] : GameSig where
  M := RoundMover n
  E := RoundMover n
  B := St × Option Ah
  A := RoundAct Ar Ah
  kind := F.sig.kind
  owner := id
  menu := fun e b => F.sig.menu e b.1
```

**[compiled]** For this information map: a sub-move of one human changes no other mover's
information; the robot and chance learn nothing inside a round, and nobody learns the robot's
action; the tuple of the humans' information states determines the state of the round and the
sub-moves made (`info'_hidden`, `info'_no_robot_action`, `info'_tuple_determines`, by the Lean
review; `recorded_infoTuple`). **[proved in the library]** (`Trial/Power/Round.lean`, step 7 of
the batch, where `info'` is `RoundState.info` and `sig2 F` is `F.sig`; Section 10.4).

**The conditional laws.** A joint law d of the humans' joint action becomes, move by move, the
law of the next entry given the earlier ones. Where the earlier ones have the mass 0, the law of
that entry alone is taken:

```lean
def prefixMass [AddMonoid K] [DecidableEq Ah] (d : FinDist K (List Ah)) (as : List Ah) : K :=
  (d.filter fun l => decide (as <+: l)).mass

def coordMass [AddMonoid K] [DecidableEq Ah] (d : FinDist K (List Ah)) (k : ℕ) (a : Ah) : K :=
  (d.filter fun l => decide (l[k]? = some a)).mass

def condNext [DivisionRing K] [DecidableEq K] [DecidableEq Ah] (d : FinDist K (List Ah))
    (as : List Ah) (menu : List Ah) : FinDist K Ah :=
  if prefixMass d as = 0 then ⟨menu.map fun a => (a, coordMass d as.length a)⟩
  else ⟨menu.map fun a => (a, prefixMass d (as ++ [a]) / prefixMass d as)⟩

def bothSame : FinDist ℚ (List Bool) := ⟨[([true, true], 1/2), ([false, false], 1/2)]⟩

example : (condNext bothSame [] [true, false]).entries = [(true, 1/2), (false, 1/2)] := by
  decide +kernel
example : (condNext bothSame [true] [true, false]).entries = [(true, 1), (false, 0)] := by
  decide +kernel
```

**[proved in the library]** (the two values of the example; `true` stands for L).

- *Chain rule.* For a joint law on joint actions, the products of the conditional laws along
  the sub-moves give back the law, so the kernel of a round is that of the joint law.
  **[checked]** by the mathematics review for correlated laws with n = 1, 2, 3 humans, and for
  this version in every order of the sub-moves (1644 random laws, exact; script
  `others_marginal.py`). The laws must charge lists of length n only, and menus must have no
  repetitions.
- *The default at prefixes of mass 0.* Version 1 took the first action of the menu there. Then the
  interpretation of a product differed from the product at states that are not reached, and was
  not uncorrelated (the mathematics review, item 1). With the law of the entry alone, a product
  gives its factor at every prefix, under these hypotheses: every factor has the mass 1 (a factor
  of mass 1/2 gives {L: 1/6, R: 1/3} against {1/3, 2/3}); the menus have no repetitions; the
  prefix has the length of the mover's own index. **[checked]** by the mathematics review of
  Version 2 (6432 prefixes, 3101 of them of mass 0) and by the script `others_marginal.py` (7908
  prefixes). Every conditional law is then a probability, also at prefixes of mass 0
  (**[checked]**, same script; in Lean this is the open obligation `ProbAtDraws` of Section 8.2).
- *What the default does not repair* (the mathematics review of Version 2, item D1).
  `toInfoPolicy` gives human k the law of the entry whose index is the number of the recorded
  sub-moves. At a tuple that is not the tuple of a draw of human k, this is another entry.
  Example: the product of "human 0 plays L" and "human 1 plays R". Human 1, with its own
  information unchanged, gets {L: 1} at the tuple without records and {R: 1} once human 0 has
  recorded L. So an interpreted product is not `Uncorrelated` over all tuples. The property that
  it has is stated at the draws of the form, as legality is: `UncorrelatedAtDraws` (Section 3.5).
- *Legality.* The core's `IsPolicy` of today cannot be asked of an interpreted joint law. The one
  notion of this note is stated in Section 3.4.

**Alternatives considered.** (a) A law over histories ("reads the group's information and its
own record within the event"): it needs a start state as an argument, and every use is an
induction over histories (the Lean review, item 3). (b) A new datum that maps a state to the
record: new laws. (c) The own sub-move in the information state: chosen; the ruling is then
literal, and the core does not change. (d) One mover who stands for the group and draws the
joint action in one move: this is available as a model, but the power of the members is then an
input (Section 7.2). (e) A chance move that draws the correlation: the world model would then
contain the believed behaviour, another one for each aim.

### 3.4 Legality, and closing a model with believed behaviour and an own policy

**Legality, stated once.** One notion is used throughout this note. A state policy is *legal at
the draws* of a form if it puts mass only on the menu, at every pair of an event type and a
pre-event state, and is a probability at every draw that the form makes from some state, where
the menu is not empty.

```lean
structure _root_.SpecP.StatePolicy.IsPolicyAtDraws [PartialOrder K] (σ : StatePolicy S X K)
    (G : EventGameForm S X K) : Prop where
  onMenu : σ.OnMenu G
  prob : ∀ x p, (G.pre x).Charges p → G.menuAt p.1 p.2 ≠ [] → (σ p.1 p.2).IsProb

theorem _root_.SpecP.StatePolicy.IsPolicy.atDraws [PartialOrder K] {σ : StatePolicy S X K}
    {G : EventGameForm S X K} (h : σ.IsPolicy G) : σ.IsPolicyAtDraws G

structure _root_.SpecP.InfoPolicy.IsPolicyOn {S : GameSig} {X K : Type} [Semiring K]
    [PartialOrder K] (τ : InfoPolicy S K) (G : EventGameForm S X K) (grp : S.M → Bool) :
    Prop where
  onMenu : ∀ e, grp (S.owner e) = true → ∀ y a,
    (G.liftInfo grp τ e y).Charges a → a ∈ G.menuAt e y
  prob : ∀ x p, (G.pre x).Charges p → grp (S.owner p.1) = true → G.menuAt p.1 p.2 ≠ [] →
    (G.liftInfo grp τ p.1 p.2).IsProb
```

**[proved in scratch]** (the theorem).

- *Why not the core's `IsPolicy` of today.* It asks a probability at every pair (e, y) with a
  non-empty menu, also where the form has no draw: a human's event at a state where another
  human is to move, or at a terminal state. No interpretation of a joint law is a probability
  there by itself (the Lean review, item 10).
- *`IsPolicy` implies it* (`IsPolicy.atDraws`). So a profile of individual policies that is legal in
  today's sense, lifted to a state policy, is legal at the draws.
- *`InfoPolicy.IsPolicyOn G grp`* is the same notion for a believed policy and its group: mass on
  the menu at every pair whose event is the group's, a probability at the group's draws. The
  laws of the record ask it (Section 6.2).
- *What was re-proved with it* (**[proved in scratch]**): the law of a move and the discounted
  law of a move and of a step are sub-probabilities (`moveLaw_isSubProb`, `moveLawAt_isSubProb`,
  `stepAt_isSubProb`, Section 2.6); a closed policy is legal at the draws (`closeWith_isPolicy`
  below; `aimed_isPolicy`, `plain_isPolicy`, Section 6.2). The defining equation of a linear value
  (`linValue_eq`) and `moveLaw_charges` need only the first half, mass on the menu.
- *What was not re-proved with it.* The port proves with `IsPolicy`: that the law of a move is a
  probability at a state that is not terminal (`moveLaw_isProb`, `step_isProb`), the laws of
  paths (`pathLaw` and `pathLawFrom` are probabilities; the mass of a prefix is the weight of
  the path), and the Mathlib bridge. Each reads the policy only at draws that the form makes,
  so the restatement with legality at the draws is expected to go through; it is work of the
  batch. **[one route]**

**Closing a model.**

```lean
def believed (S : GameSig) (own : S.M → Bool) (i : S.M) : Bool :=
  decide (S.kind i = Kind.player) && !own i

def closeWith (G : EventGameForm S X K) (own : S.M → Bool) (π : Profile S K)
    (τ : InfoPolicy S K) : StatePolicy S X K := fun e y =>
  if believed S own (S.owner e) = true then G.liftInfo (believed S own) τ e y
  else π e (G.infoAt e y)

theorem EventGameForm.closeWith_isPolicy {S : GameSig} {X K : Type} [Semiring K] [PartialOrder K]
    (G : EventGameForm S X K) (own : S.M → Bool) {π : Profile S K} (hπ : π.IsPolicy)
    {τ : InfoPolicy S K} (hτ : τ.IsPolicyOn G (believed S own)) :
    (G.closeWith own π τ).IsPolicyAtDraws G
```

**[proved in scratch]** `own` says which movers are the modeller's own (ruling 17); it replaces
the flag "is an AI player" of Version 1 and of today's `PowerData`. The believed players follow
the believed joint policy τ, which is π_H(g_h) or π⁰_H and reads the tuple of *their*
information states. The modeller's own movers follow the profile π, the argument of the metric
(decision 13; π_r in the equations). The profile also covers chance, which has a single action,
and the ambiguity agent, whose part of π is a resolution of ambiguity (Section 7.4).

### 3.5 Named properties

```lean
def _root_.SpecP.InfoPolicy.Uncorrelated {S : GameSig} {K : Type} [Semiring K]
    (τ : InfoPolicy S K) (grp : S.M → Bool) : Prop :=
  ∃ π : Profile S K, ∀ e, grp (S.owner e) = true → ∀ t b, t (S.owner e) = some b →
    (τ e t).toFinsupp = (π e b).toFinsupp
```

**[compiled]**

- *Uncorrelated on a group*: every mover's law is a function of its own information state. It
  is stated up to denotation (`toFinsupp`), not as equality of weighted lists (the mathematics
  review, item 1).
- *Uncorrelated in the analyst's finest model* is a named requirement on that model (the user,
  answer 3). The finite layer can ask it of a finite model that the analyst designates as
  finest. That every coarser joint policy arises from uncorrelated finer ones cannot be stated
  before the continuous layer exists (Stage 7).
- *Consequence for the bridges.* The extensive-form view and the bridge into `GameTheory` are
  about profiles. A model closed with a correlated joint policy has no image there;
  "uncorrelated" is a condition of every bridge (decision 8, choice L16; Section 10.2).

**Uncorrelated at the draws of a form.**

```lean
def _root_.SpecP.InfoPolicy.UncorrelatedAtDraws [Semiring K] (τ : InfoPolicy S K)
    (G : EventGameForm S X K) (grp : S.M → Bool) : Prop :=
  ∃ π : Profile S K, ∀ x p, (G.pre x).Charges p → grp (S.owner p.1) = true →
    (G.liftInfo grp τ p.1 p.2).toFinsupp = (π p.1 (G.infoAt p.1 p.2)).toFinsupp

theorem _root_.SpecP.InfoPolicy.Uncorrelated.atDraws [Semiring K] {τ : InfoPolicy S K}
    {grp : S.M → Bool} (h : τ.Uncorrelated grp) (G : EventGameForm S X K) :
    τ.UncorrelatedAtDraws G grp
```

**[proved in scratch]** (the theorem; file `V21More`). At every draw that the form makes for a
mover of the group, the law of the action is a function of that mover's own information state.

- `Uncorrelated` implies it.
- An interpreted product of probabilities has it: at a draw of human k the recorded sub-moves
  are those of the humans before k, and the conditional law is the factor of k
  (**[checked]**, Section 3.3; not proved in Lean). It does not have `Uncorrelated` over all
  tuples (Section 3.3).
- The requirement on the analyst's finest model and the condition of the bridges are to be
  stated in this form. For a record it is `HumanModel.UncorrelatedAtDraws`, asked of the joint
  law and of the laws under the aims of the relevant humans' goals (**[compiled]**;
  Section 6.3).

### 3.6 What changes in the files

- Core: `StatePolicy`, `lift`, `OnMenu`, `IsPolicy` (relative to the form) and `IsPolicyAtDraws`
  (Section 3.4), with `updateGroup`, `update`, `mapK` and the companions of `onMenu_mapK_iff` and
  `isPolicy_mapK_iff`; `InfoPolicy`, `liftInfo`, `ReadsInfo`; `closeWith`. The machinery is defined
  on state policies. By signature 48 declarations of `Core/Fin.lean` take a profile today (52 with
  those that take it through a `variable`); it enters in `moveLaw`, `moveLawAt`, `moveWeight` and
  `Staged.linear`. `Profile` stays, for own policies and for individuals. The Lean review ported
  `Core/Fin.lean` and `Metrics/Goals.lean` (since task 2.18 `Models/Goals.lean` and
  `Power/Metrics.lean`) with every proof kept.
- Round domain: `RoundForm.sig` (the information states), `toGame.info`, `toProfile` (an
  individual policy reads the first component), the clause `hidden` of `IsRound` (for movers
  other than the owner of the sub-move) and its uses in `Trial/Power/Operations.lean`.
- Design principle 1 ("a correlated joint choice needs a chance sub-move") and requirement R6
  are reworded (Section 10.1).

## 4. The world model and the importance measure Ψ

### 4.1 Ψ

- Ψ is a finite measure on the states and a datum of the world model (the user, answer 2). It
  need not sum to one and in general does not; the counting measure is an example (ruling 12).
- Everything reads Ψ through the quotient Ψ/p₀, where p₀ is the parameter of a trajectory goal
  set (Section 5.2). So only the pair (Ψ, p₀) up to a common positive factor matters
  (`GoalSet.trajectory_scale`, **[proved in scratch]**), and p₀ ranges over (0, Ψ(X)].
- *Whose Ψ* (ruling 25). Every model has its own weight on its states: Ψ in a continuous
  model, a vector of weights in a discrete one (here the weighted list `importance`). The
  analyst and each robot hold their own models, so the weight of a model is its modeller's. No
  type asks two weights to agree. That one is the image of the other is the named property
  `MergedAlong` below, for later requirements.
- p₀ is not a datum of the world model: it is with the goal set (ruling 25; Section 5.2). The
  weight of a goal, Ψ/p₀, is formed where a goal set is given.

```lean
def MergedAlong [Semiring K] (p : X → Y) (Ψ : FinDist K X) (Ψ' : FinDist K Y) : Prop :=
  Ψ'.toFinsupp = (Ψ.map p).toFinsupp
```

**[compiled]** (the declaration stands in the port, file `SpecModels`). Ψ is a weighted list.
`MergedAlong p Ψ Ψ'` says that Ψ′ is the image of Ψ under a map p of states: the consistency of
the weights of two models, and of two beliefs about the present state (Sections 1.4, 7.3). Then
the mass of a set of coarse states is the mass of its preimage (`MergedAlong.mass_filter`,
**[proved in scratch]**, the Lean review).

### 4.2 The record

```lean
structure WorldModel (S : GameSig) (X K : Type) extends EventGameForm S X K where
  importance : FinDist K X

structure WorldModel.WF {S : GameSig} {X K : Type} [Semiring K] [PartialOrder K]
    (W : WorldModel S X K) : Prop where
  form : W.toEventGameForm.WF
  importance_nonneg : W.importance.NonNeg

def WorldModel.meanDuration {S : GameSig} {X K : Type} [Field K] (W : WorldModel S X K)
    (m : Move S X) : K := (W.hold m).mean
```

**[compiled]** in the library (`Trial/Models/World.lean`). Version 2.3 had in addition a field
`unit`, the model's time unit, with the law `unit_pos`. Both are removed (ruling 38): a world
model has no time unit.

- **What takes the world model and what reads the form inside it**, in one statement. The
  abstract objects and the domains take the world model (the conformance review, item 7): a
  domain is a set of pairs of a world model and a record of Section 6. The laws of a record
  (Section 6.2), the closed policies and the capability are stated for a form, and are used at
  the form inside the world model (`W.toEventGameForm`). The world model's own datum, Ψ, is
  read by the trajectory goal set and by the property `TrajectoryGoals` only.
- *How the volumes of trajectory goals stay tied to Ψ.* The trajectory goal set is a function of
  the world model (`GoalSet.trajectory W cell p₀`). A record stores goal sets as values, so the
  tie is a named property of the pair of a world model and a record (`TrajectoryGoals`,
  Section 6.3), which the statements about trajectory goals take as a hypothesis.
- Today no weight on states exists in `SafeAgents/`; `stateWeight` and `LandingBound` are in
  `Trial/Power/Data.lean` only. `PowerData.stateWeight` goes: the weight is Ψ/p₀.

## 5. Goals (rulings 3, 8, 19, 21)

### 5.1 Goal families of every kind

What is common to all kinds (ruling 21): for each human a collection of goals, what each goal
means, and the believed joint behaviour given the goal (for sequence goals given the next target,
Section 5.3). Only the lumpy kinds, state-set goals and trajectory goals, have a volume in
addition (ruling 3: a volume, not a probability). That volumes add up when goals are merged
is, for two goal sets, the named consistency of Section 5.5 and not a law of the type.

```lean
structure GoalFamily (Γ A M : Type) where
  carrier : Γ → Prop
  meaning : Γ → M
  aims : Γ → List A

structure GoalSet (Γ A X K : Type) extends GoalFamily Γ A (Meaning X) where
  volume : Γ → K

structure GoalSet.WF [Zero K] [LT K] (𝒢 : GoalSet Γ A X K) : Prop where
  volume_pos : ∀ g, 𝒢.carrier g → 0 < 𝒢.volume g
  aims_reach : ∀ g t, 𝒢.carrier g → 𝒢.meaning g = Meaning.reach t → (𝒢.aims g).length = 1
  aims_waypoints : ∀ g cells, 𝒢.carrier g → 𝒢.meaning g = Meaning.waypoints cells →
    (𝒢.aims g).length = cells.length
```

**[compiled]** Γ are the goal labels, A the aim labels, M the kind of meaning. `Meaning X` is
today's type: a set of states to be reached, or a list of cells to be passed at successive
waypoints.

- *Labels before states* (decision 10): Γ and A do not depend on the states. A label gets its
  meaning from each model, so one label can be a goal in several models of a robot.
- The carrier is a predicate, because a trajectory goal set has infinitely many goals. The
  price: `GoalSet.WF` has no Boolean checker in general (the Lean review, item 14); for a
  listed set the carrier is decidable.
- **Goals of the utility kind** (`CIRL`) are a `GoalFamily` whose kind of meaning M is designed
  in task 2.4. They have no volume. The prior over them is a probability and belongs to `CIRL`,
  not to the family. A human's own discounting in an assistance game is part of the utility goal
  itself: it will sit in the meaning of the goal, beside the reward, and is neither a parameter
  of a metric nor part of the world model. This is how the exception of ruling 2 is read.
- Prevention goals (task 2.2) are not designed here.
- **How the common record serves all kinds** (Section 6): it is generic in the type F of the
  goal families that it stores, and its laws read a family through the base type. Compiled for
  F a `GoalSet` and for F a bare `GoalFamily`, so no volume is asked of `CIRL`. Alternatives: the
  record stores base families and a power metric gets the volumes as a separate argument (the
  volumes and the carrier are then two things to keep in step); or one record type for each
  kind (then no type is common, against ruling 8). Recommended: the generic record.
- One label type Γ serves all humans of a record. The type lets two humans give a label
  different meanings. That this is permitted is a reading of this note and not content of a
  ruling; nothing uses the freedom.

### 5.2 The two kinds with volume

```lean
def GoalSet.listed (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K) :
    GoalSet Γ Γ X K where
  carrier := fun g => g ∈ goals
  meaning := fun g => Meaning.reach (target g)
  aims := fun g => [g]
  volume := volume

def GoalSet.trajectory [DivisionRing K] [LT K] (W : WorldModel S X K) (cell : C → X → Bool)
    (p₀ : K) : GoalSet (List C) C X K where
  carrier := fun l => ∀ c ∈ l, 0 < (W.importance.filter (cell c)).mass
  meaning := fun l => Meaning.waypoints (l.map cell)
  aims := fun l => l
  volume := fun l => (l.map fun c => (W.importance.filter (cell c)).mass / p₀).prod

def GoalSet.Unweighted [One K] (𝒢 : GoalSet Γ A X K) : Prop :=
  ∀ g, 𝒢.carrier g → 𝒢.volume g = 1
```

**[compiled]**

- *Listed state-set goals*: finitely many labels, each with a target set and a volume. The aim
  of a goal is the goal. In the Round domain every volume is 1 (ruling 12).
- *The trajectory goal set of a world model*, with cells indexed by labels C and the precision
  p₀: the goals are the finite sequences of cells of positive measure; the volume of a sequence
  is the product of Ψ(cell)/p₀ over its cells; its aims are its cells. It is well-formed for
  p₀ > 0 (`GoalSet.trajectory_wf`, **[proved in scratch]**). The empty sequence has the volume
  1 and the capability 1 (`seqCap_nil`, **[proved in scratch]**).
- The trajectory note takes the cells of one resolution as a partition of the states. *The
  cells are a partition*: every state lies in exactly one cell. The type does not ask this; a
  statement that needs it takes it as a hypothesis. It is defined here in words only.
- *The yardstick* (ruling 25). The cells and p₀ are parameters of the goal set, and a goal set
  is stored in the record of a modeller, for each human (Section 6.1); Ψ is the weight of that
  modeller's world model. So every model of every modeller has its own yardstick, and no type
  asks two of them to agree. `TrajectoryGoals` (Section 6.3) is the named property "one
  yardstick for all relevant humans of one record". Agreement between two models, or between
  two modellers, is consistency in the sense of Section 1.4 (`MergedAlong` for Ψ, `IsMerge`
  for goal sets), a possible later requirement. The trajectory note warns that the yardstick
  must not be chosen to suit the system that is constrained; no type states this.

### 5.3 Aims, and the assumption "one target at a time" (ruling 19)

- The believed behaviour is one joint behaviour for each *target*: "while the next target of h
  is A", written π_H(A). The index is an **aim label**. A state-set goal g_h has one aim,
  itself, so π_H(g_h) is one policy. A sequence goal has its cells as aims, in order, and
  π_H(g_h) stands for the policies π_H(A₁), π_H(A₂), … of its legs.
- **Assumption T (one target at a time).** While A₁ is the next target of h, the believed
  behaviour does not depend on the targets that follow A₁. This is an assumption of the
  modeller's belief. In the user's words it is "a very convenient but not perfectly realistic
  assumption", "justified by the extreme simplification it allows". It is not a fact about
  humans. The record has no belief for a whole sequence; that is where the assumption enters,
  and every statement that rests on it cites it by name.
- The believed behaviour of the players other than h may depend on the current target of h: the
  policy for an aim is a joint policy (Section 6).
- The aiming map is therefore believed behaviour, a part of the record, and not an argument of
  a metric (ruling 19, which corrects the sorting).

The capability of a sequence goal is derived leg by leg. A leg is the policy in force while a
cell is the next target, with that cell. (The word "stage" is kept for the stage of a round in
the Round domain and for the stages of the plan.)

```lean
abbrev Leg (S : GameSig) (X K : Type) : Type := StatePolicy S X K × (X → Bool)

def seqKernel (w : Move S X → K) (legs : List (Leg S X K)) :
    FinKernel K (X × ℕ) (X × ℕ) := fun s =>
  match legs[s.2]? with
  | none => FinDist.zero
  | some st =>
      ((G.moveLawAt w st.1 s.1).reweight fun m =>
        if G.wp m.e m.y && !st.2 m.dst then 0 else 1).map fun m =>
          (m.dst, if G.wp m.e m.y then s.2 + 1 else s.2)

def seqConst (len : ℕ) (cont : X → ℕ → K) (s : X × ℕ) : K :=
  if len ≤ s.2 then 1 else if G.isTerminal s.1 then cont s.1 s.2 else 0

noncomputable def seqCap (w : Move S X → K) (legs : List (Leg S X K)) (cont : X → ℕ → K)
    (x : X) : K :=
  linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length cont)
    (G.seqKernel w legs).toKern (x, 0)
```

**[compiled]** The system runs on pairs of a state and the number of cells passed: a waypoint
move must land in the next cell, or the goal is lost; other moves keep the number. `cont x j` is
the boundary value at a terminal state x when j cells are passed (Section 7.2). The capability
of a sequence is defined under Assumption T.

Legs are needed and are no convenience (the mathematics review, item 13). At the finest
resolution one policy that reads the state can replace them (next target: the first cell still
reachable), and gives the same capability from every state (**[checked]**, 56 064 cases, exact).
At a coarser resolution no such policy exists: for the sequence (A, A, B) the legs reach 1 and
every single policy at most 1/2.

### 5.4 Integration over a goal set

A metric integrates over the goals of a human with their volumes. The contribution of a goal g
with the volume μ(g) > 0 and the capability C(g) is μ(g)·(C(g)/μ(g))^ζ = μ(g)^(1−ζ)·C(g)^ζ.

```lean
def GoalFamily.HasIntegral [AddCommMonoid V] (𝒢 : GoalFamily Γ A M) (f : Γ → V) (v : V) :
    Prop :=
  ∃ l : List Γ, l.Nodup ∧ (∀ g ∈ l, 𝒢.carrier g) ∧
    (∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ l) ∧ (l.map f).sum = v
```

**[compiled]** The integral of f is v if some finite list of goals contains every goal at which
f is not 0, and f sums to v over it. The value is unique (`GoalFamily.HasIntegral.unique`,
**[proved in scratch]**). For a listed set without repetitions the list of the goals serves.

**Existence for a trajectory goal set**, in a finite model: the sequences with a contribution
other than 0 must be finitely many. This holds under three hypotheses.

1. ζ > 0. At ζ = 0 the contribution is μ(g), which is not 0 at any sequence (the Lean review, item
   9). For ζ < 0 a sequence with the capability 0 contributes μ^(1−ζ)·0^ζ, which is 0 only by
   Lean's convention for a negative power of 0 (the mathematics review of Version 2, item D3).
2. The boundary values are 0. With a boundary value other than 0 at a terminal state, every
   extension of a sequence that reaches it has a capability other than 0 (the mathematics
   review, item 6: 1, 6, 36, 216, 1296 sequences of the lengths 0 to 4 in one model). So with
   exits (Section 9) the count is not this integral.
3. Finitely many cell labels meet the states that can be reached.

Then no sequence longer than the rank of the start state contributes. **[checked]** by the
mathematics review on finite models.

**The count by its kernel** (trajectory note). At the finest resolution, where the cells are the
single states, the count is V = Σ_n Kⁿ 1 with K(x, x′) = μ([x′])^(1−ζ)·q(x′ | x)^ζ, where q is the
kernel to the next waypoint under the policy for the target x′, and K(x, x′) = 0 where
Ψ({x′}) = 0 (there [x′] is no goal; the literal formula would give q at ζ = 1).

**The agreement theorem**: the count by its kernel is the integral of the contributions over
the trajectory goal set at the finest resolution. It holds under Assumption T, with boundary
values 0 and with K = 0 at the states of measure 0. **[checked]** by the mathematics review for
ζ = 1, 2, 3 on random finite models (exact). At a coarser resolution the integral is another
number (644761/409600 against 198961/160000 in one model): the resolution is part of the goal
set. The proof is task 3.2; its statement changes form with this section. The limit over
partitions in the continuous setting of the note was not checked.

### 5.5 "Volumes add up when goals are merged"

This is the consistency of two goal sets (ruling 15), a named property and not a law:

```lean
structure GoalSet.IsMerge [AddCommMonoid K] (m : Γ → Γ') (𝒢 : GoalSet Γ A X K)
    (𝒢' : GoalSet Γ' C Y K) : Prop where
  carrier : ∀ g', 𝒢'.carrier g' ↔ ∃ g, 𝒢.carrier g ∧ m g = g'
  volume : ∀ g', 𝒢'.carrier g' →
    ∃ l : List Γ, l.Nodup ∧ (∀ g, g ∈ l ↔ 𝒢.carrier g ∧ m g = g') ∧
      (l.map 𝒢.volume).sum = 𝒢'.volume g'
```

**[compiled]** The two goal sets may live on different state types X and Y, with different aim
labels.

1. Coarser cells merge trajectory goals: the trajectory goal set of the coarser cells is the merge
   of that of the finer cells, along the map of sequences. **[checked]** by the mathematics review
   for the lengths 0 to 3. It needs Ψ ≥ 0, and that the fine cells merged into one coarse cell are
   disjoint and exhaust it: two labels for the same cell {x} with Ψ(x) = 1 give the coarse volume
   1/p₀ and the sum 2/p₀ of the fine volumes (the mathematics review of Version 2, item F1).
2. Merging states merges goals: if Ψ′ is merged from Ψ along p, the trajectory goal sets of
   corresponding cells have the same carriers and volumes. **[proved in scratch]** by the Lean
   review, for the goal set of Version 1; the definition of the volume is unchanged.
3. Contributions. Let a goal with the volume Σ μ_i and the capability Σ C_i be merged from parts
   with μ_i > 0 and C_i ≥ 0. At ζ = 1 the contribution of the merged goal equals the sum of the
   contributions of the parts, always. For ζ > 1 the parts contribute at least as much, with
   equality exactly if all C_i/μ_i are equal. For 0 < ζ < 1 the inequality is reversed. At ζ = 0
   the two are always equal. For ζ < 0 the parts contribute at least as much, as for ζ > 1,
   provided every C_i > 0 (μ = (1, 1), C = (1, 2), ζ = −1: 3/2 against 4/3). **[checked]** by
   the mathematics review (6000 random cases, exact) and, for ζ ≤ 0, by the mathematics review of
   Version 2 (item D2), which corrects Version 2: it had "reversed" for all ζ < 1.
   *A part with capability 0* has no value C_i^ζ for ζ < 0. Read as no contribution, as Lean's
   convention for a negative power of 0 reads it (Section 5.4), the inequality fails:
   μ = (1, 1), C = (0, 1), ζ = −1 give 1 for the parts and 4 for the merged goal (the check of
   Version 2.1). So for ζ < 0 the statement needs C_i > 0 for every part.

### 5.6 Capability at most volume

```lean
def GoalSet.CapBelowVolume [LE K] (𝒢 : GoalSet Γ A X K) (cap : Γ → X → K) (D : X → Prop) :
    Prop :=
  ∀ g, 𝒢.carrier g → ∀ x, D x → cap g x ≤ 𝒢.volume g
```

**[compiled]** The property is stated at the states of a set D. Over all states it would force
a volume of at least 1 on every state-set goal that is not empty, because the capability is 1
inside the target (the Lean review, item 11); for such goals D excludes the target. For
sequences D may be all states.

*The landing bound implies it.* At the finest resolution, let the kernel to the next waypoint
satisfy q(x′ | x) ≤ Ψ({x′})/p₀ for every policy. Then every sequence has a capability of at most
its volume, under these hypotheses: boundary values 0, `UnitWeight`, and Assumption T.
**[checked]** by the mathematics review (0 violations in 112 320 cases; with the boundary value 1,
27 336 violations). *Corrected on 25 December 2026:* this section also allowed boundary values up
to the volume of the cells not yet passed; that is false here. *[by hand]* From x, with
probability 1/2 each, the next move is no waypoint and leads to a terminal state of boundary value
1/2, or it is a waypoint into the cell c. Then the volume of [c] is 1/2 (with Ψ({c})/p₀ = 1/2) and
its capability is 1/2 · 1/2 + 1/2 · 1 = 3/4. Such boundary values are allowed under the stronger
landing bound at every draw (`WorldModel.LandingBound`), for which the statement is proved at
every resolution (`SafeAgents/Power/Axioms/GoalLanding.lean`). The landing bound is the finite
counterpart of Assumption P of the trajectory note and is a different statement from
`CapBelowVolume` at one resolution; the two keep different names. A smaller p₀ keeps the property
and changes the count by the factor p₀^(ζ−1) for each event.

### 5.7 What becomes of today's declarations

- `GoalSpec` (with `weight`) is replaced by `GoalSet`.
- `GoalPolicy`, `AimPolicy` and `GoalPolicy.aimVia` (the last in `Trial/Power/Data.lean`) go:
  the believed behaviour for an aim label stands in the record. Eight declarations of
  `Metrics/Goals.lean` (since task 2.18 `Power/Metrics.lean`) take an aiming map today.
- `seqKernel` and `seqCap` take legs; `seqConst` takes the boundary values by the number of
  cells passed; `capability` reads the meaning and the aims of a goal (Section 6.4).

## 6. The modeller's record of the other players

### 6.1 The record

```lean
structure HumanModel (S : GameSig) (F A X K : Type) where
  own : S.M → Bool
  relevant : X → List S.M
  goals : S.M → F
  cond : S.M → A → InfoPolicy S K
  joint : InfoPolicy S K

abbrev HumanModel.believed (H : HumanModel S F A X K) : S.M → Bool := V2.believed S H.own
```

**[compiled]** One record belongs to one modeller. That it belongs to one world model of that
modeller, so that there is one record for each model, is a reading (Section 9.3).
`HumanModel` is a working name: after ruling 17 the record is about all believed players,
robots included.

- `own`: which movers are the modeller's own. All other players are the *believed players*
  (`believed`).
- `relevant x`: the humans whose power counts at the state x (ruling 12: a field, a function of
  the state, and in addition an argument of the metrics that aggregate over humans). Whether a
  player is a human may thus depend on the state.
- `goals h`: the goal family of h, of the type F (Section 5.1).
- `cond h a`: π_H(a), the believed joint policy of the believed players while h aims at a. It
  includes the behaviour of h itself, of the other humans and of the other robots. For a
  state-set goal g_h it is π_H(g_h).
- `joint`: π⁰_H, the believed joint policy of the believed players when no goal is conditioned
  on. It
  generates the law of the paths in the equations for long-term power and for the robot's
  policy (Section 6.6).
- *Added by ruling 58 (14 December 2026):* `weight h`, how many humans the counted player h
  stands for, by default 1 (Section 6.8).

`cond h a` for an aim that h does not have is a belief about what would happen if h had it. In
the analyst's finest model, too, the family is the analyst's assumption; the actual behaviour
there is one policy.

### 6.2 Its laws

```lean
structure HumanModel.WF [Semiring K] [PartialOrder K] (G : EventGameForm S X K)
    (fam : F → GoalFamily Γ A M) (H : HumanModel S F A X K) : Prop where
  own_player : ∀ i, H.own i = true → S.kind i = Kind.player
  relevant_nodup : ∀ x, (H.relevant x).Nodup
  relevant_believed : ∀ x, ∀ h ∈ H.relevant x, H.believed h = true
  joint_isPolicy : H.joint.IsPolicyOn G H.believed
  cond_isPolicy : ∀ x, ∀ h ∈ H.relevant x, ∀ g, (fam (H.goals h)).carrier g →
    ∀ a ∈ (fam (H.goals h)).aims g, (H.cond h a).IsPolicyOn G H.believed

def HumanModel.aimed (H : HumanModel S F A X K) (G : EventGameForm S X K) (π : Profile S K)
    (h : S.M) (a : A) : StatePolicy S X K :=
  G.closeWith H.own π (H.cond h a)

def HumanModel.plain (H : HumanModel S F A X K) (G : EventGameForm S X K) (π : Profile S K) :
    StatePolicy S X K :=
  G.closeWith H.own π H.joint
```

**[compiled]** The laws are stated for a form, and are used at the form inside the world model
(Section 4.2). They read the goal families through `fam` and ask nothing of a volume.
Legality is that of Section 3.4. With the laws, the policy under which a metric evaluates the
model is legal at the draws: `H.aimed G π h a`, the model closed with π_r and π_H(a), for every
aim of every goal of a relevant human; and `H.plain G π`, the model closed with π_r and π⁰_H
(`HumanModel.aimed_isPolicy`, `HumanModel.plain_isPolicy`, **[proved in scratch]**). The
well-formedness of the goal sets is a separate clause for records over goal sets
(`GoalSet.WF`).

### 6.3 Named properties

No law relates π_H(g_h) to π⁰_H (ruling 26), nor the policies of two aims. A statement that
needs such a relation names it as an assumption:

```lean
def EventGameForm.eventLaw [Semiring K] (G : EventGameForm S X K) (σ : StatePolicy S X K) :
    ℕ → X → FinDist K (List (Move S X))
  | 0, _ => FinDist.pure []
  | k + 1, x => (G.moveLaw σ x).bind fun m =>
      if G.wp m.e m.y then FinDist.pure [m] else (eventLaw G σ k m.dst).map (m :: ·)

def EventGameForm.EventStart [Semiring K] (G : EventGameForm S X K) (x : X) : Prop :=
  ∀ m, G.IsMove m → m.dst = x → G.wp m.e m.y = true

def othersPart [DecidableEq S.M] (h : S.M) (ms : List (Move S X)) : List (S.E × S.A) :=
  (ms.filter fun m => decide (S.owner m.e ≠ h)).map fun m => (m.e, m.a)

def EventGameForm.othersLaw [DecidableEq S.M] [Semiring K] (G : EventGameForm S X K) (h : S.M)
    (σ : StatePolicy S X K) (x : X) : FinDist K (List (S.E × S.A)) :=
  (G.eventLaw σ (G.rank x + 1) x).map (othersPart h)

def HumanModel.OthersIgnoreAim [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (fam : F → GoalFamily Γ A M) (h : S.M) : Prop :=
  ∀ (π : Profile S K) (g g' : Γ), (fam (H.goals h)).carrier g → (fam (H.goals h)).carrier g' →
    ∀ a ∈ (fam (H.goals h)).aims g, ∀ a' ∈ (fam (H.goals h)).aims g', ∀ x,
      G.EventStart x → G.isTerminal x = false →
        (G.othersLaw h (H.aimed G π h a) x).toFinsupp
          = (G.othersLaw h (H.aimed G π h a') x).toFinsupp

def HumanModel.OthersAsJoint [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (fam : F → GoalFamily Γ A M) (h : S.M) : Prop :=
  ∀ (π : Profile S K) (g : Γ), (fam (H.goals h)).carrier g →
    ∀ a ∈ (fam (H.goals h)).aims g, ∀ x, G.EventStart x → G.isTerminal x = false →
      (G.othersLaw h (H.aimed G π h a) x).toFinsupp
        = (G.othersLaw h (H.plain G π) x).toFinsupp

theorem HumanModel.OthersAsJoint.ignoreAim [DecidableEq S.M] [Semiring K]
    {H : HumanModel S F A X K} {G : EventGameForm S X K} {fam : F → GoalFamily Γ A M} {h : S.M}
    (hH : H.OthersAsJoint G fam h) : H.OthersIgnoreAim G fam h
```

**[proved in scratch]** (the theorem).

- *The players other than h do not react to the aim of h* (`OthersIgnoreAim`), and the stronger
  *the players other than h behave as under π⁰_H* (`OthersAsJoint`; it implies the first).
  Ruling 4 expects the first to hold often. The second is what the operation that adds a human
  needs (Section 8.4). Neither is a law (ruling 26); a statement that needs one names it as a
  hypothesis.
- **What the two properties compare**: the law of what the players other than h do in one
  event. `eventLaw σ k x` is the law of the list of the moves from x up to the move that ends
  the event; `othersPart h` keeps, of the moves that h does not own, the event type and the
  action; `othersLaw` is the image. The properties compare these laws at every state that is
  not terminal and where an event starts (`EventStart`), for every own policy π of the
  modeller, and for the aims of goals in the carrier of the goal family of h: between two such
  aims, or between one and no condition. Aims of goals that h does not have, and terminal
  states, where no event starts, are not compared.
- The number k bounds the length of the list. `othersLaw` takes k = rank x + 1, which is enough
  where the rank falls with every move. That it is enough is not proved here.
- **Why not sub-move by sub-move.** Version 2 compared, at every tuple of information states,
  the conditional law of each mover other than h. With a correlated selection that is written
  move by move, this depends on the order in which the hidden sub-moves are written, and the
  order has no meaning (the conformance check of Version 2, item 10). Example: under one aim of
  h the believed joint law gives (L, L) and (R, R) the probability 1/2 each, under another
  (L, R) and (R, L). The other human chooses L half of the time under both. If it is written
  first, its conditional laws agree; if h is written first, they differ. The law of what the
  other human does in the event is the same in both orders. **[checked]** (script
  `others_marginal.py`: this example, and the marginal law in every order of the sub-moves for
  1644 random laws, exact).
- **In the Round domain** the two properties are statements about the believed joint laws
  themselves: the marginal law of the actions of the humans other than h (`OthersIgnoreGoal`
  and `OthersAsJoint` of a `RoundModel`, Section 8.2). That the property of the interpreted
  record is equivalent to the one of the Round domain is not proved; it is an obligation of the
  batch (Section 11.2). **[one route]**
- *A limit.* The players other than h include the modeller's own movers, chance and the
  ambiguity agent. Where a player sees inside an event what h has done, its action depends on
  the aim of h through the action of h, and the property fails although the player's rule is
  the same. In the Round domain the sub-moves are hidden and this does not arise. A property
  for forms with visible sub-moves is not designed.

```lean
def HumanModel.Uncorrelated [Semiring K] (H : HumanModel S F A X K) : Prop :=
  H.joint.Uncorrelated H.believed ∧ ∀ h a, (H.cond h a).Uncorrelated H.believed

def HumanModel.Unweighted [One K] (H : HumanModel S (GoalSet Γ A X K) A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, (H.goals h).Unweighted

def HumanModel.TrajectoryGoals [DivisionRing K] [LT K]
    (H : HumanModel S (GoalSet (List C) C X K) C X K) (W : WorldModel S X K)
    (cell : C → X → Bool) (p₀ : K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, H.goals h = GoalSet.trajectory W cell p₀
```

**[compiled]** *Uncorrelated*; *unweighted* (every goal of every relevant human has the volume
1; the Round domain); and *trajectory goals with one yardstick* (Sections 4.2 and 5.2).

**The paper's setting, as a property of a record.**

```lean
def HumanModel.UncorrelatedAtDraws [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (fam : F → GoalFamily Γ A M) : Prop :=
  H.joint.UncorrelatedAtDraws G H.believed ∧
    ∀ x, ∀ h ∈ H.relevant x, ∀ g, (fam (H.goals h)).carrier g →
      ∀ a ∈ (fam (H.goals h)).aims g, (H.cond h a).UncorrelatedAtDraws G H.believed

theorem HumanModel.uncorrelatedAtDraws_of_uncorrelated [Semiring K] {H : HumanModel S F A X K}
    (hH : H.Uncorrelated) (G : EventGameForm S X K) (fam : F → GoalFamily Γ A M) :
    H.UncorrelatedAtDraws G fam

def HumanModel.PaperSetting [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (fam : F → GoalFamily Γ A M) : Prop :=
  H.UncorrelatedAtDraws G fam ∧ ∀ x, ∀ h ∈ H.relevant x, H.OthersIgnoreAim G fam h
```

**[compiled]** (file `V21More`); the theorem **[proved in scratch]**.

- *What is quantified.* The joint law, and the law under every aim of a goal in the carrier of
  a human who is relevant at some state, as in `OthersIgnoreAim` and in the legality of the
  record (`cond_isPolicy`). States that are terminal need no clause: the form makes no draw there.
  Version 2.2 asked it of every human and every label. Then a model of the paper's form could
  fail `PaperSetting` through a correlated law at a label that is no goal of anyone, which the
  laws of the Round domain do not constrain (the check of Version 2.2, finding 7).

The paper's equation (1) reads a product: the policy of h for its goal, and one policy of the
others that does not depend on that goal. Inside the framework this is two properties together:
the believed behaviour is uncorrelated at the draws (Section 3.5), and for every human that is
relevant at some state the players other than h do not react to the aim of h. The second alone
is not enough. Example: one goal of h is "both humans choose alike"; under its aim the believed
joint law gives (L, L) and (R, R) the probability 1/2 each, under another aim (L, R) and (R, L).
The other human chooses L half of the time under both aims, so `OthersIgnoreAim` holds. The
capability of the goal is 1 with the believed joint law and 1/2 with the product of the
marginals, which is what the paper's formula computes. **[one route]**

### 6.4 The capability of a goal, read from the record

```lean
noncomputable def HumanModel.capability [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) : Meaning X → List A → X → K
  | .reach t, [a] => G.gac w (H.aimed G π h a) t fun x => cont x 0
  | .waypoints cells, as => G.seqCap w ((as.map (H.aimed G π h)).zip cells) cont
  | .reach _, _ => fun _ => 0

noncomputable def HumanModel.cap [Semiring K] (H : HumanModel S (GoalSet Γ A X K) A X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) (g : Γ) : X → K :=
  H.capability G w π h cont ((H.goals h).meaning g) ((H.goals h).aims g)
```

**[compiled]** A state-set goal is evaluated under the policy of its one aim, with today's
`gac`; a sequence goal leg by leg (Assumption T). The form of the replacement candidate, with
numbers at blind spots, is `capabilityRepl` (Section 7.2).

### 6.5 What leaves the record of today

Against `PowerData` (`Trial/Power/Data.lean`): `ai` becomes `own`; `humans` becomes `relevant`;
the goal specification with its weights becomes the goal families; the individual policies for a
goal become the joint policies for an aim; `avg`, with `avg_prob`, `avg_goals`, `avg_uniform`
and `AvgReadsInfo`, goes without a successor (ruling 3); `stateWeight` goes (Section 4.2).

### 6.6 The candidate metrics (ruling 22)

The candidate metrics are those of equations (1) to (5) of the paper (plan Section 3.3), with
the pair "π_h(g_h), π_{−h}" replaced by π_H(g_h), and with π⁰_H where the paths are generated.
In the paper's setting, which is the Round domain (states s, terminal states 𝒮^⊤, goals that are
sets of states, every step of the duration 1):

```text
(1)  C_h^{g_h}(s) = 1(s ∈ g_h) + 1(s ∉ g_h ∪ 𝒮^⊤) · γ_h · E_{s′ ∼ s, π_H(g_h), π_r} C_h^{g_h}(s′)
(2)  I_h(s) = log₂ Σ_{g_h ∈ 𝒢_h} C_h^{g_h}(s)^ζ
(3)  P(s) = −log₂ Σ_{h ∈ ℋ} 2^(−ξ I_h(s))
(4)  L(s_t) = −log₂ E_{s_{≥t} ∼ s_t, π⁰_H, π_r} ( Σ_{t′ ≥ t} γ_r^(t′−t) 2^(−η P(s_{t′})) )^ρ
(5)  π_r(s)(a_r) ∝ ( E_{s′ ∼ s, a_r, π⁰_H} 2^(−L(s′)) )^(−β_r)
```

| Equation | What it reads from the record | Abstract object (Section 8.1) |
|---|---|---|
| (1) goal-attainment capability | π_H(g_h), the field `cond`; the model is closed by `H.aimed` | `GACObject` |
| (2) individual power | the goals of h | `IPObject` |
| (3) present aggregate power | the humans whose power counts, an argument (ruling 12), by default the field `relevant`; which of them are summed where is the candidate's rule (see below) | `PPObject` |
| the sum inside (4), along one trajectory | nothing | `TPObject` |
| (4) long-term aggregate power | π⁰_H, the field `joint`; the model is closed by `H.plain` | `LPObject` |
| (5) the robot's policy | π⁰_H | none: a decision rule, with the parameter β_r |

- These equations are what the abstract objects are to be instantiated by later (part (e) of
  task 2.1 and Stage 3). Nothing is instantiated here.
- γ_h, γ_r, ζ, ξ, η and ρ are parameters of the metrics, and β_r of the decision rule. None is
  a datum of a model (ruling 2).
- **Discounting is the metric's** (ruling 27). Discount rates are no datum of any world model;
  they enter only in metrics. This candidate has two rates: ω_r for the robot, in (4), and ω_h
  for all humans alike, in (1). Other candidates may give each human its own rate, or a rate
  that depends on the state; this stays open. The two rates are the same in all models of the
  modeller (ruling 20 (ii)). A wait of the duration d has the factors e^(−ω_h d) and
  e^(−ω_r d); in the paper's setting every step has the duration 1, so γ_h = e^(−ω_h) and
  γ_r = e^(−ω_r). The general objects take discounting as a rule that gives a rate, with its
  factor function, for each human, or for the robot, at each state; the weight of a move is
  computed from these and the duration law of the move (`DiscountRule`, Sections 2.7 and
  8.1). The pair of two rates is the parameter of this candidate only (`DiscountRule.paper`).
- In the paper's equation (1) the policy of the players other than h does not depend on g_h,
  and the behaviour is a product. The framework allows both dependence (ruling 4) and
  correlation (ruling 12), so the paper's setting is the special case `PaperSetting`
  (Section 6.3): uncorrelated at the draws, and the players other than h do not react to the
  aim of h.
- **Whose power counts, and who is summed** (rulings 12 and 28). The humans whose power counts
  are an argument of the metrics that aggregate over humans, (3) and (4), as a function of the
  state; this is a normative choice of the evaluation, and its default is the record's field
  `relevant` (ruling 12). Who is summed at which state is part of each candidate (ruling 28),
  and acts within that argument. *Reading*, to be confirmed by the user: the two rulings
  combine in this way, with "alive at s′" in the candidates below read as "named by the
  argument at s′".
- The paper does not consider a changing population, so the domain of this candidate is
  restricted to models with a constant population: the argument names the same humans at every
  state (in the Round domain one list, by default all humans). ℋ in (3) is then that one list,
  and the question below does not arise.
- **Candidates for a varying population.** Three are named; none is chosen.
  - (A) *All humans, alive or not.* The sum in (3) runs, at every state, over every human that
    the argument names at some state of the model; a human who is dead has a single action,
    "pass".
  - (B) *The humans alive where the sum is taken.* The sum in (3) at a state s′ runs over the
    humans that the argument names at s′, also inside (4).
  - (C) *The humans alive at the state of evaluation.* L(s) is computed from a version of P(s′)
    that sums over the humans that the argument names at s, not at s′.

Version 2.1 fixed the list at the state of evaluation, which is (C), as a choice of the note.
That choice is withdrawn: which candidate, if any, is to be used is to be governed by axioms.
Four are proposed, as proposals only; none is required (ruling 46): the table says which candidate
satisfies which. The capability of a human who is not alive follows from (1) with the dead human
not choosing, since goals can be attained after death (ruling 46).
**[one route]** for every entry of the table. Since 25 December 2026 also **[Lean]**, for `ξ, η >
0`, the linear recursion (ρ = 1) and a cut after one step (`Trial/Power/BirthsTimeVerdicts.lean`,
with four more axioms; the entry on the dummy human under (A) was corrected then).

| Proposed axiom | (A) | (B) | (C) |
|---|---|---|---|
| *Dummy human*: a human who is alive at no state of the model changes no quantity | holds as (A) is worded above, since a human who is alive nowhere is not summed; fails if every human of the model is summed, since this adds a term to the sum in (3). In both readings a human who is dead at the evaluation changes `L` | holds | holds |
| *No gain from a death*: where the other humans do not react to it, the death of a human does not raise L at the states before it | holds, with equality, with the capability of ruling 46: a death that leaves the kernels unchanged changes no term | fails for ηρ > 0: the death removes a positive term from the sum in (3), so P rises after it, y = 2^(−ηP) falls for η > 0, and L before it rises for ρ > 0 (for η < 0 and ρ < 0 likewise); not examined otherwise | holds, with equality, as for (A) |
| *The unborn do not count*: L(s) does not depend on humans who are not alive at s | fails | fails | holds |
| *Truncation with the metric's own quantities* (Section 8.7), for ρ = 1 | holds | holds | holds, with the datum that ruling 42 asks for: the continuation value at the cut for the set of humans of the evaluation (the note below the table). With the value that the candidate itself assigns at the cut state, which sums over those alive there, it fails where someone is born or dies between s and the cut |

- **The datum of truncation under (C)** (ruling 42, 10 December 2026). The user: "in order for
  (C) to fulfill (iv), we only need that the values at the cut represent the continuation values
  computed from an arbitrary H. this is still one value per state (if rho=1). this should be
  allowed by the framework. these values at the cut then of course need to be reestimated
  whenever someone dies or gets born." Write L^H for long-term power computed with the same set
  H of humans at every state, P^H for (3) summed over H, and V^H = 2^(−L^H). Candidate (C) is
  L(s) = L^{H(s)}(s), with H(s) the humans that the argument names at s. For ρ = 1 and a fixed H,
  V^H(x) = 2^(−ηP^H(x)) + γ_r E V^H(x′), so V^H before a cut follows from V^H at the cut. The
  truncation axiom is asked of the family H ↦ L^H: the datum at a cut state c is V^H(c) for the
  H of the evaluation, with the capabilities of the humans of H at c, and not the value
  V^{H(c)}(c) that the candidate assigns when it evaluates at c. It is one value of V for each
  cut state, and it has to be estimated anew when the set changes, that is, whenever someone is
  born or dies. **[one route]** The decision rule (5) under (C), examined in the private
  catalogue of candidate axioms (part AG, Section 4.8; Proposition E checked independently on 11
  December 2026). If the robot's later choices are made with the set alive at the later state,
  the plan before a cut needs, with ρ = 1, one value at the cut for each set that is alive at a
  state between the evaluation and the cut; for η = 1 one value for each human of these sets
  suffices. In the order (t u h) of Section 6.7 with ρ₁ = 1 it needs, for every η₁ and ξ₂, one
  value for each human who is alive at some state between: a human's own value at the cut does
  not depend on the set of the evaluation. With ρ₁ ≠ 1, and in (t h u) with ρ₂ = 1, the datum is
  per human but a law, not a number; in (t h u) with ρ₂ ≠ 1 it is the joint law of the humans'
  sums over their own time; without chance after the cut one number for each human suffices in
  both orders (derived once, with a script, on 11 December 2026; not checked independently).
  "Alive between" belongs to (C): under (A) and (B) the summed set does not depend on where the
  evaluation starts, so the paper's order needs one value for each cut state, and (t u h) one for
  each human with a term after the cut, also one born after it.
- **The unborn** (ruling 42). Axiom (iii) and candidate (C) do not put the unborn beyond
  concern. The user: "unborn people's welfare can still be taken into account indirectly via the
  goals and choices of those alive."
- **No axiom is required** (ruling 46, which withdraws the question of ruling 42). The table is a
  result. Goals do not end at death, and a dead human has no decisions, or one action,
  "remaining dead"; so (1) gives the capability of a human who is not alive, and the entries of
  *no gain from a death* for (A) and (C) follow. Derived once in the private catalogue of
  candidate axioms (part AG, Section 4.4; checked independently on 11 December 2026, the
  statements here stand): in the *strong form* of
  that axiom, where the kernels may change because the dead human no longer acts while the other
  humans' terms keep their law, (A), (B) and (C) all fail (a death raises L where the living
  human was believed to choose noisily, or to walk into a worse state).
- Beyond the Round domain, this note gives the general form of (1) only: a weight for each move
  in place of γ_h for each step (Section 2.6), a sequence goal leg by leg (Section 6.4), and
  the numbers at blind spots in the replacement candidate (Section 7.2). The sum of (2) becomes
  the integral over the goal set with its volumes (Section 5.4).
- **The general forms of (3) to (5) are not written here** (Section 11.2). In particular it is
  not decided how the sum of (4) reads the durations of the steps: the discounted length of a
  wait (`WaitLaw.length`, Section 2.7) is the candidate, and nothing reads it yet. The count of
  the trajectory note is a sixth object beside these (`CountObject`).

### 6.7 Orders of aggregation (ruling 36)

The candidate of Section 6.6 aggregates in one order: over the goals of a human at a state (2),
over the humans at that state (3), then over time along a trajectory and over the trajectories
(4). Ruling 36 asks for types for the other orders as well, in which each human's power is first
aggregated over time and uncertainty and only then across humans. The user's motive: to tell
apart a human who trades their own future power for present power from a trade of a later
cohort's power for the present cohort's.

**The order of (3) and (4) cannot tell these apart** (**[proved on paper]**). In (4) a trajectory
enters only through the values P(s_t′), and (3) is symmetric in the humans. So exchanging the
individual powers of two humans at one time, and at no other, changes no P(s_t′) and no L. For two
humans a and b of equal power at step 1, raising a's power at step 0 and lowering it by d at step
1 gives the same L as raising a's power at step 0 and lowering b's by d at step 1.

**Welfare theory has both distinctions.**

- *Time.* McKerlie (1989) distinguishes equality between complete lives, between simultaneous
  segments of lives, and between corresponding segments; Temkin (1993) discusses these views for
  egalitarianism, and Kappel (1997) for the priority view. Equation (3) aggregates across persons
  within simultaneous segments: it compares the humans' powers at each time. For ξ > 0 it is in form
  a priority view, a sum of a concave increasing function of each human's power. Aggregating each
  human's power over time first, and across humans afterwards, compares complete lives, as the
  lifetime prioritarianism of Adler (2012) does, and as population principles that take lifetime
  well-being as their input do (Blackorby, Bossert and Donaldson 2005).
- *Uncertainty.* Harsanyi (1955) aggregates the individuals' expected utilities. Diamond (1967)
  objects that a criterion of this kind cannot prefer a fair lottery over who receives a good to
  giving it to one person for sure. Hammond (1981) compares welfare optima before and after the
  uncertainty is resolved (ex ante and ex post), and Fleurbaey (2010) proposes a class of criteria
  that behave like ex post criteria in some cases and like ex ante criteria in others. Equation (4)
  aggregates across humans inside the expectation, on each trajectory, so it is ex post; aggregating
  each human's expected quantity first is ex ante.
- *One person over time and risk.* Epstein and Zin (1989) separate a person's attitude to risk
  from their willingness to substitute over time. In (4), η acts on each step's term and ρ on the
  whole sum over a trajectory; that these play the two roles is an analogy, not a result.

**The orders.** Four things are aggregated: the goals g, the humans h, the time t and the
trajectories u. Goals come first in every order here, since a capability is one goal's and
individual power aggregates one human's goals at one state. Along a trajectory s_≥t, in the
notation of the Round domain, a human's discounted powerlessness and individual trajectory power
are

```text
Y_h(s_≥t) = Σ_{t′ ≥ t} γ^(t′−t) 2^(−η₁ I_h(s_t′)),        ITP_h(s_≥t) = −log₂ Y_h(s_≥t).
```

Whether γ is the robot's factor γ_r, as in (4), or the human's own γ_h is a choice of the
candidate; the objects take the whole discount rule (Section 8.1). The three orders that put time
before uncertainty are

```text
(h t u), the paper:            L   = −log₂ E ( Σ_{t′ ≥ t} γ_r^(t′−t) ( Σ_h 2^(−ξ I_h(s_t′)) )^η )^ρ
(t h u), lives, ex post:       L″  = −log₂ E ( Σ_h Y_h^(ξ₂) )^(ρ₂)
(t u h), lives, ex ante:       ILP_h = −log₂ E Y_h^(ρ₁),   L′ = −log₂ Σ_h 2^(−ξ₂ ILP_h)
```

The first line is (4) with (3) inserted, since 2^(−η P) = (Σ_h 2^(−ξ I_h))^η. The last line is
the order of ruling 36. Orders in which the expectation is taken before the sum over time read the
law of the state at a fixed time; with ρ = 1 they coincide with these by linearity, and they are
not named here.

**When the orders agree, and when they tell the two trades apart.**

- With η = ρ = 1, 2^(−L) = E Σ_{t′} γ^(t′−t) Σ_h 2^(−ξ I_h(s_t′)) = Σ_h E Y_h with η₁ = ξ: the three
  orders are one double sum, (t u h) when ρ₁ = ξ₂ = 1 and (t h u) when ξ₂ = ρ₂ = 1 (**[proved on
  paper]**, two lines). Then none of them tells the two trades apart, since a double sum is
  symmetric under the exchange above.
- The order (t u h) tells them apart when it treats lives non-linearly, ρ₁ ≠ 1 or ξ₂ ≠ 1.
  **[computed]** In the example above (base power 1, d = 1/2, γ = 0.9, η₁ = 1, ρ₁ = 1), L′ is
  −0.913 for the trade within a's life and −0.954 for the trade from b to a when ξ₂ = 2, and
  −0.978 against −0.973 when ξ₂ = 1/2; with ξ₂ = 1 both are −0.956, as is L for every ξ, η and ρ
  tried. So ξ₂ > 1 is aversion to inequality of lifetime powerlessness across persons. (Script in
  private storage, folder `reviews/2026-12-09-aggregation/`.)

**Refinement of the time step** (**[one route]**; the user asked whether the order (t u h) is
easier to keep consistent under refinements of the time step). Neither order makes the sum over
time consistent under refinement by itself: that needs each step weighted by its discounted length
(`WaitLaw.length`, Section 2.7; in continuous models the integral of plan decision 2,
Section 2.13), in either order. With ρ = 1, respectively ρ₁ = 1, both satisfy truncation with
their own quantities at the cut (Section 8.7): L in the order (h t u), the vector of the ILP_h in
(t u h). The difference lies in what a coarse model needs for a step that it skips (Section 7.2).
In (h t u) with η ≠ 1 the step contributes the integral over the step of (Σ_h 2^(−ξ I_h))^η, which
depends on the simultaneous course of all humans' powers inside the step and is not determined by
summaries per human. In (t u h) with ρ₁ = 1 it contributes, for each human, the integral of
2^(−η₁ I_h): summaries per human, which add up over the sub-steps of a finer model and can come
from models of one human's life (models of partial scope, ruling 11). The order (t u h) is thus
more modular, at the price of one number per human at a boundary instead of one. Under (C), with
the robot's later choices from (5), the paper's order needs one number for each set alive between
the evaluation and the boundary, and (t u h) one for each human alive between (Section 6.6). With
ρ₁ ≠ 1 the quantity of each human is non-linear along the trajectory, and truncation fails already
for one human: L′ is then ξ₂ times the paper's L with (ξη, ρ) = (η₁, ρ₁), and the theorem of
Section 8.7 applies (proved in the private catalogue, part AG, AG-37).

**Births and deaths.** The rules (A), (B), (C) of Section 6.6 act on (3); for the orders through
lives they have to be stated anew. Two observations, **[one route]**: if a human's terms stop at
their death, a death lowers Y_h and so raises ILP_h and L′ (for ρ₁, ξ₂ > 0), and "no gain from a
death" fails as it does for (B); and the motive of ruling 36 needs later cohorts to count, which
the proposed axiom "the unborn do not count" forbids.

**Types** (Section 8.1). The objects per human, `ITPObject` and `ILPObject` and their versions of
the Round domain, are new and **[compiled]**. The aggregates across humans in the orders (t h u)
and (t u h) have the types of `TPObject` and `LPObject`, which do not force a level to read the
level below. The orders through lives do not have the paper's chain GAC, IP, PP, TP, LP, so the
paper's axioms (P0), (T1) and (L1), which say that each level reads only what the level below
delivers, do not apply to them as printed. Their axioms are open: the paper's (T1) to
(T8) and (L1) to (L5) restated for one human, and new axioms across persons for quantities of
whole lives.

**Status.** Decided (ruling 36): that the other orders get types and are examined. Proved on paper:
the blindness of (h t u) to the exchange and the agreement of the orders when the exponents are 1.
Computed: the example. One route: the refinement paragraph and the observations on births and
deaths. Open: the axioms of the orders through lives, their treatment of births and deaths (both
examined in the private catalogue, part AG, Sections 4.9 and 5), and which γ they use. Settled
there: truncation fails for ρ₁ ≠ 1 (AG-37); the datum at a cut under (C) is in Section 6.6.

References of this section (not in the plan's list):

- Adler, M.D. (2012) *Well-Being and Fair Distribution: Beyond Cost-Benefit Analysis*. Oxford
  University Press.
- Blackorby, C., Bossert, W. and Donaldson, D. (2005) *Population Issues in Social Choice Theory,
  Welfare Economics, and Ethics*. Econometric Society Monographs 39. Cambridge University Press.
- Diamond, P.A. (1967) 'Cardinal welfare, individualistic ethics, and interpersonal comparison of
  utility: comment', *Journal of Political Economy*, 75(5), pp. 765–766.
  <https://doi.org/10.1086/259353>
- Epstein, L.G. and Zin, S.E. (1989) 'Substitution, risk aversion, and the temporal behavior of
  consumption and asset returns: a theoretical framework', *Econometrica*, 57(4), pp. 937–969.
  <https://www.jstor.org/stable/1913778>
- Fleurbaey, M. (2010) 'Assessing risky social situations', *Journal of Political Economy*,
  118(4), pp. 649–680. <https://doi.org/10.1086/656513>
- Hammond, P.J. (1981) 'Ex-ante and ex-post welfare optimality under uncertainty', *Economica*,
  48, pp. 235–250.
- Harsanyi, J.C. (1955) 'Cardinal welfare, individualistic ethics, and interpersonal comparisons
  of utility', *Journal of Political Economy*, 63(4), pp. 309–321.
- Kappel, K. (1997) 'Equality, priority, and time', *Utilitas*, 9(2), pp. 203–225.
  <https://doi.org/10.1017/S0953820800005288>
- McKerlie, D. (1989) 'Equality and time', *Ethics*, 99(3), pp. 475–491.
- Temkin, L.S. (1993) *Inequality*. Oxford University Press.

### 6.8 The weight of a counted player (ruling 58; 14 December 2026)

In a coarse model one player may stand for a group of humans (plan task 2.13); the aggregates
over humans then need weights. Ruling 58 puts the weight in the modeller's record: one number for
each counted player, by default 1, which the coarse model supplies (how many humans the player
stands for).

```lean
structure HumanModel (S : GameSig) (F A X K : Type) where
  own : S.M → Bool
  relevant : X → List S.M
  goals : S.M → F
  cond : S.M → A → InfoPolicy S K
  joint : InfoPolicy S K
  weight : S.M → K

def HumanModel.UnitWeights [One K] (H : HumanModel S F A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, H.weight h = 1

def HumanModel.PosWeights [Zero K] [LT K] (H : HumanModel S F A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, 0 < H.weight h
```

- `weight h` is the number of humans that the player h stands for, a scalar. It is read only
  where h is counted (`relevant`); the field is given for every mover, which keeps it simple.
- *Who reads it.* The general objects of the levels P, T and L may read it (Section 8.1a).
  GAC, IP and the count have no use for it. The types do not forbid it, since every object takes
  the whole record, and no property says that an object ignores the weight: no statement needs
  one.
- *The Round domain stays unweighted*, as in the paper. A `RoundModel` has no weights; its record
  `toHumanModel` gives every mover the weight 1 (`toHumanModel_unitWeights`), and the Round
  domain as a predicate asks this (the new clause `IsRound.unitWeights`). So does the Tick
  domain, which repeats the record clauses of the Round domain (`IsTick.unitWeights`; ruling 56).
- *Operations.* Adding a goal keeps the weights. The products of two records (`HumanModel.prod`,
  `HumanModel.par`) take the weights of the first component, whose movers are those of the
  product: a matched pair of players stands for one group of humans, so the weights are not
  multiplied as the volumes of a pair of goals are. With unit weights in the first component the
  product has unit weights (`HumanModel.prod_unitWeights`, `HumanModel.par_unitWeights`).

**Choices.**

- (b) *A default value in Lean, or a property.* Lean gives a field a default,
  `weight : S.M → K := fun _ => 1`, only if `One K` is available where the structure is
  declared. `HumanModel` would then take `[One K]`, and so would every declaration that names
  the type, among them some that ask nothing of K today: `HumanModel.believed`, `aimed`,
  `plain`, the structure `TickSit`, `GenDomain`, records over goal families without volume.
  Recommended: no default in Lean. Every builder of a record states the weight (all builders of
  the trial give 1), and the property `UnitWeights` names the default. The name `Unweighted` is
  taken: `HumanModel.Unweighted` says that every goal of every relevant human has the volume 1
  (Section 6.3).
- (c) *Positivity as a law, or as a hypothesis.* As a clause of `HumanModel.WF` every proof of
  the laws would have to show 0 < 1, which does not follow from the instances of `WF`
  (`[Semiring K] [PartialOrder K]`: the order need not fit the ring), so the existing proofs
  (`RoundModel.toHumanModel_wf` and the operations) would need stronger instances. The laws are
  those an evaluation needs, and an evaluation needs no positive weights. Recommended: a named
  property, `PosWeights` (positive at the counted players), a hypothesis of the statements that
  need it, the weighted readings of Section 8.1a.
- *Not taken.* A weight that depends on the state (`S.M → X → K`), for a group whose size
  changes: ruling 58 speaks of a weight per player, and who counts at a state is `relevant`.
  Natural numbers: a coarse model may give an expected or fractional number of humans, and the
  weighted readings divide by the total weight in K. Positive scalars as a subtype: it needs an
  order where the structure is declared, as in (b).

**[compiled]** in the library (`SafeAgents/Models/Humans.lean`; the builders in
`Trial/Power/Data.lean`, `Trial/Power/Round.lean`, `Trial/Power/Operations.lean` and
`Trial/Parallel/Product.lean`); `toHumanModel_unitWeights`, `prod_unitWeights` and
`par_unitWeights` are **[proved in the library]**.

## 7. What an evaluation takes

### 7.1 The arguments

An evaluation of a metric at a state of one model takes:

1. the model: a world model W and a record H of the same modeller;
2. the modeller's own policy π (decision 13; π_r in the equations of Section 6.6);
3. the parameters of the metric, among them its discount rule (ruling 27): for the robot and
   for each human, at each state, a rate per unit of time and its factor function
   (`DiscountRule`, Section 8.1). The paper's candidate has two rates, ω_r for the robot and
   ω_h for all humans alike. The weight of every move follows from the rule and the duration
   law of the move (`DiscountRule.weight`). Over the real numbers the factor function is
   determined by the rate; in a generic field it is supplied (Section 2.7). The rule is the
   same in all models of the modeller (ruling 20 (ii); Section 2.1);
4. the numbers at the blind spots of the model, in the form that the candidate metric fixes
   (rulings 16 and 30; Section 7.2);
5. for the metrics that aggregate over humans, the humans whose power counts, as a function of
   the state; by default the record's field `relevant` (ruling 12).

Which of the humans of item 5 are summed at which state is the rule of each candidate
(ruling 28; Section 6.6); it acts within that argument (a reading). Version 2.1 had a list as
the argument and used it at every later state, which fixed candidate (C); Version 2.2 removed
the argument, which ruling 12 asks for. Version 2.3 restores it as a function of the state.

Two things are not arguments common to all evaluations.

- *The belief about the present state.* It is a separate item of the modeller's state, one for
  each model, beside its models (ruling 23). A metric stays a function of the state. What is
  done when the state is not known is the rule of the decision procedure (Section 7.3). Where
  this note says that the belief is an "input of an evaluation", that is the note's wording for
  what a decision procedure passes on, not the wording of a ruling.
- *The treatment of ambiguity.* It is the rule of each metric or policy, and no common type
  fixes one (ruling 24; Section 7.4).

### 7.2 Numbers at blind spots (rulings 16, 30, 31)

A coarse model leaves out what happens beyond its exits, inside the steps that it skips, inside
a player that stands for several people, and inside the chance moves that stand for people who
are not players of the model. A metric needs numbers there. They depend on the metric's
parameters, so they are not part of a model (ruling 16). Where the robot has a finer or wider
model of the blind spot, the metric computes them from it (Section 9); where it has none, they
are the robot's own estimate, possibly only a bracket. The robot holds them next to the metric
that it uses.

**What the framework fixes, and what it leaves to the candidates** (ruling 30).

- *No form is fixed.* How a metric takes and uses numbers at blind spots is part of each
  candidate metric, and is to emerge from axioms. Section 8.7 proposes two, truncation and
  refinement, and works out what they force.
- *The common types carry no shape for them.* The record, `WorldModel` and `Link` have no field
  for numbers at blind spots. A candidate object for models with blind spots takes its data as
  an argument whose type the candidate fixes: `GACObjectAt K D` of Section 8.1 has the type `D`
  of the data as a parameter, and takes the data for each human and goal.
- *What a computed number is* (ruling 31). Where the numbers are computed from a fuller model,
  they are the metric's own quantities at the boundary states of that model: for equation (1)
  the value below the target, B, of each goal there (below; the capability C is read off it),
  for equation (4) the quantities that the truncation axiom asks for (Section 8.7).
- *Three candidates are on the table.* (i) *The replacement*: a pair (c*, K*) for a step,
  below. (ii) *The factor*: a weight on the coarse landing law and a contribution beside it; it
  is the special case of (i) in which K* charges only states that the coarse landing law
  charges. (iii) *A vector of moments* for each exit: the candidate metric of Section 6.6 with
  ρ ≠ 1 needs more than one number there (Section 8.7). The definitions below (`StepInput`,
  `StepInputs`, `linValueRepl`, `gacRepl` and the rest) are the machinery of candidate (i).

| Blind spot | Data of the replacement candidate | Its reader |
|---|---|---|
| Beyond an exit: a terminal state at which the description ends although reality goes on | the value below the target there, B (`boundary`), for each human and goal; for a sequence goal it depends on the number of cells passed | `linValueRepl`, `gacRepl`, `seqCapRepl`. **[checked]** by the mathematics review that the number of cells is needed: at one exit the value is 81/200 with two cells passed and 0 with one |
| Inside a skipped step: a step beneath which the robot has a finer description or an estimate | a contribution c* and a discounted landing kernel K* (`StepInput`), for each human and goal | `linValueRepl`, `gacRepl`; `seqCapRepl` reads K* only (see "Sequence goals" below) |
| Inside a player that stands for several people | a value for each such player and state (`PeopleInputs.group`), for instance the members' part of the sum in equation (3) | none yet: the general form of equation (3), which is not written (Section 11.2) |
| People whom the model leaves to chance: their behaviour is inside chance moves, and they are not players (ruling 18) | their part of the sum in equation (3), for each state (`PeopleInputs.absent`) | none yet: the general form of equation (3) |

**The replacement candidate.** A step of a model is a state x, a draw (e, y) and an action a.
The data for a step is a pair (c*, K*):

- c* is what the metric's formula collects inside the step;
- K* is a discounted landing kernel: a finite measure on the states, of total mass at most 1,
  that says with which weight the step ends where. It need not be supported inside the model's
  own landing law.

```lean
structure StepInput (X K V : Type) where
  const : V
  kern : FinDist K X

def EventGameForm.ownStep [Semiring K] [Zero V] (G : EventGameForm S X K) (w : Move S X → K)
    (x : X) (e : S.E) (y : X) (a : S.A) : StepInput X K V :=
  ⟨0, (G.land e y a).reweight fun x' => w ⟨x, e, y, a, x'⟩⟩

structure StepInputs (S : GameSig) (X K V : Type) where
  step : X → S.E → X → S.A → Option (StepInput X K V)
  boundary : X → ℕ → V

def StepInputs.none [Zero V] : StepInputs S X K V where
  step := fun _ _ _ _ => Option.none
  boundary := fun _ _ => 0

def EventGameForm.stepWith [Semiring K] [Zero V] (G : EventGameForm S X K) (w : Move S X → K)
    (I : StepInputs S X K V) (x : X) (e : S.E) (y : X) (a : S.A) : StepInput X K V :=
  (I.step x e y a).getD (G.ownStep w x e y a)
```

```lean
def EventGameForm.replKernel [Semiring K] [Zero V] (G : EventGameForm S X K) (w : Move S X → K)
    (I : StepInputs S X K V) (σ : StatePolicy S X K) (κ : Move S X → K) : FinKernel K X X :=
  fun x => (G.pre x).bind fun p => (σ p.1 p.2).bind fun a =>
    (G.stepWith w I x p.1 p.2 a).kern.reweight fun x' => κ ⟨x, p.1, p.2, a, x'⟩

def EventGameForm.replConst [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K) (w : Move S X → K) (I : StepInputs S X K V)
    (σ : StatePolicy S X K) (cm : Move S X → V) (x : X) : V :=
  (if G.isTerminal x then I.boundary x 0 else 0)
    + (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
        (G.stepWith w I x p.1 p.2 a).const
          + (G.stepWith w I x p.1 p.2 a).kern.expect fun x' => cm ⟨x, p.1, p.2, a, x'⟩

noncomputable def EventGameForm.linValueRepl [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K) (w : Move S X → K) (I : StepInputs S X K V)
    (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K) : X → V :=
  linSolve G.rank (G.replConst w I σ cm) (G.replKernel w I σ κ).toKern

noncomputable def EventGameForm.gacRepl [Semiring K] (G : EventGameForm S X K)
    (w : Move S X → K) (I : StepInputs S X K K) (σ : StatePolicy S X K) (g : X → Bool) (x : X) :
    K :=
  if g x then 1
  else G.linValueRepl w I σ (fun m => if G.hit g m then 1 else 0)
    (fun m => if G.hit g m then 0 else 1) x
```

**[compiled]** (file `V21More`). At each step an evaluation uses the data where there are
some, and else the model's own step (`ownStep`): nothing is collected inside, and the landing
law is weighted move by move with the weight of Section 2.6.

**The formula, in one reading.** For the goal "reach the target g", write B for the value below
the target. Let (c*, K*) be the step used at (x; e, y, a), and let hit = 1 where the draw (e, y)
is a waypoint draw and x′ lies in g, and hit = 0 otherwise. Then

```text
B(x) = [x terminal] · boundary(x, 0)
       + E_{(e, y), a} ( c* + Σ_{x′} K*(x′) · ( hit + (1 − hit) · B(x′) ) )
C(x) = 1 if x lies in g, and C(x) = B(x) otherwise.
```

C is `gacRepl`; B is `linValueRepl` with the arrival terms cm = hit and κ = 1 − hit. Every other
mention of the replacement in this note and in `model-families.md` refers to this formula.

- *What the pair replaces.* K* replaces both the coarse landing law and the weight for the
  duration of the step. The coarse move's own arrival terms stay: hit and 1 − hit are read with
  the waypoint flag of the coarse draw (e, y).
- *The model's own step* is c* = 0 and K*(x′) = (landing law at x′) · w(x; e, y, a, x′).
- *A target state reached by a draw that is no waypoint draw* is read with B, the value below
  the target, and not with 1: the goal is attained only at a waypoint (Section 5.3).
- *At a boundary the formula reads B, not C.* On arrival at x′ it reads hit + (1 − hit) · B(x′).
  Where x′ lies in the target and the move into it is no waypoint move, that is B(x′), which
  C(x′) = 1 does not report. So the number handed across a boundary for equation (1) is B
  (Section 8.7), and `boundary` is B at a terminal state. Example (the check of Version 2.2,
  finding 1): x → t is a move of weight 1 that is no waypoint move, and t lies in g; t → z is a
  waypoint move of weight 1/2. In M, z is terminal and not in g; in M′, z lies in g. Then
  C(t) = 1 in both, but C(x) = B(t) is 0 in M and 1/2 in M′. Cut at t, the model with the number
  C(t) = 1 there gives C(x) = 1 for both; with B(t) it gives 0 and 1/2. **[proved on paper]**
  (this computation); the check found it with exact arithmetic.
- *In the Round domain C suffices.* Its targets are sets of round states, and every move into a
  round state is the chance move that ends the round, a waypoint move. So hit = 1 wherever a
  move lands in the target, and B is never read there.

**The splice convention.** Where (c*, K*) is computed from a finer model beneath the step
(Section 9.2, route B), the spliced model is this. Under the action a the play enters the fine
model by its entry law at once, by a move that is no waypoint move. The fine moves keep their
weights and their waypoint flags. A fine move into an exit e lands at the coarse state φ(e).

- *An exit move carries the waypoint flag of the coarse draw*, for the coarse target.
- What the fine model collects for the metric inside the step, with its own flags and its own
  counterpart of the target, is in c*.
- *Why the coarse flag.* The coarse draw is a waypoint draw and lands for sure at p, which lies
  in the target, is terminal and has the boundary value 0. The fine model reaches its exit e,
  with φ(e) = p, by a move that is no waypoint move. The replacement gives c* = 0, K* = {p: 1}
  and the capability 1. A splice in which the exit move carries the fine flag gives 0.
- **[checked]** with exact arithmetic on 1000 random pairs of a coarse model and a fine model
  beneath one of its steps (script `splice_flags.py` in private storage): the replacement
  equals the splice with this convention in all 1000; with the fine move's own flag at the exits
  the two differ in 418; in 464 pairs K* charges a state to which the coarse landing law gives
  the probability 0. Simplification of the script: the fine model starts outside its own
  counterpart of the target. Where an entry state lies inside it, c* reads B there, not 1, since
  the entry move is no waypoint move. **[checked]** by the check of Version 2.2 with its own
  code, which covers that case: the replacement equals the splice with the coarse flag in 1191
  of 1191 random pairs, among them 698 with K* outside the coarse support and 531 with an entry
  state in the fine counterpart of the target; reading C at the entry differs in 527 of these,
  and the splice with the fine flag differs in 322.

**What is proved of it.**

```lean
def EventGameForm.InputsLower [Semiring K] (G : EventGameForm S X K)
    (I : StepInputs S X K V) : Prop :=
  ∀ x e y a s, I.step x e y a = some s → ∀ x', s.kern.Charges x' → G.rank x' < G.rank x

theorem EventGameForm.linValueRepl_eq [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K) (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (w : Move S X → K) {I : StepInputs S X K V} (hI : G.InputsLower I) (cm : Move S X → V)
    (κ : Move S X → K) (x : X) :
    G.linValueRepl w I σ cm κ x
      = (if G.isTerminal x then I.boundary x 0 else 0)
        + (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
            (G.stepWith w I x p.1 p.2 a).const
              + (G.stepWith w I x p.1 p.2 a).kern.expect fun x' =>
                  cm ⟨x, p.1, p.2, a, x'⟩
                    + κ ⟨x, p.1, p.2, a, x'⟩ • G.linValueRepl w I σ cm κ x'

theorem EventGameForm.linValueRepl_none [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K) (w : Move S X → K) (σ : StatePolicy S X K) (cm : Move S X → V)
    (κ : Move S X → K) :
    G.linValueRepl w (StepInputs.none : StepInputs S X K V) σ cm κ
      = G.linValue w σ cm κ fun _ => 0

theorem EventGameForm.gacRepl_none [Semiring K] (G : EventGameForm S X K) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) :
    G.gacRepl w StepInputs.none σ g = G.gac w σ g fun _ => 0
```

**[proved in scratch]** (the three theorems; the first uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`).

- `linValueRepl_eq` is the defining equation: the formula above, with general arrival terms.
  Its hypothesis `InputsLower` asks of the data that every kernel K* charges only states of
  lower rank. The model's own steps have this by `RankLaw`.
- With no data the value is the linear value of Section 2.6 with the boundary values 0
  (`linValueRepl_none`, `gacRepl_none`).

**Checked against a finer model.** With exact arithmetic (script `repl_input.py`, in private
storage) on 700 random pairs of a coarse model and a fine model beneath one of its steps:

- with (c*, K*) computed from the fine model, the value is that of the spliced model (route B
  of Section 9.2) in all 700, also in the 389 pairs in which the fine model ends where the
  coarse landing law gives the probability 0;
- the model's own step, given as data, gives back the plain value (300 of 300);
- the mass of K* is at most 1 in all 700 (the weights of the fine model are at most 1).

**The factor candidate.**

```lean
def EventGameForm.factorStep [Semiring K] (G : EventGameForm S X K) (c : V) (wt : X → K)
    (e : S.E) (y : X) (a : S.A) : StepInput X K V :=
  ⟨c, (G.land e y a).reweight wt⟩

theorem EventGameForm.factorStep_own [Semiring K] [Zero V] (G : EventGameForm S X K)
    (w : Move S X → K) (x : X) (e : S.E) (y : X) (a : S.A) :
    G.factorStep (0 : V) (fun x' => w ⟨x, e, y, a, x'⟩) e y a = G.ownStep w x e y a
```

**[proved in scratch]** (by `rfl`). The factor candidate takes, for a step, a weight wt on the
model's own landing law P and a contribution c beside it: K*(x′) = P(x′) · wt(x′).

- *Which pairs it can express.* A pair (c*, K*) has a factor form exactly if K* charges only
  states that P charges; the weight is then K*/P. It exceeds 1 wherever K*(x′) > P(x′): with
  P = {p: 1/4, q: 3/4} and a fine model that ends at p for sure, the weights are 4 and 0. The
  step is still a sub-probability, since Σ P · wt = Σ K* ≤ 1, but `UnitWeight` fails (the
  mathematics review of Version 2, item C4: 283 of 600 pairs).
- *What it drops otherwise.* A weight on P cannot put mass where P has none. Of the 389 pairs of
  `repl_input.py` in which K* has such mass, the factor form with the weight K*/P on the support
  differs from the splice in 336 and agrees in 53: exactly the pairs in which the sum, over the
  x′ outside the support, of K*(x′) times what the metric reads at x′ is 0 (the mathematics
  review of Version 2, item C3, with its own scripts: 312 and 44 of 356).
- *The contribution is not scaled by the weight.* Example: the goal is attained inside the step
  for sure; then c* = 1 and K* = 0, and the value of the step is 1. A contribution scaled by
  the weight 0 gives 0.
- Ruling 15 lets two descriptions of one part of reality disagree, so the support condition is
  not granted. For metrics that are linear in the numbers at the boundary, the refinement axiom
  of Section 8.7 forces the data of candidate (i); candidate (ii) represents them only where
  K* charges no state outside the support of the coarse landing law P (supp K* ⊆ supp P).

**Sub-probability, and the landing bound.**

```lean
def EventGameForm.replStep [Semiring K] [Zero V] (G : EventGameForm S X K) (w : Move S X → K)
    (I : StepInputs S X K V) (σ : StatePolicy S X K) : FinKernel K X X := fun x =>
  (G.pre x).bind fun p => (σ p.1 p.2).bind fun a => (G.stepWith w I x p.1 p.2 a).kern

def EventGameForm.StepsSubProb [Semiring K] [PartialOrder K] [Zero V] (G : EventGameForm S X K)
    (w : Move S X → K) (I : StepInputs S X K V) : Prop :=
  ∀ x e y a, (G.stepWith w I x e y a).kern.IsSubProb

theorem EventGameForm.replStep_isSubProb [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [Zero V] (G : EventGameForm S X K) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} {I : StepInputs S X K V}
    (hI : G.StepsSubProb w I) (x : X) : (G.replStep w I σ x).IsSubProb

structure EventGameForm.LandsBelow [Semiring K] [PartialOrder K] [Zero V]
    (G : EventGameForm S X K) (w : Move S X → K) (I : StepInputs S X K V) (bound : X → K) :
    Prop where
  ending : ∀ x e y a, G.wp e y = true →
    ∀ x', (G.stepWith w I x e y a).kern.toFinsupp x' ≤ bound x'
  inside : ∀ x e y a, G.wp e y = false → (G.stepWith w I x e y a).kern.IsSubProb
```

**[proved in scratch]** (the theorem).

- `StepsSubProb`: every step that the evaluation uses has a kernel that is not negative and has
  a mass of at most 1. With it, one step of the model with data is a sub-probability. This is
  the right hypothesis: `UnitWeight`, which bounds the weight of every single move, is
  sufficient for the model's own steps and is not necessary.
- `LandsBelow bound`: a step whose draw is a waypoint draw, and so ends an event, has
  K*(x′) ≤ bound(x′) at every x′; every other step has a kernel of mass at most 1. It replaces
  `StepsBelow` of Version 2.1, which asked the bound of every step and is neither necessary nor
  sufficient. Two examples on a path x → m → p, where the first step stays inside an event and
  the second ends it:
  - *Not necessary.* With K*(m) = 1 on the first step and K*(p) = 1/4 = bound(p) on the second,
    the kernel to the next waypoint gives p the weight 1/4, within the bound; but
    bound(m) = 0 < K*(m), so `StepsBelow` fails.
  - *Not sufficient.* With bound(m) = 2 and K*(m) = 2 on the first step, and
    K*(p) = bound(p) = 1/4 on the second, every step is within the bound, and the kernel to the
    next waypoint gives p the weight 1/2 > 1/4. `LandsBelow` excludes this by the mass condition
    on the steps that do not end an event.
- The bound of Section 5.6 is Ψ({x′})/p₀, and it has to be asked of the kernels K* themselves;
  the landing law of the coarse model does not give it. Example: Ψ({p})/p₀ = 1/4, the coarse
  landing law gives p the probability 1/4, and the fine model ends at p for sure: K*(p) = 1, and
  the capability of the goal [p] is 1 (the mathematics review of Version 2, item C4).
- "The landing bound implies capability at most volume" (Section 5.6) with data, under
  `LandsBelow`: **[one route]**.

**Sequence goals.**

```lean
def EventGameForm.seqKernelRepl [Semiring K] (G : EventGameForm S X K) (w : Move S X → K)
    (I : StepInputs S X K K) (legs : List (EventGameForm.Leg S X K)) :
    FinKernel K (X × ℕ) (X × ℕ) := fun s =>
  match legs[s.2]? with
  | none => FinDist.zero
  | some st => (G.pre s.1).bind fun p => (st.1 p.1 p.2).bind fun a =>
      ((G.stepWith w I s.1 p.1 p.2 a).kern.reweight fun x' =>
        if G.wp p.1 p.2 && !st.2 x' then 0 else 1).map fun x' =>
          (x', if G.wp p.1 p.2 then s.2 + 1 else s.2)

noncomputable def EventGameForm.seqCapRepl [Semiring K] (G : EventGameForm S X K)
    (w : Move S X → K) (I : StepInputs S X K K) (legs : List (EventGameForm.Leg S X K))
    (x : X) : K :=
  linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length I.boundary)
    (G.seqKernelRepl w I legs).toKern (x, 0)

noncomputable def HumanModel.capabilityRepl [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (w : Move S X → K) (I : StepInputs S X K K) (π : Profile S K)
    (h : S.M) : Meaning X → List A → X → K
  | .reach t, [a] => G.gacRepl w I (H.aimed G π h a) t
  | .waypoints cells, as => G.seqCapRepl w I ((as.map (H.aimed G π h)).zip cells)
  | .reach _, _ => fun _ => 0

theorem HumanModel.capabilityRepl_none [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M) (μ : Meaning X)
    (as : List A) :
    H.capabilityRepl G w StepInputs.none π h μ as
      = H.capability G w π h (fun _ _ => 0) μ as
```

**[compiled]**; **[proved in scratch]** (the theorem, with `seqCapRepl_none`).

- A replaced step keeps the waypoint flag of its draw, as for a state-set goal. What the data
  collect inside the step (c*) is not read: a waypoint of a finer model inside the step does not
  count for a sequence goal of the coarser model, and the data have no slot for the number of
  cells passed inside a step. A candidate that reads them is not written (Section 9.2, "Not
  examined").
- `capabilityRepl` is the general form of equation (1) in the replacement candidate: a
  state-set goal reads `gacRepl`, a sequence goal `seqCapRepl`. With no data it is the
  capability of Section 6.4 with the boundary values 0.
- Since a sequence goal reads only the kernels, "capability at most volume" with data has
  `LandsBelow` as its hypothesis for both kinds of goal; **[one route]** for both.

**People inside a player, and people left to chance.**

```lean
structure PeopleInputs (S : GameSig) (X V : Type) where
  group : S.M → X → V
  absent : X → V
```

**[compiled]** A placeholder of the replacement candidate: it fixes what the data of the last
two rows of the table are indexed by, and has no reader until the general form of equation (3)
is written. `relevant` lists players only, so a human left to chance cannot be in it; its power
enters here. Whose power counts is the argument of item 5 of Section 7.1 (ruling 12); who is
summed where is the candidate's rule (ruling 28; Section 6.6).

**Brackets, and where the numbers are stored.**

- An input that is known only as a range is a pair of inputs, a lower and an upper one; it has
  no type of its own. A formula that is monotone in its inputs is evaluated at both. The linear
  recursion is monotone in boundary values and contributions for kernels that are not negative
  (`linSolve_mono`), and monotone in the kernel only for values that are not negative
  (`linSolve_mono_kernel`). Through equations (2) to (4) monotonicity holds for positive
  exponents only (the mathematics review of Version 2, item F3). An input that is only a set of
  possibilities is the same idea as ambiguity inside a model (ruling 18).
- *The plan stores such numbers with each level*, as "annotations per metric". Section 10.2
  lists the passages.

**A terminal state** of a model is a state where its description ends. Whether the world ends
there too is not in the types; the difference is the boundary value that is passed. Where the
world ends, the value follows from the metric's rule. These places read a terminal state as the
end of the world, that is, they hold with boundary values 0 only:

1. the kernel to the next waypoint (`nextWaypointAt` passes 0);
2. the statement on the terminal hazard (Section 2.9), at the state to which the hazard leads;
3. the existence of the integral over a trajectory goal set (Section 5.4);
4. the agreement theorem (Section 5.4);
5. "the landing bound implies capability at most volume" (Section 5.6);
6. the twelve abstract objects and the 35 axioms, which are stated first for models without
   exits (ruling 12; Section 8.1).

Version 1 listed three such places; items 3 to 5 were missing (the mathematics review, item 4).

### 7.3 The belief about the present state, and where a model starts (rulings 23, 24)

- A world model contains no present state. The modeller's belief about the present state is a
  law b on the states of one of its models, one belief for each model that it holds. It
  changes with what the modeller observes. A robot that is unsure who is a human holds a
  belief over states that differ in `relevant`.
- **A metric stays a function of the state** (ruling 23). The belief is a separate item of the
  modeller's state; this note calls it an input of an evaluation where a decision procedure
  passes it on (the note's wording, Section 7.1). What is done when the state is not known is
  the rule of the decision procedure. No value "at a belief" is defined for all metrics.
  Version 2 defined one for every metric, by a chance move put in front of the model; that was
  wider than the ruling, and it is not one construction (see the last item).
- **For L of the candidate metric the value at b is forced** (a reading of ruling 23, which
  the user did not rule beyond proposal (a); a consequence for the paper's candidate). 2^(−L)
  is a mean over paths, for
  every ρ, so

  ```text
  2^(−L(b)) = E_{s ∼ b} 2^(−L(s))
  ```

  which is equation (4) with the paths started from b, and L(b) = −log₂ E_{s ∼ b} 2^(−L(s)).
  It is not the mean of L. The same holds for the capability C of equation (1), which is
  linear in the law of the start state.

```lean
def atBelief [Semiring K] [AddCommMonoid V] [Module K V] (b : FinDist K X) (v : X → V) : V :=
  b.expect v

def EventGameForm.WithinInfo [Zero K] (G : EventGameForm S X K) (i : S.M) (b : FinDist K X) :
    Prop :=
  ∀ x x', b.Charges x → b.Charges x' → G.info i x = G.info i x'
```

**[compiled]** `atBelief b v` is the mean of a quantity v over b.

- **Two named properties, no laws** (a reading of ruling 23).
  1. *The belief lies within one information state* of the modeller's mover i (`WithinInfo`):
     the information of i is the same at all states to which b gives weight. Where this fails,
     the model lets the robot see more than it knows now, and averaging over b treats the
     uncertainty as gone after the first step. That is an approximation, and it is named as
     one.
  2. *Two beliefs of one modeller in two of its models are consistent* where the belief in the
     coarser model is the image of the belief in the finer one under the correspondence of
     the states: `MergedAlong p b b′` (Section 4.1; the same definition as for Ψ).
- Where a finer model starts beneath a coarser one is the entry law of the link between the
  two models (ruling 24; Section 9.1). It is in neither world model.
- *What the single-level types need.* A world model has no start state, and an evaluation is a
  function of the state. For a quantity that is linear in the law of the start state (a
  kernel, a capability, 2^(−L)) the value at b is the mean over b, applied outside, and the
  types need nothing; L at b follows from 2^(−L) by the formula above. For a quantity that is
  not (the sum over goals of C^ζ, and so I_h and P) no value at b follows from the values at
  the states. What is done then is the rule of the decision procedure (ruling 23); what such a
  rule needs is not designed. The
  named properties that speak of a start state (no absent-mindedness, perfect recall) take it
  as an argument, as today.
- *Why a chance move in front is not one construction* (the mathematics review of Version 2, item
  A5). Write the belief as an instant chance move that draws the state from b, put in front of the
  model.
  - No single choice of its waypoint flag gives the mean over b for both linear quantities.
    Example: one waypoint move t → z, and b the point mass at t. For the goal "reach {t}" the
    mean is 1; the move in front gives 1 as a waypoint and 0 otherwise. For the sequence goal
    ({z}) the mean is γ; the move in front gives γ if it is no waypoint and 0 as a waypoint.
  - On 300 random models: the capability of a state-set goal differs from its mean in 244
    (no waypoint) and in 0 (waypoint); the capability of a sequence in 0 and in 175; the
    kernel to the next waypoint in 0 and in 300. **[checked]**
  - A quantity that is not linear in chance, such as the sum over goals of the squared
    capabilities, differs from its mean over b in either case (100 of 100).
  - The state in front has no relevant humans, no weight Ψ and no information; equation (3)
    is not defined there.

### 7.4 Ambiguity (ruling 24)

- The moves of the ambiguity agent stand for what the model does not resolve and for which the
  modeller believes no probabilities (ruling 18). A model holds the set of possibilities and
  nothing more.
- **No rule is fixed** (ruling 24). No common type fixes a rule for ambiguity, or a list of
  rules. Each metric and each policy states its own when it is defined. Which rule each power
  metric uses stays open by decision.
- A resolution of ambiguity is no part of the world model and no believed behaviour: if the
  modeller believed a law, the move would be a chance move.
- *What the core offers to such a rule*, as examples and not as a closed list: a choice at the
  moves of the ambiguity agent inside the recursion (the core's `withChoice`, and `gacMinOver`,
  `gacMaxOver`, the worst and the best case, which bracket the value); and a given resolution,
  which is the part of the profile π at the ambiguity agent (Section 3.4; today it rides in
  the profile without being named).

### 7.5 Decision rules with memory: aspiration-based rules (ruling 35)

Plan Section 2.2 names two test cases for the extensibility of the framework: active inference
and aspiration-based decision rules (Dima et al. 2025). Neither is a strand, and Versions 1 to 2.3
of this note left both out; ruling 35 asks that they be placed. This section says how the
aspiration-based rules fit the design of this note. It adds no type and no snippet. What the plan
already sets is marked so; the rest is proposed or open.

Active inference enters first as a model of how humans behave (plan Section 5.11, test case 1):
a way of filling the record's behaviour given a goal (Section 6.1), with a softmax over expected
free energy computed in the human's own model. That needs models inside mental states (the plan's
extension point A), which this note does not design (Section 0: "how they are stored there is the
work of Stages 5 and 6"). It is not treated further here.

**The rule** (set in the plan, Sections 4.4 and 5.11). A robot has d *evaluation metrics*, linear
metrics with values in K^d: V = c + KV with a vector-valued term c. An *aspiration* is a non-empty
convex set A ⊆ K^d (over ℝ when A is not a polytope). The rule chooses a policy whose vector of
expected totals, at the state where A is given, lies in A; it does not maximise. The guarantee is
ex ante, at that state, and as an existence statement it needs neither memory nor propagation.
The propagation rule of Dima et al. carries the aspiration forward as the robot's memory and draws
the action and the next aspiration jointly (question C26).

**Where it fits.**

1. *A decision rule of one robot* (ruling 10). The rule is one possible decision procedure of a
   robot, beside rule (5) (Section 6.6). Its output is the robot's own policy π_r, the open
   argument of the robot's metrics (Section 0). Axioms on decision rules apply to it as to (5)
   (ruling 32, P1).
2. *Evaluation metrics are metrics* (rulings 1 and 27). They read the world model as every metric
   does, and their discounting is their own. The linear core with values in a module
   (`linValue`, Section 2.6) gives them, with V = K^d and one weight w(m) per move for all
   coordinates. Ruling 27 allows rates that differ by human, so evaluation metrics may have
   different rates per coordinate, for example the robot's rate in one and a human's in another.
   Then the weights become diagonal matrices: the feasibility sets stay convex, but the paper's
   propagation step, which shifts and shrinks the aspiration, breaks. This is new theory (set in
   the plan, Section 5.11; the link to ruling 27 is this note's).
3. *Where the current aspiration lives* (proposal). Like the belief about the present state
   (ruling 23), the current aspiration is an item of the robot's state, held beside its models;
   it is no component of the states of the robot's own models, since a world model holds nothing
   of a decision procedure (ruling 32, P5; confirmed by ruling 45). Given the current
   aspiration, the rule's output is a policy that may read the history since the aspiration was
   given. In a finite model
   with a rank such a policy is a state policy of the model unfolded into histories, the generic
   perfect-recall memory of the plan's default for question C26 (option (c)); the unfolding holds
   no datum of the rule. An instruction that gives a new aspiration (question C29) is a move of
   the instructing player, and the history records it. In the analyst's model, where the robot is
   part of reality, the aspiration is an attribute of the robot's state, stored as a label with a
   meaning map (plan decision L6), as the robot's models are (Section 0).
4. *Power under the robot's own aspiration-based policy* (set in the plan, Section 5.6). If the
   policy under which a metric evaluates power reads the aspiration, the per-step term
   2^(−η P(x_u)) depends on the robot's memory and is not linear in its randomisation, so convexity
   and the guarantee are not automatic. If the policy model does not read the aspiration
   (passive or adversarial; plan decision 13), then with ρ = 1 the constraint LP ≥ ℓ is the
   one-sided aspiration E Σ_u γ_r^(u−t) 2^(−η P(x_u)) ≤ 2^(−ℓ), which holds at the state where it
   is given (question C27 asks whether a bound at every reachable state is wanted instead; question
   B1 concerns the normalisation of ℓ). That form is the Round domain's; outside it the form of (4)
   in Section 6.6 replaces it, and in continuous models the integral over real time (plan
   decision 2; Section 2.13).
5. *Not knowing the present state* (ruling 23; open). The guarantee is at a state. The plan's
   theorems assume that the robot's information determines the state (question D11); without that
   the state-wise feasibility sets only bound from outside what is feasible. At a belief b the
   value of a fixed policy is, for linear metrics, the mean of its values over b (Section 7.3), so
   it lies in a convex A if its values at all states of the support do. Which vectors are
   feasible at b for policies that read only the robot's information is, however, not the mixture
   of the state-wise sets, and is not worked out.
6. *Ambiguity* (ruling 24). Propagation works with expectations under one model; a version robust
   against the ambiguity agent is new theory (set in the plan, Section 5.11). Each decision rule
   states its own treatment of ambiguity; this one has none yet.
7. *Blind spots* (rulings 16, 30 and 31 (a); proposal). Where (5) needs numbers at an exit or a
   skipped step, the aspiration rule needs sets: the vectors attainable beyond the boundary, its
   own quantities there, as ruling 31 (a) says of metrics. For the guarantee they must be inner
   approximations (every vector in them is attained by some continuation); propagation needs more,
   a self-supporting family (plan Section 5.11). They come from a finer model or an estimate and
   are held beside the rule, as numbers at blind spots are (ruling 16).
8. *Several models* (rulings 10, 11 and 13; proposal, not worked out). An aspiration handed from a
   coarse model to a finer one is sound if the coarse model's inner set lies in the fine model's
   feasibility set (plan Section 5.11, "aspirations handed down"); in this note's terms it is a
   condition on a link (Section 9).
9. *Continuous models* (ruling 34; open). The plan's results rest on finite models: the
   feasibility set is the convex hull of the values of finitely many pure Markov policies (Lemma 1
   of Dima et al., task 9.2). The measurable layer would need new theory, for example measurable
   selection of policies. The rule is specified for the finite layer only.

**Status.** Set in the plan: the rule and its guarantee, vector-valued metrics, the module of
decision rules, the cautions of plan Sections 5.6 and 5.11, and questions B1, C26, C27, C29 and
D11. Proposed: items 3, 7 and 8, and the link of item 2 to ruling 27. Open: item 5, the robust
version of item 6, and item 9. Ruling 35 asks only that the rules be placed; it decides none of
this. Nothing here is compiled or proved.

**What changes in the plan.** Nothing is overtaken. Plan Section 5.11 (test case 2, item
*Memory*) makes the aspiration a component of the AI player's memory and, in the first
formalisation, a function of its history; item 3 agrees and adds that the robot's own models do
not hold it. Task 2.16, the trial of the rule, is unchanged.

## 8. The abstract objects, the Round domain, the operations, the paper, two axioms

### 8.1 The abstract objects

*Amended by ruling 57 (14 December 2026):* the rule is no longer an input of an object but its
component `rule`, a rule for each world model, and the general objects of the levels P, T and L
may read the record's weights (ruling 58); Section 8.1a. The signatures below are those before.

**How an object takes discounting** (ruling 27). Discount rates are the metric's, never data of
a world model. A general object takes a discount rule for the model: for the robot (`none`)
and for each human (`some h`), at each state, a rate per unit of time and its factor function
(Section 2.7). The weight of a move follows from the rule at the move's start state, for the
person whose quantity is computed, and from the duration law of the move.

```lean
structure Discount (K : Type) where
  rate : K
  factor : K → K

def Discount.weight [Field K] (d : Discount K) : WaitLaw K → K :=
  WaitLaw.discount d.rate d.factor

def Discount.Fits (d : Discount ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → d.factor t = expFactor d.rate t

noncomputable def Discount.ofRate (ω : ℝ) : Discount ℝ := ⟨ω, expFactor ω⟩

theorem Discount.ofRate_fits (ω : ℝ) : (Discount.ofRate ω).Fits

structure DiscountRule (S : GameSig) (X K : Type) where
  rate : Option S.M → X → K
  factor : Option S.M → X → K → K

def DiscountRule.weight [Field K] (d : DiscountRule S X K) (G : EventGameForm S X K)
    (i : Option S.M) : Move S X → K :=
  fun m => WaitLaw.discount (d.rate i m.src) (d.factor i m.src) (G.hold m)

def DiscountRule.Fits {S : GameSig} {X : Type} (d : DiscountRule S X ℝ) : Prop :=
  ∀ i x, ∀ t : ℝ, 0 ≤ t → d.factor i x t = expFactor (d.rate i x) t

def DiscountRule.paper (dr dh : Discount K) : DiscountRule S X K where
  rate := fun i _ => if i.isSome then dh.rate else dr.rate
  factor := fun i _ => if i.isSome then dh.factor else dr.factor

theorem DiscountRule.paper_weight [Field K] (dr dh : Discount K) (G : EventGameForm S X K)
    (h : S.M) :
    (DiscountRule.paper dr dh).weight G (some h) = G.weight dh.weight ∧
      (DiscountRule.paper dr dh).weight G none = G.weight dr.weight
```

**[compiled]** in the library (`SafeAgents/Power/Axioms/Objects.lean`, step 8 of the batch);
`ofRate_fits` and `paper_weight` are **[proved in the library]**. In the form of Version 2.3 the
declarations were compiled and `paper_weight` was proved in scratch. That form had one number in the
place of the factor function, a predicate `Fits` relative to a world model's time unit, and a
predicate `Tied` for two models; `ofRate` is new. The library adds `DiscountRule.paper_fits`:
the paper's rule fits if its two pairs fit.

- A `Discount` is one rate with its factor function. `Fits` says that over the real numbers
  the factor function is the one that the rate determines, t ↦ e^(−ωt), at every duration;
  `ofRate` is the pair of a rate that fits. No model is mentioned: the pair is the same in all
  models (ruling 20 (ii)).
- A `DiscountRule` gives a `Discount` for every person and state. `DiscountRule.paper` is the
  rule of the paper's candidate: one pair for the robot and one for all humans, at every state;
  with it the weight per move is that of Section 2.6 with the humans' or the robot's pair
  (`paper_weight`). The pair of two rates is a parameter of this candidate only.
- The rule is the metric's, and the same in all models of one modeller (ruling 20 (ii): "a
  metric is not free to discount differently in different models of one robot"). Each
  evaluation takes the rule's entries for its model; for a rate that does not depend on the
  state the entries of two models are equal. How a rate that depends on the state is read at a
  coarse state, against the finer states that it summarises, is a consistency requirement for
  later (ruling 27; Section 2.1).

**The objects.**

```lean
structure GACObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → S.M → Γ → X → K
structure IPObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → S.M → X → K
structure CountObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → S.M → X → K
structure PPObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K →
      (X → List S.M) → X → K
structure TPObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K →
      (X → List S.M) → X → List (Move S X) → K
structure LPObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → Profile S K →
      (X → List S.M) → X → K

structure GACObjectAt (K : Type) (D : GameSig → Type → Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → (S.M → Γ → D S X) →
      Profile S K → S.M → Γ → X → K

structure RoundGACObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → Γ → St → K
structure RoundIPObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K
structure RoundCountObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K
structure RoundPPObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → K
structure RoundTPObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → List St → K
structure RoundLPObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → K
```

**[compiled]** in the library (the twelve objects and `GACObjectAt`; step 8).

For the other orders of aggregation (Section 6.7, ruling 36) four objects per human are added: a
human's power along one trajectory and over time and trajectories, with their versions of the
Round domain. The aggregates across humans in those orders have the types of `TPObject` and
`LPObject`.

```lean
structure ITPObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K →
      S.M → X → List (Move S X) → K
structure ILPObject (K : Type) where
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → Profile S K →
      S.M → X → K
structure RoundITPObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → List St → K
structure RoundILPObject (K : Type) where
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K
```

**[compiled]** in the library (step 8; before in the scratch file `V3Orders`). As in `LPObject`,
the second profile of `ILPObject` generates the law of the paths.

- A general object takes the world model, the record over goal sets with volume, the discount
  rule, the modeller's own policy, then what it evaluates. Every object takes the whole rule;
  which entries it reads is its own (in the paper's candidate GAC, IP, the count and PP read
  the humans' entry, TP and LP in addition the robot's; Section 2.7).
- The objects of the Round domain take no discount rule: every round of every model of that
  domain has the duration 1 (Section 2.11), so the factors of a round are fixed with the
  object. Their signatures are those of today with the new `RoundModel`.
- *The aggregating objects take the humans whose power counts* (ruling 12): PP, TP and LP an
  argument of type X → List S.M, by default the record's field `relevant`; their versions of
  the Round domain, whose population is constant, one list of type List (Fin n). Which of
  those humans an object sums at which state is the rule of its candidate, (A), (B) or (C) of
  Section 6.6 (ruling 28; the combination is a reading). Version 2.1 gave PP, TP and LP one
  list and used it at every later state, which fixed candidate (C); Version 2.2 removed the
  argument, against ruling 12.
- The twelve objects are objects of models without exits and without blind spots. An object
  for models with blind spots takes its data as an argument of a type `D` that the candidate
  fixes (`GACObjectAt`; ruling 30), *given for each human and goal*: the data depend on the
  believed behaviour π_H(g_h), on the target and on the human's rate. The replacement candidate
  of Section 7.2 takes `StepInputs S X K K` for each human and goal (D S X = StepInputs S X K K
  in the argument of type S.M → Γ → D S X); `capabilityRepl` reads those of one human and goal.
  Why one datum for all goals is not enough (the check of Version 2.2, finding 2): an exit e and
  two goals g₁, g₂ that do not contain e, with C_{g₁}(e) = 1 and C_{g₂}(e) = 0 in the full
  model; a waypoint move x → e of weight 1 then needs C_{g₁}(x) = 1 and C_{g₂}(x) = 0, which
  one value at e cannot give. Version 2.2 had the data D S X once for all humans and goals.
- What a general object evaluates for a goal of a human, as a term: the capability under the
  record's policies, with the weight that the rule gives for that human:

```lean
noncomputable example [Field K] {Γ A : Type} (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (d : DiscountRule S X K) (π : Profile S K)
    (h : S.M) (g : Γ) : X → K :=
  H.cap W.toEventGameForm (d.weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g
```

  **[compiled]** in the library. `LPObject` takes two profiles: the first, π, is the own policy
  under which the capabilities are evaluated; the second, written π′ here, generates the law of
  the paths, `H.plain W.toEventGameForm π′`, that is π⁰_H with the own policy π′.
- `CountObject` is polymorphic in the labels. Statements about the count on trajectory goals
  take `TrajectoryGoals` as a hypothesis. (In Version 1 the count read `H.cond h [c]`, which
  type-checks only for labels that are lists; the Lean review, item 14. Aim labels remove
  this.)

### 8.1a The discount rule as a part of the object (rulings 57 and 58; 14 December 2026)

Ruling 57: the metric's discount rule is a component of each general object, which gives, for
each model, its rule; `val` no longer takes a rule. "The same rates in all models of one
modeller" (ruling 20 (ii)) is a property of that component. The objects of the Round domain
(`RoundGACObject` and the others) are unchanged: they take no rule. Ruling 58: the general objects
of the levels P, T and L may read the weights of the record (Section 6.8).

```lean
abbrev RuleFamily (K : Type) : Type 1 :=
  ∀ ⦃S : GameSig⦄ ⦃X : Type⦄, WorldModel S X K → DiscountRule S X K

structure GACObject (K : Type) where
  rule : RuleFamily K
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → Profile S K → S.M → Γ → X → K

def DiscountRule.AgreeAlong {S₁ S₂ : GameSig} {X₁ X₂ : Type} (d₁ : DiscountRule S₁ X₁ K)
    (d₂ : DiscountRule S₂ X₂ K) (μ : S₁.M → S₂.M) (ψ : X₁ → X₂) : Prop :=
  ∀ i x, d₁.rate i x = d₂.rate (i.map μ) (ψ x) ∧ d₁.factor i x = d₂.factor (i.map μ) (ψ x)

def RuleFamily.SameAlong (ρ : RuleFamily K) {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K) (μ : S₁.M → S₂.M) (ψ : X₁ → X₂) :
    Prop :=
  (ρ W₁).AgreeAlong (ρ W₂) μ ψ

def RuleFamily.paper (dr dh : Discount K) : RuleFamily K :=
  fun _ _ _ => DiscountRule.paper dr dh

theorem RuleFamily.paper_sameAlong (dr dh : Discount K) {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K) (μ : S₁.M → S₂.M) (ψ : X₁ → X₂) :
    (RuleFamily.paper dr dh).SameAlong W₁ W₂ μ ψ
```

The other eight general objects (`IPObject`, `CountObject`, `PPObject`, `TPObject`, `LPObject`,
`GACObjectAt`, `ITPObject`, `ILPObject`) change in the same way: the field `rule` first, and
`val` without the argument of type `DiscountRule S X K`.

- `C.rule W` is the metric's rule in the world model W, written in terms of W's players and
  states. The object is the level of the metric as a whole, its rule and its values. The term
  of Section 8.1 becomes
  `H.cap W.toEventGameForm ((C.rule W).weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g`.
- `AgreeAlong` compares two rules along a map μ of the persons (the robot to the robot,
  `Option.map`) and a map ψ of the states: the rate and the factor function of a person at a
  state are those of its image at the image state. `SameAlong` asks this of the rules that a
  family gives two world models.
- The paper's family `RuleFamily.paper dr dh` gives every model the rule of Section 8.1, one
  pair for the robot and one for all humans; it has the same rates along every map
  (`paper_sameAlong`).

**Choices.**

- (a) *On what the component depends.* Three forms: (a1) the types only,
  `∀ S X, DiscountRule S X K` (the family that `Trial/Power/TickReadings.lean` fixed with its
  readings, also named `RuleFamily`); (a2) the world model; (a3) the world model and the record.
  Recommended: (a2). A rule speaks of persons and states, which the world model fixes, and a
  rate that depends on the state (ruling 27) may read what the model says of a state. It does
  not read the record: the record is the modeller's belief about the other players (their
  behaviour, their goals, and since ruling 58 their weights), and a rate is the metric's
  (ruling 27), not a consequence of a belief. Moreover an operation that changes only the
  record, such as adding a goal, keeps the rule, so an axiom that compares a model before and
  after such a change compares values under one rule without a further hypothesis. (a1) would
  give two world models with the same types one rule; nothing asks for that, and "for each
  model" (ruling 57) is read more directly by (a2).
- (d) *"The same rates in all models of one modeller", per object or per modeller.* An object
  is one function for the models of all modellers. The players and states of two models of one
  modeller are tied only by the modeller's correspondence between them: a map of the players,
  which may send the members of a group to the coarse player that stands for them, and a map of
  the states. Recommended: per modeller, as the relation `SameAlong` between the rules of two
  models along such a correspondence. The family of a modeller's models is not a type of the
  trial (Section 9.1), so the correspondence is an argument. Per object, without a
  correspondence, only the special case can be stated in which nothing depends on the model,
  the state or the human: the paper's family, which satisfies the relation along every
  correspondence. How a rate that depends on the state is read at a coarse state against the
  finer states that it summarises stays a consistency requirement for later (ruling 27);
  `SameAlong` asks equality at corresponding states, the strict reading.
- *Not tied:* the rules of the levels of one candidate. The levels of one metric would share one
  rule, but no statement needs it, so no property says it.

**The weights in the levels P, T and L** (ruling 58). The readings of the paper's axioms are
unweighted, as the paper is. The Tick domain asks unit weights (`IsTick.unitWeights`), so the
readings of `Trial/Power/TickReadings.lean` read P, T and L at the weights 1 without a further
hypothesis; the one reading of P on the general domain, (P8-Z), asks `UnitWeights` of both
records. The weighted readings are written for the general layer:
`WPPAtGen`, `WTPAtGen` and `WLPAtGen` (`Trial/Power/Axioms/Weighted.lean`) are the realised
weighted profiles with the record's weights, under `PosWeights`, and the readings of the
namespace `Weighted` apply to them. The weighted objects of the Round domain as a type
(`RoundWPPObject`, `RoundWTPObject`, `RoundWLPObject`) keep their explicit weights
`wt : Fin n → K`. The link: these are the weights of the counted players in the interpreted
record with those weights, `M.toHumanModelW wt` (`toHumanModelW_weight`); with the weights 1
it is the record of the Round domain (`toHumanModelW_one`); and admissible weights
(`WeightsOK wt`) are the positive weights of that record, for a nonempty type of states
(`weightsOK_iff`).

**Statements whose form changes.**

- `Trial/Power/Objects.lean`: the nine general objects; new `RuleFamily`,
  `DiscountRule.AgreeAlong`, `RuleFamily.SameAlong`, `RuleFamily.paper`, `paper_sameAlong`.
- `Trial/Power/TickReadings.lean`: its own `RuleFamily` goes, and every reading and claim loses
  the argument ρ (`capv` to `lpv`, `tickSeq`, the levels C to L, `AxiomR0`). They ask nothing
  of the weights, which are 1 on the Tick domain.
- `Trial/Power/TickDomain.lean`: `IsTick` has the clause `unitWeights`; `IsRound.toTick`,
  `isRound_iff_tick` and `IsTick.addGoal` keep their form.
- `Trial/Power/Axioms/Parallel.lean`: (I7p), (I7-S), (I7-Z), (P8-Z), (I6-D), `IPSumFormGen`,
  `IPSeparableGen` and `IPPaperFormGen` lose the pair `dr dh`; `paperGAC` takes a rule family;
  `FirstTheoremIPZ` reads `paperGAC (RuleFamily.paper dr (Discount.ofRate ω))`; (P8-Z) asks
  unit weights. `GenDomain` moves to `Trial/Power/Axioms/Common.lean`.
- `Trial/Power/Bases.lean`: `GACObject.passive` keeps the rule of C; `GACObject.IsAdversarialOf`
  compares the values of B and C and asks that B has the rule of C.
- `Trial/Models/Humans.lean` and the builders of records (Section 6.8); `IsRound` has the clause
  `unitWeights`.
- `Trial/Power/Axioms/Weighted.lean`: the link and the weighted realisations on the general
  layer.

**Meaning.** Where an axiom quantified over a rule, or fixed one (the paper's pair, the family of
the readings), and evaluated the object at it, it now reads the object's own rule. An object
evaluated at one fixed rule is an object with that rule, and conversely, so these statements say
what they said. Three statements change their scope: (1) `IsRound` and `IsTick` ask unit
weights; the records they admit are the former records with the weight 1 added, so the
readings on these domains say what they said; (2) (P8-Z) on the general domain asks unit
weights of both records; for records with other weights, which did not exist before, it says
nothing, and weighted objects are judged by the weighted readings; (3)
`GACObject.IsAdversarialOf` asks B to have the rule of C (before, both were evaluated at one
rule).

**[compiled]** in the library (`SafeAgents/Power/Axioms/Objects.lean` and the files above);
`paper_sameAlong` and the three statements of the link are **[proved in the library]**.

### 8.2 The Round domain as a type, and its interpretation

```lean
structure RoundModel (n : ℕ) (St Ar Ah Γ K : Type) extends RoundForm n St Ar Ah K where
  goals : Fin n → List Γ
  target : Γ → St → Bool
  cond : Fin n → Γ → St → FinDist K (List Ah)
  joint : St → FinDist K (List Ah)
  weight : FinDist K St

def countingWeight [One K] (states : List St) : FinDist K St := ⟨states.map fun s => (s, 1)⟩

def IsJoint [Semiring K] [PartialOrder K] (F : RoundForm n St Ar Ah K)
    (σ : St → FinDist K (List Ah)) : Prop :=
  ∀ s, F.terminal s = false →
    (σ s).IsProb ∧ ∀ as, (σ s).Charges as → F.JointAction s as

def stepLaw [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (σ : St → FinDist K (List Ah)) (s : St) : FinDist K St :=
  (πr s).bind fun ar => (σ s).bind fun as => F.trans s ar as
```

**[compiled]** (`IsJoint` and `stepLaw` stand in the port, file `SpecSync`, and write σ for a
joint law; this note writes ν.) A model of the Round domain is given directly with the two
kinds of believed behaviour (rulings 4 and 22): `cond h g`, which is π_H(g_h), the joint law of
the humans' joint action while h has the goal g; and `joint`, which is π⁰_H. Each is one law of
the joint action per state (Section 3.1). Goals are state-set goals with the volume 1, so the
aim of a goal is the goal. `weight` is the model's weight on its states (ruling 25: every model
has one, the discrete ones a weight vector); its default is the counting measure on a list of
the states (`countingWeight`). Whether the weights of two models agree is a possible later
consistency requirement.

- The laws: the form is well-formed; no goal is listed twice; `joint` and every `cond h g` of a
  listed goal satisfy `IsJoint`; coverage. The product of individual policies on their menus is
  a joint law (`prodJoint_isJoint`), and the step law of a product is today's term
  (`stepLaw_prodJoint`, by `rfl`). **[proved in the library]** (`Trial/Power/Round.lean`,
  step 7).
- **The interpretation** `toGame F` is today's, with two changes: the information map is
  `info'` over the signature `sig2 F` (Section 3.3), and
  `hold := fun m => if m.e = RoundMover.chance then WaitLaw.fixed 1 else WaitLaw.none`. It has
  no further arguments. **[compiled]**; the statements on `hold` and `InstantSubmoves` are
  **[proved in the library]** (Section 2.11; step 7).

```lean
def recorded (F : RoundForm n St Ar Ah K) (t : (sig2 F).M → Option (sig2 F).B) : List Ah :=
  (List.finRange n).filterMap fun j => (t (RoundMover.human j)).bind Prod.snd

def toInfoPolicy [DivisionRing K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) : InfoPolicy (sig2 F) K := fun e t =>
  match e with
  | .human k =>
      match t (RoundMover.human k) with
      | some b => (condNext (ν b.1) (recorded F t) (F.humanMenu k b.1)).map RoundAct.h
      | none => FinDist.zero
  | _ => FinDist.zero

def RoundModel.toHumanModel [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    HumanModel (sig2 M.toRoundForm) (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ
      (RoundState St Ar Ah) K where
  own := fun i => decide (i = RoundMover.robot)
  relevant := fun _ => (List.finRange n).map RoundMover.human
  goals := fun i =>
    match i with
    | .human h => GoalSet.listed (M.goals h)
        (fun g x => decide (x.stage = 0) && M.target g x.base) fun _ => 1
    | _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun i g =>
    match i with
    | .human h => toInfoPolicy M.toRoundForm (M.cond h g)
    | _ => toInfoPolicy M.toRoundForm M.joint
  joint := toInfoPolicy M.toRoundForm M.joint

def RoundModel.toWorld [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    WorldModel (sig2 M.toRoundForm) (RoundState St Ar Ah) K :=
  { toGame M.toRoundForm with importance := M.weight.map RoundState.round }

example [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    M.toWorld.toEventGameForm = toGame M.toRoundForm ∧
      M.toWorld.importance = M.weight.map RoundState.round :=
  ⟨rfl, rfl⟩
```

**[compiled]** in the library in the printed form (step 7; Version 2.3 set in addition a time
unit of 1, the field `unit`, which ruling 38 removed). A joint law becomes a policy that reads
the tuple of the humans' information states: human k draws from the conditional law of entry k
given the recorded sub-moves (Section 3.3). The record of a model: the robot is the modeller's
own mover; the relevant humans are the n humans at every state.

**The map to a world model.** `toWorld` carries the weight of a model of the Round domain to the
states at which a round starts (`RoundState.round`) (the example, by `rfl`). Every round has the
duration 1, by the field `hold` of `toGame` (Section 2.11). Version 2.1 took Ψ as an argument and
said that a model of the Round domain has no weight on its states; that contradicted ruling 25 and
is corrected. The pair of `M.toWorld` and `M.toHumanModel` is the image of M in the general layer.
The objects of the Round domain do not read the weight: the goals are listed, with the volume 1.

**The laws of the record.** `toHumanModel` satisfies the laws of Section 6.2 as printed, given
one hypothesis:

```lean
abbrev roundBelieved (F : RoundForm n St Ar Ah K) : (sig2 F).M → Bool :=
  believed (sig2 F) fun i => decide (i = RoundMover.robot)

def ProbAtDraws [DivisionRing K] [DecidableEq K] [PartialOrder K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) : Prop :=
  ∀ x p, ((toGame F).pre x).Charges p → roundBelieved F p.1 = true →
    ((toGame F).liftInfo (roundBelieved F) (toInfoPolicy F ν) p.1 p.2).IsProb

theorem toInfoPolicy_isPolicyOn [DivisionRing K] [DecidableEq K] [PartialOrder K]
    (F : RoundForm n St Ar Ah K) {ν : St → FinDist K (List Ah)} (h : ProbAtDraws F ν) :
    (toInfoPolicy F ν).IsPolicyOn (toGame F) (roundBelieved F)

theorem RoundModel.toHumanModel_wf [Field K] [DecidableEq K] [PartialOrder K]
    (M : RoundModel n St Ar Ah Γ K) (hj : ProbAtDraws M.toRoundForm M.joint)
    (hc : ∀ h, ∀ g ∈ M.goals h, ProbAtDraws M.toRoundForm (M.cond h g)) :
    M.toHumanModel.WF (toGame M.toRoundForm) GoalSet.toGoalFamily
```

**[proved in the library]** (`Trial/Power/Round.lean`, step 7; before in scratch, file
`V21Sync`). Exactly what is and is not claimed:

- *Proved without a hypothesis:* an interpreted policy puts mass only on the menus
  (`toInfoPolicy_onMenu`), and the clauses of `HumanModel.WF` that are not about legality.
- *The hypothesis* `ProbAtDraws`: at every draw of a human's sub-move that the form makes, the
  conditional law is a probability.
- *Not proved:* that `IsJoint` gives `ProbAtDraws` (stated in the library without proof,
  `RoundForm.probAtDraws_of_isJoint`). The argument: at a draw the recorded
  sub-moves are menu actions of the humans before k; the conditional law, or at a prefix of
  mass 0 the law of the entry alone, sums to 1 over the menu of k because the joint law is a
  probability that charges joint actions only. **[checked]** (script `others_marginal.py`: no
  conditional law that is not a probability, for 1644 random joint laws at every prefix). This
  is the one open obligation between `IsJoint` and the laws of the record; it belongs to the
  batch (Section 11.2).

**The two properties of Section 6.3 in the Round domain.**

```lean
def dropHuman (h : Fin n) (d : FinDist K (List Ah)) : FinDist K (List Ah) :=
  d.map fun as => as.eraseIdx h.val

def RoundModel.OthersIgnoreGoal [Semiring K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) : Prop :=
  ∀ g ∈ M.goals h, ∀ g' ∈ M.goals h, ∀ s, M.terminal s = false →
    (dropHuman h (M.cond h g s)).toFinsupp = (dropHuman h (M.cond h g' s)).toFinsupp

def RoundModel.OthersAsJoint [Semiring K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) : Prop :=
  ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
    (dropHuman h (M.cond h g s)).toFinsupp = (dropHuman h (M.joint s)).toFinsupp

theorem RoundModel.OthersAsJoint.ignoreGoal [Semiring K] {M : RoundModel n St Ar Ah Γ K}
    {h : Fin n} (hM : M.OthersAsJoint h) : M.OthersIgnoreGoal h

def bothUnlike : FinDist ℚ (List Bool) := ⟨[([true, false], 1/2), ([false, true], 1/2)]⟩

example : (dropHuman (0 : Fin 2) bothSame).toFinsupp
    = (dropHuman (0 : Fin 2) bothUnlike).toFinsupp := by
  ext l
  simp [dropHuman, bothSame, bothUnlike, FinDist.toFinsupp, FinDist.map, FinDist.expect,
    add_comm]
```

**[proved in the library]** (the theorem and the example). `dropHuman h d` is the law of the
actions of the humans other than h. The two properties compare these laws at every state that
is not terminal: between two goals of h, and between a goal of h and no condition. They are
stated on the joint laws themselves, so no order of sub-moves occurs in them. The first part of
`PaperSetting` reads, in the Round domain: every law `cond h g s`, for a relevant human h and
a goal g of h, and every law `joint s` is the product of its marginals; the interpretation of
a product is uncorrelated at the draws (**[checked]**, Section 3.3). The example: the two laws
of Section 6.3, (L, L) or (R, R) and (L, R) or (R, L), give the other human the same law. That
the general properties of the interpreted record are equivalent to these is an obligation of
the batch (Section 11.2).

### 8.3 The Round domain as a predicate

`IsRound W H r humans stage`. The list of the players of a round is an argument beside the robot
r, because the order of the sub-moves is a fact about the form and not about whom the modeller
counts. It is in the library with the clauses of the table (`Trial/Power/Round.lean`, step 7).

| Clause | After |
|---|---|
| `gameWF`, `draw_same`, `stage_le`, `owner_robot`, `owner_human`, `owner_chance`, `wp_iff`, `stage_next`, `observed` | unchanged, with `humans` for `D.humans` |
| `hidden` | for the movers other than the owner of the sub-move (Section 3.3) |
| `dataWF` | the laws of the record (Section 6.2, with legality at the draws) and of its goal sets |
| `flat` | unweighted (Section 6.3) |
| `reach`, `coverage` | the same, with the carrier of the goal set |
| `robot` | `H.own i = true` exactly for `i = r` (`H.own` for `D.ai`) |
| new: who counts | `H.relevant x = humans` at every state |
| new: finitely many goals | the goal set of every human is listed |
| new: time | a move that ends a round has the law `fixed 1`, every other move `none` (Section 2.11) |

- Version 1 added the clause "the players other than the robot are exactly the listed humans".
  It was false in every product as the library first defined it: the signature of that product
  had pairs of movers, and the pair of a human and the other component's robot was a player
  outside the list (**[proved in scratch]** by the Lean review on the code of that day). It is
  dropped, and it stays dropped for the product along a matching, which has no such pair: what
  it was meant to say is said of the owners of charged draws by `owner_robot`, `owner_human`
  and `owner_chance`.
- Version 1 added a clause on what the joint policies read, over histories "from the start
  state", which `IsRound` does not have. It is dropped: the policies read the tuple of
  information states by their type (Section 3.2).
- *Found in step 8: with the clause `hidden` as it stands, the product of two members, as the
  library first defined it, need not be a member.* The signature of that product had pairs of
  movers, also pairs that own no move, such as the pair of a human of one component and the
  robot of the other. `hidden` speaks of every mover other than the owner of a sub-move, so of
  these pairs too. Where a human's information state records its own sub-move (Section 3.3),
  the information of such a pair changes with the sub-move of that human. **[proved in the
  library]** as it stood then (commit `51a084c`), for the product of the example of
  `Trial/Power/Round.lean` with itself (then `SyncExample.syncProd_not_hidden`). This was the second
  clause to fail on the pairs of a product; the first is the clause of Version 1 above. What
  to change was put to the user, who decided for the product along a matching of the movers
  (ruling 39, 10 December 2026; Section 11.1, item 21).
- *The product along a matching* (Section 8.4) has the movers of the first component, so no
  mover of it is a pair. `hidden` holds for the product of two members with the same number
  of humans where different movers are matched with different movers and the owners of
  simultaneous draws are matched (`IsRound.prod_hidden`, Section 8.4). **[proved in the
  library]** Where two movers are matched with one it can fail: in the product of the example
  of `Trial/Power/Round.lean` with itself along the map that sends chance to the human, the
  information of chance changes with the humans' sub-move
  (`RoundExample.syncProd_not_hidden_of_not_injective`). **[proved in the library]** The
  product of two models of the Round domain as a type was never affected: there the humans of
  both components have the same indices.

### 8.4 The operations

| Operation | After | Hypotheses of its statements |
|---|---|---|
| `addGoal M h t σ` | σ is the joint law of the humans while h has the new goal | `IsJoint` for σ |
| `addHuman M menu goals' target' cond' joint'` | takes the joint laws of the n + 1 humans | under each of them the law of the actions of the first n humans is the old law (a marginal law, as in `dropHuman`); for the laws conditioned on a goal of the new human the old model has nothing to compare with, so the hypothesis there is "as under the old `joint`" (`OthersAsJoint` of the Round domain, Section 8.2) |
| `delay M s₀ ar ah` | at the new state every joint law is the point mass on the joint action in which each human plays `ah` | none |
| `prod M₁ M₂` | `cond` and `joint` are products: two independent draws of joint actions, zipped | `prod_stepLaw` for two joint laws needs `IsJoint` for both: the zip cuts lists of unequal length (the mathematics review, item 9: with one human and a list of length 2 the product law gives (1, 1) and the product of the laws (2, 1)) |
| `HumanModel.addGoal H h m v σ` | the volume v in place of the weight; σ a believed joint policy for the new aim; no `avg'` | σ is legal on the believed players (`IsPolicyOn`) |
| `GameSig.prod S₁ S₂`, `Profile.prod`, `syncProdStage` | the movers of the product, and their kinds, are those of the first component (ruling 39); event types, information states and actions are pairs; the owner of a pair of event types is the owner of the first; menus are products | none |
| `EventGameForm.syncProd G₁ G₂ μ stage₁ stage₂` | μ is the matching (below): the information of a mover i at a pair of states is the pair of the information of i in the first component and of μ(i) in the second; the draws, the landing, the waypoint flag and the rank as before; `hold` of the first component (Section 2.11) | a move of the product is a pair of moves of the components if the owners of simultaneous draws are matched (below) |
| `HumanModel.prod μ κ H₁ H₂`, with `WorldModel.syncProd` | a mover is the modeller's own if it is own in the first component and its match is own in the second; a human counts at a pair of states if it counts at the first state and its match counts at the second; a goal of h is a pair of a goal of h and a goal of μ(h); `cond` and `joint` are products; the world model has the product of the two weights | see below |

All rows are in the library (`Trial/Power/Operations.lean`): the first four since step 7,
the fifth since step 8, and the last three in the form of ruling 39 since the change that
followed the revision for it. What that file chose where this table is silent is listed in
Section 10.4.

**Adding a goal to a record** does not lead out of the Round domain as a predicate, for a reach
goal of volume 1 whose believed joint policy is legal on the believed players (`IsRound.addGoal`).
**[proved in the library]**

**A matching of the movers (ruling 39).** The product of two models has the movers of the first
component. A *matching* says with which mover of the second component each of them is matched:
a map μ from the movers of the first signature to those of the second, and a map κ back. Both
are data; in the product of two models of the Round domain as a type both are the identity.
Three relations are a named property of the two maps (`GameSig.IsMatching`):

- κ(μ(i)) = i for every mover i of the first component, so different movers are matched with
  different movers;
- μ(κ(j)) = j for every player j of the second component, so every player of the second
  component is matched;
- μ(i) has the kind of i.

A mover of the second component that is matched with nobody is no mover of the product. No
mover of the product is a pair, so none mixes the roles.

**The owners of simultaneous draws.** The menu of a move of the product reads the information
of one mover, the owner of the first event type; in the second component that is the
information of its match. So the menu is the product of the two menus where the owner of the
second event type is that match. This is a named property of two forms with stage maps and a
map μ (`EventGameForm.OwnersMatch`): at two states at the same stage, a draw of the first form
and a draw of the second have owners i and μ(i). Under it a move of the product is a pair of
moves of the components, made at a common stage (`EventGameForm.syncProd_isMove`), and the
statements on the time horizon of a product use this. **[proved in the library]**

For two members of the Round domain, with the robots r₁ and r₂ and the lists humans₁ and
humans₂, the property holds if μ(r₁) = r₂, if μ applied to humans₁ gives humans₂, and if the
owners of simultaneous chance draws are matched (`IsRound.ownersMatch`). **[proved in the
library]** The second hypothesis says that both members have the same number of humans and
that these are matched in their listed order, as (I7) pairs them. The third is needed because
`IsRound` admits several movers of the kind chance; where each component has one, as every
image of `toGame` has, it says that μ matches the two. For the images of two forms with the
same number of humans the property holds with the identity as μ
(`RoundForm.toGame_ownersMatch`). **[proved in the library]**

**The product of two records.** A joint policy of the product reads a tuple of information
states that is indexed by the movers of the first component. The entry of a believed player i
is the pair of its information in the first component and of the information of μ(i) in the
second. The product of two joint policies (`InfoPolicy.prod μ κ`) is two independent draws:
the first law reads the first parts of the entries; the second law reads, for a believed
player j of the second component, the second part of the entry of κ(j). It is the empty law at
the pairs of event types whose owners are not matched or not both believed. For a matching
with the three relations, the lift of a product of joint policies is the product of the lifts
at every pair of event types whose owners are matched and both believed, and the empty law
elsewhere (`EventGameForm.liftInfo_syncProd`). The product of two listed goal sets is listed
(`GoalSet.listed_prod`). Both **[proved in the library]**.

**The product and the Round domain as a predicate.** Take two members of the Round domain and
a matching with the three relations, with μ(r₁) = r₂, with μ applied to humans₁ giving humans₂,
and with the owners of simultaneous draws matched (`EventGameForm.OwnersMatch`; by the last
paragraph it is enough for this that the owners of simultaneous chance draws are matched).
Then the product is a member: its robot is r₁, its humans are humans₁, and its stage map is
`syncProdStage` (`IsRound.prod`). **[proved in the library]** The hypothesis of the earlier
statement, that nobody's information state records its own sub-move (`NoOwnRecord`), is gone,
so the statement no longer excludes the images of `toGame`.

- *The clause `hidden`* (`IsRound.prod_hidden`, which ruling 39 asked to be proved). Let i be
  a mover other than the owner o of a sub-move of the product. In the first component i
  learns nothing from it. In the second component the sub-move is owned by μ(o), and
  μ(i) ≠ μ(o) by the first relation, so μ(i) learns nothing either. **[proved in the
  library]**
- *The other clauses.* Three points of their proofs. The laws of the form need the property
  of the owners, through the menus (`IsRound.prod_gameWF`). A human counts in the product only
  where its match counts, which gives the legality of the conditional policies of the product
  from that of both components (`IsRound.prod_isPolicyOn`, `IsRound.prod_dataWF`). And a chance
  draw of the product has a single action, because both of the chance draws that it pairs
  have one. **[proved in the library]**
- *What the statement does not say.* It is about membership. That the kernel of a round of the
  product is the product of the two kernels (`IsRound.prod_nextWaypointAt`) is stated without proof
  (false as stated, over a semiring that is not commutative; proved over a commutative one,
  `IsRound.prod_nextWaypointAt_comm`, 18 December 2026), and so are the laws and the step law of the
  product on the Round domain as a type (`prod_wf`, `prod_stepLaw`).

**Volumes under the product.** For listed goal sets the volume of a pair of goals is the product
of the volumes; in the Round domain it is 1. For trajectory goal sets this is a statement with
hypotheses (the mathematics review, item 8): the product model has the measure Ψ₁ × Ψ₂ and
cells that are products of cells; a goal of its trajectory goal set is a sequence of pairs of
cells; a pair of sequences is such a goal only if the two have the same length; and the volume
of the zipped sequence is the product of the two volumes exactly if p₀ = p₀₁·p₀₂.
**[checked]** by the mathematics review (exact).

### 8.5 What survives of the statements

| Statements | Today | After |
|---|---|---|
| `RoundForm.okPrefix_iff`, `toProfile_isPolicy`; `delay_form_wf`, `delay_not_wf`; `prod_jointAction`, `prod_hasHorizon`, `prod_horizon_eq`, `prod_terminal_eq`; `FinDist.Charges.of_prod`, `syncProd_isMove`, `syncProd_isTerminal`; `IsRound.prod_hasHorizon`, `IsRound.prod_horizon_eq`; the lemmas of `Trial/Power/Data.lean` that are not about the record | proved | unchanged in content |
| `toPowerData_flat`; `addGoal_wf`; the toy data | proved | restated for the record (`toHumanModel_unweighted`, a statement of the batch that is not in the scratch files; the clause on policies); `powerData_avgReadsInfo` goes |
| the examples by computation (`stepLaw_zero`, `pathLaw_eq_stepLaw`, `game_closed`, `pathLaw_eq_stepLaw2`, `stepLaw2_zero`) | proved | restated with `prodJoint`; the example of Section 3.1 is added |
| `toGame_wf`, `toGame_waypointBeforeEnd`, `toPowerData_wf`, `toGame_isRound` | open | restated without `factor` and `mass`, for `toHumanModel` and the new `IsRound`. `toPowerData_wf` becomes `toHumanModel_wf`, **[proved in scratch]** given `ProbAtDraws` (Section 8.2). `toGame_isRound` needs its clause `dataWF`, and so in addition the open obligation that `IsJoint` gives `ProbAtDraws` |
| `toGame_instantSubmoves` | open | **[proved in scratch]** (Section 2.11) |
| `toGame_nextWaypointAt` | open | restated: the factor is δ(`fixed 1`), the policy a joint law with `IsJoint` |
| `nextWaypointAt_eq` | proved | the same equation with w and σ |
| `addHuman_wf`, `addHuman_stepLaw`, `prod_wf`, `prod_stepLaw`, `IsRound.addGoal`, `IsRound.prod`, `IsRound.prod_nextWaypointAt` | open | restated with the hypotheses of Section 8.4; the last without discounting; `prod_wf` and `prod_stepLaw` proved since (step U1 of Phase A, 17 December 2026), `addHuman_wf` too (step X3, `notes/phase-a-ptl-findings.md`); `IsRound.prod_nextWaypointAt` false as stated, proved over a commutative semiring (`IsRound.prod_nextWaypointAt_comm`, wave 10) |
| `FinDist.uniformOn`, `uniformOn_isProb` | proved | no longer used; kept (step 8) |

In the library after step 8 (`Trial/Power/Data.lean`, which keeps its name): the lemmas of that
file that are not about the record, unchanged in content, and the toy data as a record
(`Toy.humanModel`), with its laws (`humanModel_wf`), the flat case (`humanModel_unweighted`) and
Assumption A for the weight 1 (`game_landingBound`), all **[proved in the library]**. The record
`PowerData`, its laws, `AvgReadsInfo` and `GoalPolicy.aimVia` are gone. Of the statements of the
row before the last, `addHuman_stepLaw` (step 7), `IsRound.addGoal` (step 8) and `IsRound.prod`
(with the hypotheses on the matching of Section 8.4, after ruling 39) are proved in the
library; the others are stated without proof.

### 8.6 The paper (ruling 22)

- **The paper's equations stand.** Section 6.6 writes equations (1) to (5) in the notation of
  this note. The framework departs from two sentences of the paper's prose only: the sentence
  that gives a policy for a whole profile of goals, and the clause of axiom (C1) that the
  policy of the other humans "is averaged over all possible goals" (the user: "i was sloppy in
  the paper it seems").
- **The policy for a profile of goals, π_ℋ(s, g), is not a datum of the framework.** Averaging
  it is one named way of obtaining π_H(g_h) and π⁰_H, and no part of a definition.
- **Axiom (C1)** is formalised without the averaging clause: the capability depends only on the
  probabilities of trajectories under π_r and π_H(g_h). Every other axiom is formalised as
  printed (part (e) of task 2.1).
- **The paper's setting inside the framework.** In equation (1) of the paper the policy of the
  players other than h does not depend on g_h, and the behaviour is a product of the policy of h
  and that of the others. The framework allows both dependence (ruling 4) and correlation
  (ruling 12), so the paper's setting is the special case `PaperSetting` (Section 6.3): the
  believed behaviour is uncorrelated at the draws, and for every relevant human h the players
  other than h do not react to the aim of h, at every state that is not terminal and for the
  aims of the goals in the carrier. In the Round domain the second part is `OthersIgnoreGoal`
  (Section 8.2). No law relates π_H(g_h) to π⁰_H (ruling 26).
- **The population.** The paper's candidate is defined on models with a constant population
  (ruling 28; Section 6.6): the humans whose power counts, an argument (ruling 12), are the
  same at every state.
- **The embedding theorem** (task 3.1) is a statement about models of the Round domain, which
  are given directly with π_H(g_h) and π⁰_H (Section 8.2).
- Version 1 said that π_ℋ(s, g) "is admitted as it stands". That sentence is withdrawn (the
  conformance review, item 8).
- Passages of the plan to bring in line (Section 10.2): Section 3.3 (plan 320–324, the
  embedding theorem "for a product" of individual policies; plan 332–334, "averaged over their
  possible goals"), and the entries for (C1) in task 3.8 and in the glossary of axioms (plan
  3780, 3814), which note the one clause that is left out.

### 8.7 Truncation and refinement (rulings 29 to 31)

Ruling 29 asks for an axiom that says when a metric can be computed from a truncated model and
suitable continuation values, and whether it forces ρ = 1. Ruling 30 lets the form of numbers
at blind spots emerge from axioms. Ruling 31 (a) fixes what a continuation value is: the
metric's own quantities at the boundary states, computed in the full model. This section
proposes two axioms, proves what they say about the candidate metric of Section 6.6, and names
the data that they force. The truncation axiom is asked for by ruling 29, with its datum fixed
by ruling 31 (a); the refinement axiom and the exact wording of both are proposals (ruling 30).

**The metric's own quantities.** For the candidate metric of Section 6.6 the quantities at a
state s are B_h^g(s) and C_h^g(s) for every human h and goal g, I_h(s), P(s), L(s), and the law
π_r(s) of equation (5). B_h^g is the value below the target of Section 7.2: what (1) reads at s
when s is reached by a move that is no waypoint move; C_h^g is 1 in the target and B_h^g
elsewhere. Write D(s) for this tuple; it is the *continuation datum* at s (ruling 31 (a)).
Write y(s) = 2^(−ηP(s)) for the term of the sum in (4), and V(s) = 2^(−L(s)).

- *Why B.* Ruling 31 (a) hands across the boundary "the metric's own quantities"; for the
  paper's candidate it names the capabilities and 2^(−L). *Reading, to be confirmed by the
  user:* B counts as one of the metric's own quantities: equation (1) in its general form
  computes it, and C is read off it. It is needed
  beyond the Round domain: where the move into a target state t is no waypoint move, (1) reads
  B(t), and C(t) = 1 does not determine it (the example of Section 7.2: equal C at the cut,
  different C before it).
- *The Round domain is unaffected.* Every move into one of its states ends a round and is a
  waypoint move, so B is never read inside a target, and the datum with C alone, as the ruling
  names it, suffices there.

**Parts of a model.** Let M be a model whose play ends (the states have a rank that every move
lowers). A *part* of M is a set U of states with two sets of states at its border: the states T
of U at which the play enters U from outside, and the states E outside U to which the play
leaves U. The *response* of U maps continuation data at the states of E to the quantities at
the states of T; it is computed in the model that consists of U, with the states of E made
terminal and given these data.

- **Refinement axiom (proposal).** The quantities at the states outside U depend on U only
  through its response. Two models that agree outside U, and whose parts have the same response,
  have the same quantities outside U.
- **Truncation axiom (proposal).** The case E = ∅: the part is everything beyond a cut T, and
  the play does not come back. The response is then a constant: the quantities at T. So the
  axiom says: the quantities at the states that are not beyond T are determined by the
  truncated model M|T, in which the states of T are terminal, together with D(t) for t in T,
  computed in M. Two models with the same truncation at T and the same D on T have the same
  quantities before T.
- **The datum is taken for the arguments of the evaluation** (ruling 42). The quantities before
  T and the datum D on T are computed for the same arguments: the same policy of the robot,
  where it is an argument, and the same humans whose power counts. Where a candidate fixes an
  argument at the state of evaluation, as candidate (C) of Section 6.6 fixes the set of humans,
  the datum on T is the continuation value for that fixed argument, and not the value that the
  candidate would assign when evaluating at a state of T. The axiom is then asked for every
  value of the argument.
- A fine model beneath one coarse step (Section 9.2, item 2) is a part with T the support of
  its entry law and E the images of its exits. Truncation is thus the special case of
  refinement in which the part has no exits back.

**Theorem (truncation and the exponent ρ).** Let ζ, ξ, η and γ_h be arbitrary. Consider L of
equation (4).

1. If ρ = 1 or ρ = 0, the candidate metric (1) to (5) satisfies the truncation axiom and the
   refinement axiom on models of the Round domain, where (1) to (5) are written. Equation (1)
   in its general form (Section 7.2) satisfies both on every domain of models whose play ends,
   with the datum D, which contains B; with C in place of B it fails (Section 7.2).
2. If γ_r > 0 and ρ ∉ {0, 1}, the truncation axiom fails for L on every domain that contains the
   models of the richness condition (R) below. It fails also for π_r of (5) if in addition
   β_r ≠ 0 and the domain contains the models of (R) used in the proof, each with one state r
   added before s₀ at which the robot chooses between s₀ and one further state that, with all
   that follows it, is the same in both models (under (R) the robot has one action, so a
   robot's choice elsewhere does not suffice). A quantity that reads π_r from (5) fails as well
   if the domain also contains such models in which that quantity depends on the robot's choice
   at r; in the models of (R), C, I and P do not, since the one goal contains every state, and
   the example in "Which equations, separately" below adds a second goal.
3. If γ_r = 0, both axioms hold for every ρ, on the same domains as in 1.

*(R), the richness used.* The domain contains models of the Round domain over the real numbers
with: one human, whose goal set has one goal, and that goal contains every state; one action
for the robot and one for the human at every state; chance moves that go to two states with the
probabilities p and 1 − p, for the one p in (0, 1) that the proof names; and deterministic
paths of 2, 3 and 4 states.

*Proof of 1 and 3.* Call a metric *local* if each quantity at a state s is a function of the
model's data at s and of the quantities at the states that s can move to. A local metric
satisfies both axioms. Let M and M′ agree outside U and have parts with the same response.
Write the *joined system*: for each state outside U its local equation, and for each entry
state t in T the response applied to the quantities at E. The quantities of M solve it, since
inside U the response summarises M's own equations; so do those of M′. Each equation relates a
state to states of lower rank in M: a local equation by the rank law, and the response at t
reads only states of E that the play reaches from t, which lie below t. So the joined system is
well founded by M's rank and has exactly one solution, and the quantities outside U agree.
Truncation is the case E = ∅, in which the response is a constant.

- (1) is local: C_h^g(s) is 1 in the target, and otherwise γ_h times the mean of C_h^g at the
  next states under π_H(g_h) and π_r(s). In its general form the pair (B_h^g, C_h^g) is local:
  B(s) is the boundary value at a terminal s, and otherwise the mean of c* and of
  hit + (1 − hit) · B at the next states, weighted by K*; C(s) is 1 in the target and B(s)
  elsewhere. C alone is not local there.
- (2) and (3) read only quantities at s itself.
- (4) with ρ = 1: V(s) = E Σ_{t′ ≥ t} γ_r^(t′−t) y(s_{t′}). Splitting off the first term gives
  V(s) = y(s) + γ_r E_{s′ ∼ s, π⁰_H, π_r} V(s′) at a state that is not terminal, and
  V(s) = y(s) at a terminal state. So V, and L = −log₂ V, are local.
- (4) with ρ = 0: the sum is at least y(s) > 0, so its power 0 is 1 and L ≡ 0.
- (4) with γ_r = 0: the sum is y(s), so L(s) = ρ η P(s), a quantity at s alone.
- (5) reads V at the next states.

Hence the tuple D is local for ρ ∈ {0, 1} or γ_r = 0, and the metric satisfies both axioms.

**Which equations, separately.** With π_r given, as an argument, (1) to (3) satisfy both axioms for
every ρ: they do not read L. Equation (4) satisfies them exactly when ρ ∈ {0, 1} or γ_r = 0 (on a
domain with (R)). Equation (5), and every quantity that reads π_r from (5), satisfy them when
ρ ∈ {0, 1} or γ_r = 0; the converse needs in addition β_r ≠ 0 and the models of (R) with a
robot's choice added before s₀, the further state being the same in both models, and, for a
quantity that reads π_r, models in which it depends on that choice, as in the example below
(under (R) the robot has one action, and with β_r = 0 the law (5) is uniform for every ρ).
Example
(the check of Version 2.2, finding 6): β_r = 1, ρ = 2, γ_r = 1, ξ = η = 1, ζ > 0 (with ζ = 0 the
numbers change to 16/17 against 47/50, still different); at a state r the robot
chooses a, which leads to s₀ of M or of M′ below, or b, which leads to a terminal state q; the
human has the goals "every state" and {q}. In the tail after s₀ the goal {q} has capability 0,
so V there is as below: V(s₀) = 16 in M and 47/3 in M′. At q both goals are attained, so
P(q) = 1 and V(q) = 1/4. By (5), π_r(r)(b) = 4/(4 + 1/16) = 64/65 in M and
4/(4 + 3/47) = 188/191 in M′, so C_{{q}}(r) differs, although the data at s₁ agree.
**[proved on paper]** (this computation; the check found it).

*Proof of 2.* Under (R) the one goal contains every state, so C ≡ 1, I_h ≡ 0, P ≡ 0 and
y ≡ 1, whatever ζ, ξ and η are. On a deterministic path of n states from a state s, the sum
in (4) is A_n = Σ_{u < n} γ_r^u, and A_2 < A_3 < A_4 since γ_r > 0.

- Model M: s₀ → s₁, followed by the path of 3 states that starts at s₁.
- Model M′: s₀ → s₁, and at s₁ a chance move into the path of 2 states with probability p and
  into the path of 4 states with probability 1 − p, where p solves
  p · A_2^ρ + (1 − p) · A_4^ρ = A_3^ρ. Such a p exists in (0, 1), since A_3^ρ lies strictly
  between A_2^ρ and A_4^ρ for ρ ≠ 0, whatever the sign of ρ.
- Take the cut T = {s₁}. The truncations M|T and M′|T are equal: s₀ → s₁, with s₁ terminal.
  The continuation data agree: C, I, P and π_r are the same constants in both, and
  V(s₁) = A_3^ρ in M and p · A_2^ρ + (1 − p) · A_4^ρ = A_3^ρ in M′.
- At s₀ the sum is 1 + γ_r A_N, with N the length of the path after s₁. Write Z = A_N^ρ and
  g(z) = (1 + γ_r z^(1/ρ))^ρ. Then V(s₀) = E g(Z), where Z is the constant A_3^ρ in M and takes
  the values A_2^ρ and A_4^ρ in M′, with the same mean A_3^ρ.
- With t = z^(1/ρ): g′(z) = γ_r (1/t + γ_r)^(ρ−1). For ρ > 0, t grows with z, so 1/t + γ_r
  falls; for ρ < 0, t falls as z grows, so 1/t + γ_r grows. Hence g′ is strictly decreasing
  for ρ > 1 and for ρ < 0, and strictly increasing for 0 < ρ < 1: g is strictly concave, or
  strictly convex. By the strict Jensen inequality, E g(Z) ≠ g(E Z) for the Z of M′, which is
  not constant.
- So V(s₀), and with it L(s₀), differs between M and M′ although the truncations and the data
  at T agree. The truncation axiom fails.

**[proved on paper]** (this section) and **[checked]** with a script (`truncation_rho.py`, in
private storage):

- ρ = 1: on 300 random models of the Round domain that are trees, with one human, one action
  for the robot (so that (5) is not exercised), goal-dependent believed laws, a trivial goal and
  two random goals, and a random cut, the value computed from the truncation and the
  continuation data equals the value in the full model at all 1441 states before the cut
  (exact arithmetic; ζ = 2, ξ = η = 1, so that y is rational);
- π_r from (5), by the check of Version 2.2 with its own code: on 150 random models of the
  Round domain whose paths may merge, with 2 humans, 3 goals each, correlated goal-dependent
  laws, 1 or 2 actions for the robot and random cuts, C, y, V and π_r agree at all 3420 states
  compared, for ρ = 1, for ρ = 2 with the datum (E S, E S²), and for γ_r = 0 with ρ = 2, −1
  and 3;
- the smallest pair: ρ = 2, γ_r = 1, paths of 2, 3 and 4 states after s₁, p = 7/12. Then
  V(s₁) = 9 in both models, and V(s₀) = 16 in M and 47/3 in M′;
- exact, for ρ = 2, 3, −1, −2 and γ_r = 1, 1/2, 9/10 (paths of 2, 3 and 5 states): V(s₀)
  differs in every case, and V(s₁) agrees; with 60 digits, for ρ = 0.5, 1.5, −0.5, 0.999 and
  1.001: V(s₀) differs in every case; ρ = 1, γ_r = 1/2: the two agree exactly.

The example recorded with ruling 29 compared a sum of 2 with sums of 0 and 4. It shows the
arithmetic, but no model realises it: the sum in (4) contains the term of its own first state,
y > 0, so it cannot be 0. The pair above is the smallest realisable one in the lengths of the
paths.

**What the axioms force for the data at blind spots** (ruling 30).

- *Metrics that are linear in the continuation data* (equation (1), and (4) with ρ = 1, for a fixed
  π_r): the response of a part is an affine map. For (4) it is affine in the data V at the exits for
  given capability data there; inside the part, y reads capabilities that depend on the B data at
  the exits, so c* is c* at the given capability data. The conclusion stands, since two models
  compared by the axiom have the same data at the exits. For a fine model beneath one step it is
  value of the step = c* + Σ_{x′} K*(x′) · (what the metric reads on arrival at x′; for (1)
  hit + (1 − hit) · B(x′)), with c* the response at the data 0 and K*(x′) its change under unit
  data at x′.
  The response determines (c*, K*) and is determined by it. So what the refinement axiom asks of a
  coarse evaluation at the step is exactly the data of the replacement candidate (Section 7.2).
  **[proved on paper]**; the identity of route A and route B is **[checked]** (Sections 7.2 and
  9.2).
- *The factor form* represents the response only where K* charges no state outside the support
  of the coarse landing law; the weight K*/P may then exceed 1 (Section 7.2). Where the two
  models disagree on the landing states (ruling 15), a candidate that takes only a factor
  violates the refinement axiom: the example of `model-families.md`, Section 6 (P₀ gives p the
  probability 1; M₁ ends at p and at q with weight 1/2 each) gives V(p)/2 + V(q)/2 in the
  spliced model and V(p)/2 with the factor.
- *The candidate metric with ρ ≠ 1* fails the truncation axiom with the datum of ruling 31 (a)
  (the theorem). A wider datum restores a version of it for whole numbers ρ ≥ 2: the sum S from
  a cut state onwards enters (4) as (a + b S)^ρ, which needs the moments E S^j for j = 1 to ρ.
  For a fine model beneath a step it needs the mixed moments of the sum collected inside the
  step and of the discount factor to each exit. This is candidate (iii) of Section 7.2. For
  other ρ no finite datum is known. **[one route]**
- *Which form a metric that is not linear forces* in general (for instance (2) and (3) with a
  fine model beneath a step, where the response is not affine) is not examined.

**Open, for the user.** Whether the truncation axiom, or the refinement axiom, is to be asked of
the candidate metrics; if so, the theorem leaves ρ = 1 (or the degenerate ρ = 0, or γ_r = 0).
If not, the candidate with ρ ≠ 1 needs a datum of moments at every boundary (Section 11.3).
*Answered for the truncation axiom (ruling 41, 10 December 2026):* the candidates that are to
satisfy it have ρ = 1, and ρ ≠ 1 stays a candidate that is known to fail it; the moments are not
made a datum of the axiom. Whether the refinement axiom is asked stays a proposal.

### 8.8 Where this note fixes how a metric behaves

Ruling 30 asks that how a metric behaves emerge from axioms, with candidates and proposed axioms
only. This table lists every place of the note that fixes something about a metric, and says
what it is: a choice of a candidate (which another candidate may make differently), a proposed
axiom (a requirement on all candidates, not yet ruled), a named property or assumption (a
hypothesis that statements cite), or a ruling.

| Section | What is fixed | Kind |
|---|---|---|
| 2.6 | Durations enter a metric only through a weight for each move, read by a linear recursion | the machinery of the linear candidates; a metric that discounts otherwise (for instance by the time elapsed since an event) is another candidate |
| 2.7 | The standard weight of a waiting-time law, E e^(−ωD), exponential in real time | ruling 20 (ii) for the factor e^(−ωd) of a duration d, from one rate per unit of time; the mean over a random duration is the choice of the candidates of Section 6.6; other forms of discounting are other candidates |
| 2.7, 6.6 | The discounted length of a wait (`WaitLaw.length`) as the way the sum of (4) reads durations | proposed for the general form of (4); not decided |
| 2.7, 8.1 | Discounting as a rule with a rate for each person and state; two rates in the paper's candidate | ruling 27 for the place of the rates; ruling 20 (ii): one rule for all models of a modeller; the rule itself is each candidate's; how a state-dependent rate at a coarse state relates to the finer states is a later consistency requirement (a reading of ruling 27) |
| 2.8 | `SameDiscount`: two waiting-time laws count as the same if they have the same weight at every rate and factor | defined through the weight of the candidates of Section 6.6; a candidate that discounts otherwise needs its own equivalence |
| 2.11, 8.1 | The objects of the Round domain take no discount rule: their factors are fixed in the object, every round having the duration 1 | design of the types of the Round domain, for the paper's candidate |
| 3.4 | The modeller's own movers follow π, the believed players the record | decision 13, and a reading of ruling 17 |
| 5.3 | A goal is attained at a waypoint only; the capability is 1 inside the target | choice of the paper's candidate, equation (1) |
| 5.3 | Assumption T: the believed behaviour for a leg does not depend on later targets | named assumption of the modeller's belief (ruling 19) |
| 5.4 | The integral over a goal set with volumes, μ^(1−ζ) C^ζ, for ζ > 0 | the general form of (2) in the paper's candidate |
| 5.4 | The count by its kernel, with K = 0 where Ψ({x′}) = 0 | choice of the count (trajectory note); with it the count is the integral over the trajectory goal set at the finest resolution |
| 5.5 | Volumes add up when goals are merged; the inequality of contributions | named property of two goal sets (ruling 15); the inequality is a fact about the candidate |
| 5.6 | Capability at most volume; the landing bound | named properties; proposed as an axiom of the volumes |
| 6.3 | The players other than h ignore the aim of h, or behave as under π⁰_H | named assumptions about the record, not laws (ruling 26) |
| 6.3, 8.6 | The paper's setting, `PaperSetting` | named property; the domain of the paper's candidate |
| 6.6 | Equations (1) to (5) | the paper's candidate (ruling 22) |
| 8.6 | Axiom (C1) without its clause that the others' policy is averaged over all goals; every other axiom of the paper as printed | ruling 22 (i); formalised in part (e) of task 2.1 |
| 6.6, 7.1, 8.1 | The humans whose power counts, an argument of the aggregating metrics with `relevant` as default | ruling 12 |
| 6.6 | Who is summed at which state: (A), (B), (C) | candidates (ruling 28), acting within the argument of ruling 12 (a reading); four proposed axioms |
| 7.1, 7.3 | A metric is a function of the state | ruling 23 |
| 7.3 | The value at a belief of a quantity linear in the start law is the mean over the belief; L(b) from it; the two named properties of a belief | a reading of ruling 23: a consequence for the paper's candidate; for other quantities the decision procedure's rule |
| 7.4 | The treatment of ambiguity | each metric's or policy's rule (ruling 24) |
| 7.2 | The form of numbers at blind spots: replacement, factor, moments | candidates (ruling 30) |
| 7.2 | The splice convention: exit moves carry the waypoint flag of the coarse draw | a convention of the spliced model; with it the replacement candidate satisfies the refinement axiom |
| 7.2 | Boundary values by state and number of cells passed | data of the replacement candidate |
| 7.2 | Six statements read a terminal state as the end of the world (boundary values 0) | named hypothesis of those statements |
| 7.2 | A number known only as a range is a pair of numbers, used where the formula is monotone | choice of the replacement candidate |
| 8.1 | The twelve objects are objects of models without exits or blind spots; `GACObjectAt` takes data of a type the candidate fixes, for each human and goal | design of the types (rulings 12 and 30) |
| 8.7 | Truncation and refinement | proposed axioms; the theorem on ρ is proved on paper |
| 9.2 | Which of two values a metric uses where two overlapping models disagree | each metric's rule (ruling 15) |
| 9.2, item 3 | Over two models that hand over to each other, a linear quantity solves one joined system, with the hand-overs as instant moves that are no waypoints | a convention of the joined system, as the splice convention is of the spliced model; for the linear candidates |
| `model-families.md` 3.4 | Which humans are summed at which state across two levels | candidates (ruling 28), within the argument of ruling 12 (a reading) |
| 9.2 | Route A equals route B for linear metrics | a theorem about the replacement candidate (the refinement axiom for linear metrics), **[checked]** |

## 9. Models of partial scope (rulings 11, 13, 14, 15, 16, 24)

### 9.1 What a family of models is

A modeller holds models, links between them, inputs at blind spots, and for each model a belief
about the present state (`model-families.md`, Sections 1 and 2). In both notes M₀ is the
coarser or wider of two models and M₁ the finer or narrower one.

A link is directed, from a model with the states X to a model with the states Y:

```lean
structure Link (S : GameSig) (X Y K : Type) where
  same : X → Y → Prop
  handAt : X → Option (FinDist K Y)
  handUnder : S.E → X → S.A → Option (FinDist K Y)
```

**[compiled]** (the type only; no law, no statement).

- `same x y`: the states x and y can describe the same situation. This is the correspondence
  of the states on the part of reality that both models describe. For a nested pair it is the
  graph of the map from the fine states to the coarse states.
- `handAt x`: at the state x the description passes to the other model, with this law of its
  states. It serves two cases. An exit: a terminal state of this model at which the other
  model goes on; the law is a point mass where the exit belongs to one state of the other
  model (the exit map), and a spread law where the other model is finer there. And a fine
  model beneath a coarse *state*: the law with which the fine model is entered there (the
  user's example of two levels).
- `handUnder e y a`: beneath the action a at the pre-event state y, the other model describes
  what happens during the step, and starts with this law. This is the entry law of ruling 24,
  given the state and the coarse action.
- The entry law is thus in the link and in neither model (ruling 24).

A nested pair has a link down, from M₀ to M₁, with the entry laws, and a link up, from M₁ to
M₀, with the exit map. Two models neither of which contains the other have two links with the
hand-overs at their exits, and the correspondence on the overlap. Links are outside the
single-level types and are designed at Stage 6. The type is printed to show that one shape
covers a fine model beneath a coarse action, a fine model beneath a coarse state, and two
models side by side.

### 9.2 What was examined

1. *A fine model of a region of a coarse one*, with exits where the coarse state changes: the
   user's example of two levels, worked on paper in `model-families.md`, Section 3. It needs
   boundary values, the exit map, and inputs for group players. The count over two levels is
   **[checked]** against an enumeration of the sequences (120 random pairs of models, ζ = 2,
   exact; the mathematics review of Version 2, item A6); the rest is
   **[one route]**.
2. *A fine model beneath one pair of a coarse state and a coarse action* (the case of the
   nested-model drafts; `model-families.md`, Section 6). For a metric that is linear in its
   boundary values, the fine model acts on the coarse values as an affine map: a constant c* and
   a kernel K* onto the coarse landing states, both computed by the metric from the fine model.
   Two routes: (c*, K*) as the data of the replacement candidate at the coarse step (route A,
   Section 7.2), or one spliced model (route B), with the splice convention of Section 7.2
   (exit moves carry the waypoint flag of the coarse draw).
   - They agree. **[checked]** with exact arithmetic on 700 random pairs of models, in 389 of
     which the fine model can end where the coarse landing law gives the probability 0
     (`v2-scripts/repl_input.py` in private storage), and for the capability with explicit
     waypoint flags on 1000 pairs (`v2-scripts/splice_flags.py`).
   - The factor candidate, a weight K*/P₀ on the coarse landing law, agrees with route B exactly
     if the mass of K* outside the support of the coarse landing law is read as 0 by the metric
     (Section 7.2). **[checked]** by the script above, by `v2-scripts/refine_pair.py` (300 pairs
     with the support condition) and by the mathematics review of Version 2, items C1 and C3
     (600 of 600 with the condition; 312 of 356 differ without it).
   - Route A needs of the core a contribution that is not scaled by a weight and a kernel per
     step (Section 7.2). Route B needs an operation on models that is not designed.
   - In the consistent case the summary is the model's own step: c* = 0, and K* is the coarse
     landing law times the metric's weight of the coarse law of the waiting time.
     **[checked]** (296 random pairs, exact; the mathematics review of Version 2, item C5).
   - That route A computes the metric of the spliced model is the refinement axiom of
     Section 8.7, for linear metrics. For the candidate metric with ρ ≠ 1 the pair (c*, K*) is
     not enough (Section 8.7).
3. *Two models neither of which contains the other* (ruling 13; `model-families.md`,
   Section 7). Each hands over to the other at some of its exits. A linear quantity over the
   two models is the solution of one joined linear system on the states of both, with the
   hand-overs as instant moves that are not waypoints.
   - It is well posed if play is finite across the family, or if the powers of the matrix W of
     the weights from hand-over to hand-over tend to 0 (for instance if every row of W sums to
     less than 1). Version 2.1 said "if every cycle through hand-overs loses weight"; read cycle
     by cycle this is not enough: two cycles from one hand-over back to it, of weight 1/2 each,
     give W = 1 and a singular system (`model-families.md`, Section 7.3).
   - Where the two models disagree on the overlap, a situation that both describe has two
     values, one in each model; which one is used is the metric's rule (ruling 15).
   - The two values agree where the correspondence relates only states that contribute
     equally and send equal weighted mass into every class of related states.
   - For the count with ζ ≠ 1 a hand-over with a spread law cannot be replaced by mixing the
     counts of the entry states.

   **[checked]** with exact arithmetic (`v2-scripts/overlap.py` in private storage; the
   figures are in `model-families.md`, Section 7.5).
4. *Universes.* A map from codes to models of different types lies one universe up, and the
   codes stay in `Type`. **[compiled]** (the Lean review).

Not examined: more than two models; sequence goals across models (how the waypoints of a fine
model count for a coarse goal); the choice between coarse actions when each has its own fine
model; ambiguity across models; quantities across two overlapping models that are not linear,
beyond the one statement on the count; how a family is stored in a robot's state and updated.

### 9.3 What the single-level types permit, and what they leave out

- *Exits.* A terminal state is a state where the description ends. The boundary values are an
  argument (Section 7.2). No marker for exits is added now (Section 11.1, item 6).
- *Skipped steps.* No form is fixed (ruling 30). The replacement candidate takes a contribution
  and a landing kernel for a step (Section 7.2); the common types carry neither.
- *Discounting across two models.* The rates are the metric's (ruling 27), and its rate rule
  is the same in all models of one modeller (ruling 20 (ii)). Time is measured on one scale in
  all models (ruling 38), so for one rate the factor of a duration d is the same in both,
  e^(−ωd); in a generic field it is the same factor function (Section 2.7). So a rate that
  does not depend on the state discounts consistently across the models. For a rate
  that depends on the state, how the rate at a coarse state relates to those at the finer
  states that it summarises is a consistency requirement for later (ruling 27). Boundary values
  are values at a moment and need no conversion.
- *One record for each model.* Nothing presupposes one record per world. Reading: "per
  modeller" (rulings 9 and 25) means a record for each model that the modeller holds. Labels
  of goals and aims do not depend on the states, so two models can use the same labels.
- *Left out, for Stage 6:* the laws of links; the correspondence of the movers of two models;
  over which goals a metric on two models integrates (`model-families.md`, Section 4); the
  joined model as an operation on models.
- *No constraint between two models* is in the types (ruling 15). The two named special cases,
  consistent and contained, are defined for each datum in `model-families.md`, Section 8.

## 10. What the batch then changes

Plan Section 9.3 asks for a proposal (what changes and why, the alternatives, the affected
files, a migration plan), the user's approval, one batch in which all dependent files are
migrated, the full build, and a record in the decisions register. This note is the proposal.
Until 9 December 2026 nothing of the batch was started (ruling 14). **The batch is done** (ruling
37; 9 and 10 December 2026): Section 10.4 lists, step by step, what was met while implementing.
The record in the decisions register is `DECISIONS.md`, Section 5, and the amendments under its
L-items.

### 10.1 Decided texts that the batch touches

"Frozen" are the choices L, fixed in Stage 0.

| Decision | What changes | Ruling | Here |
|---|---|---|---|
| L2, states and carriers | `Rate` is no longer a parameter of `EventGameForm` | 1, 7 | 2.12 |
| L4, rates | replaced: `pre`, and `hold` with a law of the duration for each move; no `disc`, no `occ`; the machinery takes a weight for each move, which the metric computes, and at a step with an input a contribution and a landing kernel | 1, 2, 7, 16, 20 | 2.5 to 2.7, 7.2 |
| L6, labels and meaning maps | `GoalSpec` (with `weight`) becomes `GoalFamily` (carrier, meaning, aims), and `GoalSet` adds the volume; believed behaviour is joint and indexed by aim labels; the aiming map is believed behaviour, no argument of a metric | 8, 19, 21 | 5, 6 |
| L7, laws as predicates | the clauses of `WF` on `disc` and `occ` go, one on `hold` comes; the laws of the record are relative to a game form | 1 | 2.12, 6.2 |
| L11, policies and profiles | `Profile` stays, for own and individual policies; `StatePolicy` carries the machinery; `InfoPolicy` is the type of believed behaviour. The open point "a chance move that draws the profile of goals into the state" lapses | 3, 4, 12 | 3 |
| L12, L14 | the recursion and the path law take a state policy and a weight per move; `PrefixWeightAgrees` likewise | 12 | 2.12, 3.6 |
| L16, with decision 8 and tasks 2.14, 3.9 | the views and bridges are about profiles: "uncorrelated" becomes a condition of every bridge; "discount rate 0" becomes "the weight 1 on every move" | 4, 12 | 3.5 |
| Decision 3, strategies (frozen at Stage 1) | stays for individuals; added: the believed behaviour of the other players is a joint policy on the tuple of their information states | 4, 12 | 3.2 |
| Decision 6, human models, with GO-3, EM-2, EM-3 | no goal average and no goal-averaging measure; the two believed behaviours π_H(g_h) and π⁰_H, joint; volumes for the kinds of goals that have them; the product hypothesis of EM-3 lapses | 3, 4, 8, 9, 19, 21, 22 | 5, 6 |
| Decision 9, groups of agents | the text stays; its scope is added: individual policies | 4 | 3 |
| Decision 10, goal types | a utility function is one kind of goal, in the common base type and without a volume; a human's own discounting sits inside such a goal | 8, 21 | 5.1 |
| Decision 11, horizons | the sentence on the hazard is restated for weights, with its hypotheses | 1 | 2.9 |
| Decision 13, policy model of the AI players | the open policies are those of the modeller's own movers; every other player's behaviour, human or robot, is believed | 9, 17 | 3.4, 6.1 |
| Decision 14 (provisional) | rulings 9 to 11, 13 to 18 and 23 to 25 are recorded with it | 9 to 11, 13 to 18, 23 to 25 | 0, 1, 7, 9 |
| Decision 16, domains | a domain is a set of pairs of a world model and a record; a model of the Round domain carries durations | 2 | 8.2 |
| Decision 17, with task 2.18 | the list of what moves to `Models/` names the new types | 8 | 5.7, 6.5 |
| Question C22, the working default | overtaken: models of partial scope must be natively possible. Items 1 to 3 of plan Section 5.9 are marked as not meeting rulings 11 and 16 and are designed anew at Stage 6 | 11, 16 | 9 |
| Glossary: "Continuation value", "Aiming map", "Policy", "Closing a model", "Hierarchical model" | reworded (Section 10.2) | | |
| Design principle 1 (plan Section 5.1) | "a correlated joint choice needs a chance sub-move" is replaced: a believed joint policy may be correlated, and reads the tuple of information states | 4, 12, 18 | 3.3 |
| Design principle 3 | "only R⁰ and the weights are stored" is replaced: the laws of the durations are stored, and discounting enters through the metric's weights | 1, 7 | 2 |
| Design principle 7 | "continuation values at terminal states are annotations" is replaced: they are inputs of a metric's formula | 16 | 7.2 |
| Principle 1 of plan Section 7.1 | the list of what the core knows gains the laws of durations | 7 | 2.3 |
| Requirement R6 | stands. A correlated believed selection is a case of its "from coarse-graining"; the sentence is extended by what a sub-move records for its owner | 18 | 3.3 |
| Requirement R2 | "each reduction carries the weights and other data that a metric needs" is reworded: these data are inputs of the metric | 16 | 7.2 |
| Requirement R4 | stands; added: a modeller's belief about the present state of its own model is no component of that model's states | 13, 23 | 7.3 |

### 10.2 Passages of the plan and of the registers

Line numbers are those of `plan.md` at commit `5584934`. The first table is the list of the
conformance review of Version 1 (item 13), grouped by what becomes of the passages. The second
table restores the list of Version 1 itself and of `what-belongs-where.md`, Section 8, item 2,
which Version 2 had dropped, and adds the passages that the conformance check of Version 2
named. Step 1 of the batch (Section 10.4) covers both tables.

| What the passages say today | Passages | What they become |
|---|---|---|
| A model or a level stores numbers of a metric: "annotations per metric", terminal states that "carry continuation values", a "stored summary", "count annotations", "power annotations", "continuation sets" | plan 979, 1038–1043, 1254–1255, 1264–1265, 1374–1376, 1442–1472, 1482, 1503–1504, 1949–1971, 1991–1994, 2010–2013, 2022, 2166–2167, 3131; tasks 2.13 (3673–3677), 6.1 (4143–4145), 6.2 (4154–4166), 6.5 (4180–4187), 6.6 (4188–4190); `questions.md` C21; `discrepancies.md` 423, 1262 | inputs of the metric's formula at the blind spots of a model, computed from a finer model or estimated, possibly as a bracket, and held by the robot next to the metric (ruling 16; Section 7.2). The mathematics of these passages stays (the constant c and the kernel K̃, the powerlessness mass, the brackets). What changes is where the numbers are kept: a model holds its world data and its record only |
| Normative inputs (Ψ, ζ) are labels to which each model gives a meaning | plan 2066–2067 | ζ is a parameter of a metric and has no meaning in a model; Ψ is a datum of each world model, and every model has its own (ruling 25; Section 4.1) |
| The others' behaviour as an average over their goals; a product of individual policies; a policy for profiles of goals | plan 320–324, 332–334; task 3.8 (3762–3783) and the glossary of axioms (3814); `DECISIONS.md` 434, 538; `questions.md` C1; `power-axiomatics.md` 98–100; `materials.md` 166 | the two believed behaviours π_H(g_h) and π⁰_H, joint and given directly (rulings 4, 22); the equations of plan Section 3.3 are written with them (Section 6.6); the policy for a profile of goals is no datum, and averaging it is one named way of obtaining the two; of the axioms only the averaging clause of (C1) is left out (Section 8.6); correlation through a joint policy on the tuple of information states, without a chance move (Section 3) |
| Policies, strategies, closing a model | plan 534–542, 548–555; decision 3 (2334–2336); task 1.3 (3421–3428); `DECISIONS.md` 508; `questions.md` D3 | stay for individual policies. Added: believed joint policies (ruling 12); a model is closed with the own policy and the believed behaviour, and where a metric's rule takes one, with a resolution of ambiguity (ruling 24; Sections 3.4 and 7.4) |
| The aiming map as an argument of the count; the "stepwise hypothesis" | plan 601–609; `questions.md` B5, D2; `materials.md` 150, 212, 240 | the believed behaviour for an aim label, a field of the record (ruling 19); the hypothesis becomes the named assumption "one target at a time" (Section 5.3) |
| Who counts; the other players | plan 409–410 with question 9 of plan Section 10 (4826–4827); R4 (4737–4739) | `relevant`, a function of the state, and an argument of the aggregating metrics (ruling 12); own movers, and all others believed (ruling 17) |
| The robot's uncertainty | design principle 4 (plan 1079–1085); `questions.md` C18 | the belief about the present state is a separate item of the modeller's state, and a metric stays a function of the state (ruling 23; Section 7.3); the rest of the principle stays |
| Rates: "discount rate 0", per-rate kernels and transforms, the expected discounted sum of an assistance game | plan 1815–1816, 1908–1915; decision 8 (2453–2455) with tasks 2.14 (3679–3682), 3.9 (3943–3947) and 1.11 (3496–3500); `DECISIONS.md` 525–526; `discrepancies.md` 881 | "rate 0" becomes "the weight 1 on every move"; the finite layer stores laws of durations, no per-rate transforms and no occupation kernels; the discounting of an assistance game sits in the utility goal (ruling 21) |
| Levels, state maps | plan 801–804; plan Section 5.9; task 6.1; question C22 | models of partial scope with links; the maps are partial (rulings 11, 13, 15); designed at Stage 6 |
| Invariance under reordering hidden sub-moves | task 4.4 (4025–4038) | stands for profiles; for a believed joint policy a reordering permutes the conditional laws (Section 3.3), so the statement is extended to them or kept for profiles. The two properties of Section 6.3 do not depend on the order |
| Names | `NAMES.md` rows 90, 132, 139, 258–262, 290 | follow Sections 2.12, 3.6, 5.7 and 6.5 |
| Continuous laws of motion: diffusions "only at the very end"; continuous time "enters only through κ"; the measurable layer and flows | plan 210–211, 935–941, 1062; tasks 7.1, 7.3, 7.6 (4208–4232) | as Section 2.13 says (ruling 34) |

| What the passages say today | Passages | What they become |
|---|---|---|
| A game form stores a discount weight for every discount rate in use, and occupation kernels | plan Section 4.2 (506–512); Section 5.3 (1204–1211); task 1.2 (3399–3403); Appendix A (5145–5148, the fields `disc` and `occ`); `DECISIONS.md`, L2, L4 and core-design questions 6 to 8 | the form stores a law of the waiting time for each move; the weights are a metric's (rulings 1, 2, 7, 20; Section 2) |
| The goal-conditioned policy of a human, "linear per goal, as in decision 6" | plan 1827–1828 | the believed joint behaviour for an aim, a field of the record (rulings 4, 19; Sections 5.3 and 6.1) |
| Players that are not AI players get goal-conditioned policies of their own "from information states"; "for an AI player the decision process is a program" | plan Section 5.10 (2058–2065) | believed joint policies on the tuple of the information states (rulings 4, 12); every player that is not the modeller's own is believed, robots included (ruling 17) |
| "How AI players model each other becomes a modelling choice" | plan 2105–2112 | a robot models other robots as it models humans (ruling 17; Sections 0 and 6.1) |
| Stage 2 writes its definitions "against the unchanged core" | plan 3057–3059 | the batch changes the core first (Section 10.4) |
| Sections, tasks and entries that Version 1 and `what-belongs-where.md` name without line ranges | plan Sections 4.4, 4.5, 4.7, 5.1 to 5.6, 5.9, 5.10, 7.3; the decisions of plan Section 8.1 (the rows of Section 10.1); tasks 2.1, 2.2, 2.4, 3.1, 3.2, 3.5, 7.2, 7.4; requirements R9 (4759) and R11 (4767); `DECISIONS.md`, L6, L7, L11; `NAMES.md`; `questions.md` C1, C25, E12 | read once more in step 1 of the batch against Sections 0 to 9 of this note; every sentence that contradicts a ruling is rewritten |
| The places that refer to question C22 | plan Section 5.8 (the macro view); Section 5.9 (the closing paragraph, and items 1 to 3); decision 14; tasks 2.15 and 6.1; requirement R2; question 8 of plan Section 10; `questions.md` C22; `discrepancies.md` HX-1; `materials.md` | marked as overtaken by rulings 11 and 13 to 16 (Section 9) |
| The entry "What changed" of the plan | new | written with the batch |

### 10.3 Changes of the code that Version 1 did not list

From the Lean review, item 13. The first two, and of the third `isProb_map_iff` and
`WaitLaw.wf_mapK_iff`, are in the tables of Sections 2.12 and 3.6. The lemmas
`expect_mul_const` and `expect_const_mul`, the division ring and the two examples stand in
this list only.

- `moveWeight`, `pathWeight`, `PrefixWeightAgrees` and their lemmas on change of scalars take a
  state policy.
- Legality is relative to a form in every lemma (`σ.IsPolicy G`), and the lemmas that need a
  probability ask it at the draws (`σ.IsPolicyAtDraws G`, Section 3.4); state policies get the
  companions of `onMenu_mapK_iff` and `isPolicy_mapK_iff`, and `updateGroup`, `update`, `mapK`.
- New lemmas of the core: `expect_mul_const`, `expect_const_mul`, `isProb_map_iff`,
  `WaitLaw.wf_mapK_iff`; the Boolean checker of well-formed laws.
- The interpretation of a joint law divides, so `toInfoPolicy` and `toHumanModel` need a
  division ring.
- `RoundExample.game` and `game2` (`Trial/Power/Round.lean`) change with `toGame`; Version 1 had
  them in no table.

The counts of Version 1 that were inaccurate are corrected in Sections 2.12 and 3.6 (the Lean
review, item 12; no conclusion depended on them).

### 10.4 The order

The commit gate builds the main library and the trial library, and nothing that does not compile
enters the repository (rule 38). A change of the type `EventGameForm` breaks every file that
mentions it, so each of the steps 2 and 3 is one commit across all these files.

| Step | Files | What |
|---|---|---|
| 1. Plan and registers (one commit, rule 40) | `plan.md`, `DECISIONS.md`, `NAMES.md`, the registers | the texts of Sections 10.1 and 10.2 |
| 2. Time (one commit) | new `SafeAgents/Core/Wait.lean`; `Core/Fin.lean`; `Metrics/Goals.lean` (since task 2.18 `Models/Goals.lean`, `Power/Metrics.lean`); `Bridges/Mathlib.lean`; `Examples/Toy.lean`; `Trial/CoreSketch/Views.lean`; `Trial/GameTheoryBridge.lean`; `Power/*.lean` in `SafeAgents/` and `Trial/` as far as needed to compile | the family of laws; the field `hold` on moves; a weight per move in place of the rate (Section 2.12) |
| 3. Policies (one commit) | the same files | `StatePolicy`, `lift`, `IsPolicyAtDraws`, `InfoPolicy`, `liftInfo`, `closeWith`; the machinery on state policies; `seqCap` with legs and with boundary values by the number of cells passed |
| 4. The metric's weights | new `Trial/Models/Discount.lean` | the mean duration, `expFactor`, the fit, `SameDiscount`, the statements of Section 2 (`WaitLaw.discount` is in the core, see below) |
| 5. World model and goals | new `Trial/Models/World.lean`, `Trial/Models/Goals.lean` | Sections 4 and 5 |
| 6. The record and the inputs | new `Trial/Models/Humans.lean`, `SafeAgents/Power/Inputs.lean` | Sections 6 and 7 |
| 7. The Round domain (one commit) | `Trial/Power/Round.lean`; `Objects.lean` and `Operations.lean` as far as needed to compile | Sections 8.2 and 8.3; `Trial/Power/Data.lean` and `GoalSpec` go with their last user |
| 8. Objects, then operations | `Trial/Power/Objects.lean`; `Operations.lean` | Sections 8.1, 8.4, 8.5 |
| 9. Notes and handover | `notes/power-axiomatics.md`, `Trial/README.md`, `HANDOVER.md` | brought in line |

- *Met while implementing* (ruling 37; each is a choice the user may want to revisit).
  - Step 2 defines `WaitLaw.discount` (with `WaitLaw.weightOf` and `WaitPiece.discount`) in
    `Core/Wait.lean`, not in step 4's `Trial/Models/Discount.lean` as the table says: the toy
    reads it (Section 2.12), and the main library does not import the trial library. It is a
    definition only. The alternative is a weight of its own inside the toy.
  - Step 2 states `toGame_nextWaypointAt` with the hypothesis that the weight of `WaitLaw.none`
    is 1 (the sub-moves of a round each carry that weight), and
    `Staged.linear_withChoice_step_mapK` without weights (`Staged.linear` has none).
  - `gacMinOver` and `gacMaxOver` apply the weight inside the minimum or maximum, as Section 2.6
    says; the values are today's only for weights that are not negative on forms with `DrawOnly`.
  - Step 4 is in the library in the form of ruling 38 (`Trial/Models/Discount.lean`). The names
    that this note does not print are listed in the head of that file. `clock_split` is
    stated with `WaitLaw.discount` applied to the listed mixture, because a mixture written as
    a list has no dot notation for a law's functions.
  - Steps 5 and 6 are in the library (`Trial/Models/World.lean`, `Goals.lean`, `Humans.lean`,
    `SafeAgents/Power/Inputs.lean`), ported from drafts that compiled on the reviewer's port of the
    core. The statements are those of Sections 4 to 7; five proofs of `Inputs.lean` were redone on
    the core's definitions. The head of each file lists the recommendations of Section 11.1 that
    it follows and the names that this note does not print. `seqCap_nil` is the core's.
    `GoalSet` and `GoalFamily` stand beside the core's `GoalSpec` until step 7.
  - Step 3 keeps profiles where only individuals act: `AimPolicy` and `GoalPolicy` of
    `Models/Goals.lean`, the staged hull (`SafeAgents/Aspiration/Sets.lean`) and the bridge into
    `GameTheory` are stated for profiles. `Leg` is a pair of a state policy and a cell;
    `believed` is a top-level function; `expect_mul_const`, `expect_const_mul` and
    `isProb_map_iff` stand in `Core/Wait.lean`. Section 3.3 was held back for step 7. The
    independent review of step 3 did not finish.
  - Step 7 is in the library (`Trial/Power/Round.lean`), ported from a draft that compiled on
    the reviewer's port of the core.
    - *Names.* `sig2 F` is `F.sig`; `info'` and `subs` are `RoundState.info` and
      `RoundState.subs`; the functions that take a form first (`toGame`, `IsJoint`, `stepLaw`,
      `toInfoPolicy`, `recorded`, `ProbAtDraws`) stand in the namespace `RoundForm`;
      `prefixMass`, `coordMass` and `condNext` stand in the namespace `FinDist`.
    - *Proved there:* the statements of Sections 3.3 and 8.2 that were proved in scratch,
      among them `toGame_instantSubmoves` and `toHumanModel_wf` (given `ProbAtDraws`).
      *Stated without proof:* `toGame_wf`, `toGame_waypointBeforeEnd`,
      `probAtDraws_of_isJoint`, `toGame_nextWaypointAt`, `toGame_isRound`.
    - *The data of part (a) are replaced.* `SyncModel.toPowerData` (so named then) and its
      statements are gone; `Trial/Power/Data.lean` (`PowerData`) stays until step 8 replaces its
      last user, the abstract objects on event game forms.
    - *`Trial/Power/Operations.lean`, as far as needed to compile.* The operations on a
      `RoundModel` are in the form of Section 8.4. Chosen there, where Section 8.4 is silent:
      the new state of a delay gets the weight 1, as under the counting measure;
      `addHuman_stepLaw` is stated for any joint law of the n + 1 humans, with the law of the
      actions of the first n humans as its hypothesis, and is now proved; `prod_stepLaw` is
      stated at pairs of states of which neither is terminal. The operations on `PowerData`
      and the two closure statements that used them (`IsRound.addGoal`, `IsRound.prod`, both
      without proof) are taken out until step 8 defines the operations on the record.
  - Step 8, first half: the abstract objects are in the library in the form of Section 8.1
    (`Trial/Power/Objects.lean`), and `PowerData` is gone.
    - *`Trial/Power/Data.lean` keeps its name* and holds what is not about the record
      (`Meas.apply_le_one`, `Profile.IsPolicyFor` with its two lemmas, Assumption A) and the toy
      data as a record. `FinDist.uniformOn` is kept, though nothing uses it.
    - *A name that this note does not print:* `InfoPolicy.ofProfile π`, a profile as a joint
      policy in which every mover's law reads its own information state. It is legal on every
      group if the profile is legal, and it is uncorrelated. The toy record is built with it.
    - *The toy record's `joint`*, the believed behaviour when no goal is conditioned on, is the
      profile `Toy.prof`. The data of part (a) had a goal-averaging measure in this place,
      which ruling 3 removed; the toy needs some value here, and this one is a choice.
    - *Left in the main library:* `GoalSpec`, `GoalPolicy`, `AimPolicy` and the core's `capability`
      with `capability_mapK` (`SafeAgents/Models/Goals.lean`; the last two in
      `SafeAgents/Power/Metrics.lean`). Section 5.7 says that they go, and the table above lets
      `GoalSpec` go with its last user. Nothing outside these files uses them any more. They are not
      removed here, because Checkpoint 1 cites `capability_mapK` and decision records name the other
      three; removing them is for step 1, with the user's confirmation. (The user has since ruled
      that they stay until task 2.18 of the plan: ruling 40, 10 December 2026.)
  - Step 8, second half: the operations on the record are in the library
    (`Trial/Power/Operations.lean`; Section 8.4).
    - *Proved there:* `IsRound.addGoal`, which Section 8.5 listed as open; the laws of a record
      and of a goal set under an added goal; that listed goal sets stay listed under an added
      goal and under the product; `EventGameForm.liftInfo_syncProd`.
    - *A finding:* the product of two members of the Round domain as a predicate need not be a
      member (Section 8.3). `IsRound.prod` therefore has the hypothesis `NoOwnRecord` for both
      components; it is stated without proof. The user decides how to repair this (Section
      11.1, item 21). (Decided on 10 December 2026, ruling 39: the product is formed along a
      matching of the movers.)
    - *Chosen there, where Section 8.4 is silent:* the new goal of a record has one new aim
      label, also if it is a sequence goal; the pair of two sequence goals is the sequence of
      the pairs of cells, cut to the shorter one, and a pair of goals of different kinds is
      never attained; the product of two joint policies is the empty law at the pairs of event
      types that are not both event types of believed players; `HumanModel.prod` takes one
      mover of each component. (The last two were said of the product with pairs of movers;
      for the product along a matching see Section 8.4 and the next entry.)
  - Ruling 39 applied (10 December 2026): the product in `Trial/Power/Operations.lean` is
    formed along a matching of the movers (Sections 8.3 and 8.4).
    - *Proved there:* `IsRound.prod`, which was stated without proof and with the hypothesis
      `NoOwnRecord`; `IsRound.prod_hidden`; `IsRound.ownersMatch`;
      `EventGameForm.liftInfo_syncProd` and the two statements on the time horizon of a
      product, again for this product; `RoundForm.toGame_ownersMatch`.
    - *Gone:* `EventGameForm.NoOwnRecord` and `SyncExample.syncProd_not_hidden`, with the
      product that they were about. In their place the example
      `RoundExample.syncProd_not_hidden_of_not_injective` shows that `IsRound.prod_hidden` needs
      a matching under which different movers have different matches.
    - *Chosen there, where the ruling is silent:* a matching is two maps with a named
      property, not a bijection, because a mover of the second component that is no player
      may be matched with nobody; the movers of the kind chance are matched like all
      others, and that the owners of simultaneous draws are matched is a hypothesis
      (`EventGameForm.OwnersMatch`), which holds in the Round domain under the hypotheses of
      Section 8.4; a mover is the modeller's own in the product if it is own in the first
      component and its match is own in the second; a human counts at a pair of states if it
      counts at the first and its match counts at the second; the product of two joint
      policies is the empty law at the pairs of event types whose owners are not matched or
      not both believed players.
    - *Still without proof:* `IsRound.prod_nextWaypointAt`, and on the Round domain as a type
      `addHuman_wf`, `prod_wf` and `prod_stepLaw` (all three proved since: the last two in
      step U1 of Phase A, `addHuman_wf` in step X3, 17 December 2026; the first is false as
      stated and proved over a commutative semiring, `IsRound.prod_nextWaypointAt_comm`, 18
      December 2026).
  - Step 9: `notes/power-axiomatics.md` keeps its Sections 6.1 to 6.4 as the record of 3
    December 2026 and has a new Section 6.0, which says what the batch changed under parts (a)
    to (d). A rewrite of those four sections was not made: this note is their specification
    now (Section 8).
  - Step 1 was written last, on 10 December 2026, so that the plan and the registers name the
    library as it is after steps 2 to 9. It applies a draft of 9 December 2026, revised for
    rulings 36 to 38.
    - *Beyond the tables of Sections 10.1 and 10.2:* rulings 36 to 38 (the orders of
      aggregation; the start of the implementation; no time units). Appendix A of the plan
      quotes the core as it is after the batch, with the new module `Core/Wait`. Plan Section
      10 has two new questions: 14, the three questions of Section 11.3, and 15, the repair of
      the product (Section 11.1, item 21). `DECISIONS.md` has a new Section 5 with rulings 12
      to 38.
    - *The registers keep their entries as written at Stage 0.* What the rulings changed is
      said in notes "After the rulings" beneath the entries, not by rewriting them: in
      `questions.md` beneath B5, C1, C18, C21, C25, D2, D3 and E12 (and where the answers B9 to
      B12 are applied), in `discrepancies.md` beneath eleven entries, in `materials.md` at its
      head and in seven rows. That is more than the tables name.
    - *Not done, because it needs the user:* `GoalSpec`, `GoalPolicy`, `AimPolicy` and the
      core's `capability` with `capability_mapK` stay in the main library (the note on step 8
      above). The plan records the point under L6, with the working default that they stay
      until task 2.18.
    - *Also for ruling 38:* the last sentences on time units in `what-belongs-where.md` (the
      readings under ruling 27, Section 4, and item 9 of Section 9) and in `model-families.md`
      (Section 3.6 and two rows) are marked as superseded or rewritten.
- *How far this is tested.* The Lean review ported `Core/Fin.lean` and `Metrics/Goals.lean` (since
  task 2.18 `Models/Goals.lean` and `Power/Metrics.lean`) through steps 2 and 3 in the shape of
  Version 1 (a law for each draw, a weight function on laws), with every proof kept. Version 2
  attaches the law to the move and passes a weight per move. That was compiled as a layer on the
  reviewer's port (Section 2.6) and not as a port of the core, so the size of step 2 in the new
  shape is an estimate. The linear value with a replacement at a step (Section 7.2) is compiled as a
  definition, and its defining equation is proved in scratch (`linValueRepl_eq`, Section 7.2).
- *What depends on the user's answers* (Section 11.3): the first question decides one clause of
  the laws of the record. The order does not depend on the answers. (This sentence is of
  Version 2.1, whose first question, on the players other than h, ruling 26 answered. Of the
  three questions of Version 2.3 the batch implements only the third, the record of one's own
  action, as recommended; rulings 41 to 43 have since answered the first and the third and
  deferred the second.)
- After step 9, part (e) of task 2.1, the 35 axioms, can be specified on the new types.

### 10.5 What the batch does not contain

- No family of models: no links, no spliced model, no metric on two levels, no storage of a
  robot's models in its state (Stages 5 and 6). The batch records rulings 11, 13 to 18 and 23
  to 25, keeps the boundary values an argument, and adds the inputs of Section 7.2 as types.
- No meanings for prevention goals and no kind of meaning for utility goals (tasks 2.2, 2.4).
- No denotation of a law of a duration as a measure on times, so no statement that the standard
  weight is E[e^(−ωD)] (Stage 7).
- No proof of the agreement theorem (task 3.2).
- No change of the 35 axioms; part (e) follows the batch.

## 11. Open

### 11.1 Technical choices, each with a recommendation

Items 16 to 20 were new in Version 2.1. Item 17 is no longer a decision of the note
(ruling 30).

1. **Where the duration of an event sits.** On the move that ends the event; the sub-moves before
   it take no time (recommended; Section 2.5). Today's code puts the factor on the first draw of a
   round. The two give the same linear values at the states between events under three conditions:
   the law of an event is the same on all the moves that end it; the quantity collects only at
   moves that end an event; boundary values stand only at terminal states between events. Without
   any one of them the two differ. **[checked]** by the mathematics review of Version 2 (Section
   2.5).
2. **How the machinery takes the discount.** A weight for each move (recommended; Section 2.6).
   This is how durations enter. Version 1's weight function on laws cannot depend on the landing
   state. The data of the replacement candidate at skipped steps do not enter through the
   weight (Section 7.2).
3. **Where a believed policy must be legal.** At the draws of the form, and only there; this
   version has this one notion (`IsPolicyAtDraws`, Section 3.4). The core's `IsPolicy` asks a
   probability at every pair of an event type and a state with a non-empty menu, and no
   interpretation of a joint law gives one there (Section 3.3). The alternative keeps `IsPolicy` and
   gives every interpretation a default law at such pairs. The lemmas of the port that are stated
   with `IsPolicy` are restated in the batch.
4. **The conditional laws at prefixes of mass 0** (Section 3.3): the law of that entry alone
   (recommended). With factors of mass 1, menus without repetitions and prefixes of the mover's
   own length, a product then stays the product at every prefix.
5. **How the record serves goals of every kind** (Section 5.1): generic in the type of its goal
   families (recommended); or base families with the volumes as a separate argument; or one record
   type for each kind.
6. **A marker for exits**: none now (recommended). A link will mark them (Section 9.1), and
   nothing in Stage 2 would read a marker.
7. **The boundary values of a sequence goal**: in the replacement candidate they are given by
   state and number of cells passed; Section 7.2 shows that the state alone is not enough. They
   are data of that candidate (ruling 30; Section 8.8), not a choice of the note; what is left
   to choose is the representation, a function of the state and the count (recommended).
8. **Numbers at blind spots and the abstract objects**: the twelve objects stay objects of
   models without exits and without blind spots (recommended; ruling 12). A candidate for models
   with blind spots is an object of the form `GACObjectAt K D`, with the type `D` of its data
   chosen by the candidate and the data given for each human and goal (ruling 30; Section 8.1).
   The alternative, every object with a slot of one fixed type, would fix a form, which
   ruling 30 excludes.
9. **Fixed durations** are numbers of the model's field, any d ≥ 0 (decided by ruling 38;
   Section 2.3). Versions up to 2.3 recommended whole numbers of a model's time unit here,
   because a general field cannot compute γ to the power of a duration; the user had not
   answered, and the recommendation contradicted continuous time. It is withdrawn. *Still to
   choose*: whether durations get a type of their own, the real numbers, apart from the field
   of the values. Then an example over the rational numbers could state an irrational
   duration, at the price that its well-formedness has no Boolean checker and its mean duration
   needs a map of its own. Recommended: durations in the field, as specified.
10. **Where the discount sits.** No world model has a time unit (ruling 38). The discount is
    the metric's (ruling 27): an object is given its metric's rule, which says for each person
    and state how fast the metric discounts per unit of time, and what that makes for every
    duration (the factor function; `DiscountRule`, Section 8.1). With real numbers the second
    follows from the first, e^(−ωd), and nothing is to choose. With other numbers, such as
    fractions, the factors are given beside the rate. The alternative, a rule with rates only,
    cannot compute e^(−ωd) in a general field of numbers.
11. **Equality of laws** in `InstantSubmoves` and `IsRound`: literal (recommended; the images of
    `toGame` satisfy it by definition). `SameDiscount` (Section 2.8) is for summaries; it is
    stated over the real numbers (recommended), since over the rational numbers no factor
    function turns all sums of durations into products (Section 2.7).
12. **Ψ**: a weighted list (recommended) or a function on the states; a companion record
    (recommended) or a field of the game form.
13. **The carrier of a goal family**: a predicate (recommended; a trajectory goal set has
    infinitely many goals) or a list.
14. **The relevant humans**: a field that is a function of the state, and in addition an
    argument of the aggregating metrics, of type X → List S.M with the field as default
    (ruling 12; Section 8.1). Which of them are summed where is the rule of each candidate
    (ruling 28), within the argument (a reading).
15. **Names and places.** `HumanModel` is a working name; after ruling 17 the record is of all
    other players, and a name that says so is chosen in the batch. New trial files in
    `Trial/Models/`. `CountObject` is kept as an object of its own. `FinDist.uniformOn` is no
    longer used; kept as a utility or removed.
16. **A mover's own sub-move in its information state** (bookkeeping of the encoding, not a
    ruling; Section 3.3). A simultaneous, correlated selection of a round is written as
    successive hidden sub-moves. After a person has selected, its information state records
    the action selected, for the rest of the round: perfect recall of its own action within the
    round. The record is written after the selection and is read only by the later factors of
    the joint law (the law of the next person's action given the earlier ones, which reads the
    tuple of information states), never by the person's own choice, which is made once, before
    the record exists. No other person's own information contains it. So no information state
    contains the outcome of a selection that is made from it.
    - *Alternative, an open choice:* one joint draw per round in the core: a mover for the group
      draws the joint action of the round in one move, and no information state records an own
      action. The core then needs a mover that stands for a group, and what each member could
      have done alone is no longer visible in the form (Section 3.3, alternative (d)).
    - Recommended: the record, since the core does not change and the joint policy reads the
      tuple of information states, as ruling 12 says; the alternative if the user finds the
      widened information state unacceptable.
    - **Decided by the user: the record** (ruling 43, 10 December 2026).
17. **Numbers at blind spots: which candidates to carry.** Ruling 30 makes the form a part of
    each candidate metric, so this is no longer a decision of the note, as it was in
    Version 2.1. Recommended: carry the replacement candidate (a pair (c*, K*) for a step,
    Section 7.2) as the machinery of the linear part, because for metrics that are linear in
    the boundary values the refinement axiom forces exactly these data (Section 8.7); keep the
    factor candidate as its special case where supp K* ⊆ supp P; and give the candidate
    metric with ρ ≠ 1 its own data, a vector of moments, only once the user decides whether it
    should satisfy the truncation axiom. **[checked]** (scripts `repl_input.py` and
    `splice_flags.py`, Section 7.2). Decided on 10 December 2026 (ruling 41): the candidate with
    ρ ≠ 1 is kept as one that is known to fail the axiom, and it is not given the moments.
18. **Whom the candidate metrics count** is no longer a choice of the note (ruling 28;
    Section 6.6). Version 2.1 fixed the list at the state of evaluation; that is withdrawn.
    Recommended: state the paper's candidate on models with a constant population only; carry
    the candidates (A), (B) and (C) for other domains; let the proposed axioms of Section 6.6
    decide between them.
19. **"Uncorrelated" for an interpreted product**: asked at the draws of the form
    (`UncorrelatedAtDraws`, recommended; Section 3.5), as legality is. At tuples of information
    states that no draw produces, the interpretation of a product is not the product. The
    alternative changes the default law away from the draws.
20. **The "others" properties are stated event by event**: through the law of what the players
    other than h do in one event (Section 6.3), and not sub-move by sub-move, because the order of
    hidden sub-moves has no meaning. In the Round domain they are statements about the marginal of
    the believed joint law.
21. **The Round domain as a predicate, under products** (new; found in step 8 of the batch,
    Section 8.3). The product of two signatures has pairs of movers. A pair that mixes the
    roles, such as a human of one component with the robot of the other, is a player of the
    product that never moves. The clause `hidden` ("nobody but the owner of a sub-move learns
    anything from it") fails for such a pair as soon as a human's information state records
    its own sub-move (item 16). So the predicate is not closed under the product as defined.
    - (a) *Restrict `hidden` to the robot and the listed humans.* The product is then a
      member. The clause no longer says what other players learn, and a believed joint policy
      reads the information of all believed players, so it could read what such a player sees.
    - (b) *Form the product along a matching of the movers*: the product has the movers of the
      first component, the robot matched with the robot and the humans in their listed order,
      as (I7) pairs them. No mixed pair exists; `hidden` holds for the product as it stands
      (**[one route]**: for a matching that is injective); and the product of joint policies
      needs no helper movers. `GameSig.prod` and what is built on it change.
    - (c) *Leave both, and state axioms about products on the Round domain as a type*, where
      the humans of both components have the same indices. `IsRound.prod` then keeps the
      hypothesis that excludes recorded sub-moves.
    - Recommended: (b). The mixed pairs have now made two clauses false (Section 8.3), and
      they are not players of the game that the product is meant to be.
    - **Decided by the user: (b)** (ruling 39, 10 December 2026). Sections 8.3 and 8.4 are
      revised for it, and the library has followed (plan rule 35; Section 10.4, "Ruling 39
      applied"). That `hidden` holds for the product along a matching, and that the product
      of two members is a member, are **[proved in the library]** (`IsRound.prod_hidden`,
      `IsRound.prod`).

### 11.2 Readings, and what is not settled

Readings, to be corrected if wrong:

- *Rulings 9 and 25*: a modeller holds one record of the other players, and one Ψ, for each of its
  models (Sections 0, 6.1, 9.3). The rulings say "per robot" and "every model has a weight on
  states"; that there is one record for each model is the reading.
- *Ruling 10*: the metrics that a robot uses, and so their parameters, are per robot. No type
  depends on it.
- *Ruling 15*: "no constraint between two models of one modeller" is read as holding for every
  datum that two models both have, and not only for those that the ruling names (Section 1.4).
- *Ruling 17*: whether an agent is a human is read from the state through `relevant`; a robot that
  is unsure holds a belief over states (Section 7.3).
- *Rulings 20 and 27*: ruling 20 (ii) stands, as confirmed by the user: a rate is per unit of
  time, and the metric's rate rule is the same in all models of one modeller. (The time unit of
  a model, which Versions up to 2.3 attached to ruling 20, is withdrawn by ruling 38.) Ruling 27
  adds that the rule may depend on the human and on the state. Reading: only how a rate that
  depends on the state, read at a coarse state, relates to the rates at the finer states that
  it summarises is a consistency requirement for later (Section 2.1). Version 2.2 had made the
  sameness of rates across models a later requirement; that was a reading, not a ruling.
- *Rulings 3 and 15*: "volumes add up when goals are merged" is a named property of two goal sets,
  not a law (Section 5.5).
- *Labels*: two humans may give one label different meanings (Section 5.1).
- *Consistent and contained*: the definitions, datum by datum, of `model-families.md`, Section 8,
  are this note's; ruling 15 names the two cases and does not define them.
- *Ruling 39*: the ruling names the robot and the humans. It is read as a matching of all
  movers of the first component, those of the kind chance included, given as a map with a map
  back. That the owners of simultaneous chance draws are matched is then a hypothesis of the
  statements on the product, and not a consequence of the Round domain (Section 8.4).

Not settled, or not honoured as stated:

1. *"Uncorrelated in the analyst's finest model"* can be asked of a finite model that the analyst
   designates. That coarser joint policies arise from uncorrelated finer ones cannot be stated
   before the continuous layer (Stage 7).
2. *"Fit the true law sufficiently well."* The exact fit is defined (Section 2.7). No measure of
   the quality of an approximate fit is specified.
3. *The family of laws is not closed under the race of composite laws* (Section 2.3).
4. *The terminal hazard* (Section 2.9). The identity holds law by law and move by move
   (**[checked]**). A hazard form exists exactly if the survival factorises over the draw and the
   move; its construction where the pre-event state records the source is **[one route]**. Where
   the landing carries the survival, the new state receives waypoint mass, and the values on the
   old states agree if it lies in no target or cell and has Ψ = 0.
5. *Lemmas for weights per move that were not ported* (Section 2.6): update of a group, tables,
   the versions with a choice, change of scalars. The versions with a minimum or maximum equal
   today's values only for weights that are not negative, on forms with `DrawOnly`.
6. *Families of models*: more than two models, sequence goals across models, updating and storage
   (Section 9.2; `model-families.md`, Section 7).
7. *Who is alive at a state* has no datum of its own. It shows in the state and in `relevant`. No
   model of the trial has births. Whose power counts is an argument of the aggregating metrics
   (ruling 12); who is summed where is the rule of each candidate (ruling 28), and the reading
   that the second acts within the first is to be confirmed. The axioms that would decide
   between the candidates (A), (B) and (C) are proposals (Section 6.6).
8. *Truncation, refinement and ρ* (Section 8.7). Proved on paper: with the metric's own
   quantities as continuation data, the candidate metric satisfies the truncation axiom exactly
   for ρ ∈ {0, 1}, or for γ_r = 0, on a domain with the richness stated there. For a whole
   number ρ ≥ 2 the moments of the tail sum up to ρ suffice as a datum; otherwise no finite
   datum is known (**[one route]**; `model-families.md`, Section 3.5). Which form the refinement
   axiom forces for metrics that are not linear is not examined. This is for the T and L axioms
   of part (e).
9. *Assumption A at sub-moves* (question E12) is as open as before.
10. *Ambiguity*: no rule is fixed and the list of rules is not closed, by ruling 24 (Section 7.4).
    The brackets of Section 7.2 are monotone in an input only for values that are not negative,
    and through equations (2) to (4) only for positive exponents.
11. *The count in the continuous limit* over finer and finer partitions was not checked (Section
    5.4).
12. *A robot's decision procedure*, and how its models and inputs are stored in its state (Stages
    5 and 6).
13. *The general forms of equations (3) to (5)* are not written (Section 6.6). It is not decided
    how the sum of (4) reads the durations of the steps. The candidate, `WaitLaw.length`, has no
    reader, and is the mean discounted duration only for ω ≠ 0.
14. *Obligations of the batch in Lean*, each stated here and not proved:
    - that `IsJoint` gives `ProbAtDraws`, the one hypothesis of `toHumanModel_wf` (Section 8.2;
      **[checked]**);
    - that the "others" properties of the interpreted record are equivalent to those of the Round
      domain, and that the number of moves that `othersLaw` reads is enough (Sections 6.3, 8.2;
      **[one route]**; one direction proved on 25 December 2026,
      `RoundModel.toHumanModel_othersIgnoreAim`, the converse open);
    - that the interpreted product is uncorrelated at the draws (Section 3.5; **[checked]**; proved
      on 25 December 2026, `RoundForm.embPS_uncorrelatedAtDraws`);
    - the lemmas of the port that ask `IsPolicy` (the law of a move and of a step are probabilities,
      the laws of paths, the bridge to Mathlib), restated with `IsPolicyAtDraws` (**[one route]**);
    - the landing bound with the data of the replacement candidate, under `LandsBelow`
      (Section 7.2; **[one route]**); the defining equation of the linear value with replaced
      steps, and the values with no data, are now **[proved in scratch]**;
    - the map that moves the law of a form of today with several sub-moves to the moves that end
      the event (Section 2.5).
15. *A limit of the "others" properties*: where a player sees inside an event what h has done, the
    event-level property fails although the player's rule does not read the aim (Section 6.3).
16. *May a believed behaviour for an aim read the time elapsed since the last event?* The aim of
    the trajectory note does. A policy on information states cannot, unless the information state
    records that time, and no model of this note does. Not decided.
17. *Data without a reader in the replacement candidate*: the data for a player that stands for
    several people and for an absent human (`PeopleInputs`), which wait for the general form of
    equation (3); and a sequence goal reads only the kernel K* of a replaced step, not what is
    collected inside it (Section 7.2).
18. *Properties defined in words only*: "the law of an event is fixed by its start" (condition 1
    of Section 2.5), "the race at x is stated coherently" (Section 2.3), "the cells are a
    partition" (Section 5.2).
19. *`SameDiscount` in a generic field.* It is stated over the real numbers only. A version
    for a generic field would quantify over the factor functions that turn sums into products
    on the durations concerned; it is not written (Section 2.8).
20. *The belief as a start law*: the value at a belief is the mean over the belief only for
    quantities that are linear in the law of the start state (and L follows from 2^(−L)). For the
    others (I_h, P) no value at a belief follows from the values at the states; what is done then
    is a rule of the decision procedure (ruling 23), and what such a rule needs is not designed
    (Section 7.3).
21. *Which axioms the candidate metrics are to satisfy*: truncation and refinement (Section 8.7),
    the axioms on who is counted (Section 6.6), and the rest of the axioms of part (e), are
    proposals until the user rules (ruling 30). Section 8.8 lists, for every place where this
    note fixes how a metric behaves, whether it is a candidate's choice or an axiom.

### 11.3 Questions that only the user can answer

Three questions, in plain words.

1. **Do you accept ρ = 1?** Ruling 29 already asks for the truncation axiom ("should be turned
   into an axiom"): if the description stops at some states, and one is told the metric's own
   values there as computed in the full model, the values before those states follow
   (Section 8.7). For the paper's candidate this holds exactly when ρ = 1 (apart from the
   degenerate cases ρ = 0, where L is always 0, and γ_r = 0, where L looks at the present
   only). What is open is whether to accept that consequence. *The choice:* accept ρ = 1 (or
   ρ = 0, or γ_r = 0) for the candidates that are to satisfy the axiom; or keep ρ ≠ 1 as a
   candidate that fails it, which then needs at every boundary more numbers than the metric's
   own values (for ρ = 2, also the mean of the discounted future sum). Recommended: accept
   ρ = 1, and keep ρ ≠ 1 as a candidate that is known to fail the axiom.
   **Answered (ruling 41, 10 December 2026): accepted, as recommended.** The candidates that are
   to satisfy the truncation axiom have ρ = 1; ρ ≠ 1 stays in the list as a candidate known to
   fail it; the larger datum is not adopted.
2. **Which of the proposed axioms on who is counted do you want?** Section 6.6 proposes four: a
   human who is never alive changes nothing; a death never raises long-term power; humans not
   yet born do not count; truncation as in question 1. Candidate (A) counts all humans, alive or
   dead; (B) those alive where the sum is taken; (C) those alive when the robot evaluates. B
   fails "a death never raises power" when ηρ > 0; C fails truncation where someone is born or
   dies; A fails "a human who is never alive changes nothing". No recommendation: this is a
   value judgement.
   **Deferred by the user (ruling 42, 10 December 2026): "decide later."** With the datum that
   the same ruling asks for, the continuation value for the set of humans of the evaluation, C
   satisfies truncation for ρ = 1, so the sentence above on C is superseded (Section 6.6). To
   complete the table, the capability of a human who is not alive has to be settled.
   **Withdrawn (ruling 46, 10 December 2026):** no axiom is required; the table is a result.
   The capability of a human who is not alive is settled by the same ruling: goals can be
   attained after death, and a dead human does not choose.
3. **To confirm: within one round, a person's information may record the action that this
   person has just chosen**, and only the later draws of the other people's actions in the same
   round, through the joint law, read it; the person's own choice never does, since it is made
   before the record exists (Section 11.1, item 16). This is how a correlated simultaneous choice
   is written step by step. The alternative is one joint draw for the whole round by a group
   mover. Recommended: the record.
   **Answered (ruling 43, 10 December 2026): the record.**

Answered since Version 1: real time and the rate (ruling 20), the aim (ruling 19), utility goals
(ruling 21), behaviour inside a coarse model (ruling 18), other robots (ruling 17), axiom (C1) and
the paper (ruling 22). Answered since Version 2: where a robot's uncertainty about the present
situation is kept (rulings 23 and 24), and who sets the yardstick of power (ruling 25: each
modeller, in each of its models; p₀ is stored with the goal set). Answered since Version 2.1: no law
relates π_H(g_h) to π⁰_H (ruling 26); discount rates are the metrics', flexible per human and state
(ruling 27); who is counted is part of each candidate (ruling 28); a truncation axiom is to be
stated and examined (ruling 29); the form of numbers at blind spots is the candidates' (ruling 30);
continuation values are the metric's own quantities (ruling 31).

## 12. What changed since Version 1

Version 1 is commit `d7766eb`. One row for each finding of the three independent reviews and
for each ruling since. The middle column says what the specification does now, in Version 2.3;
where Version 2 or Version 2.1 did otherwise, Sections 13 and 14 say so. "Open" means that the
specification does not resolve it.

### 12.1 The mathematics review

| Finding | What the specification does now | Section |
|---|---|---|
| 1. The interpretation of a product was not the product at prefixes of mass 0, and so not uncorrelated | default: the law of that entry alone, with its hypotheses; the interpreted product is uncorrelated at the draws (`UncorrelatedAtDraws`), not at every tuple of information states | 3.3, 3.5 |
| 2. "Clocks and fixed times together are an approximation over the rational numbers" was too strong | the exact fit is defined and exists over the rational numbers for commensurable numbers; what stays: the time unit −ln γ/ω is no rational number | 2.7 |
| 3. "Without proportionality the two differ" is false at ζ = 1 | corrected: equal at ζ = 1 and at ζ = 0; the parts contribute at least as much for ζ > 1 and for ζ < 0, and at most as much for 0 < ζ < 1 | 5.5 |
| 4. The list of places that read a terminal state as the end was incomplete | six places | 7.2 |
| 5. The landing bound gives "capability at most volume" only with boundary values 0 | hypothesis added | 5.6 |
| 6. The integral over a trajectory goal set exists only with boundary values 0 | hypotheses added (also ζ > 0) | 5.4 |
| 7. The kernel of the count where Ψ({s′}) = 0 | the kernel is 0 there | 5.4 |
| 8. Volumes multiply under the product only with p₀ = p₀₁·p₀₂ and equal lengths | stated with these hypotheses | 8.4 |
| 9. `prod_stepLaw` for joint laws needs lists of length n | hypothesis `IsJoint` for both | 8.4 |
| 10. The mean duration of a cut clock can be negative | the condition is stated and proved equivalent to a mean that is not negative; it holds for the true value; in a generic field it is a named property | 2.4 |
| 11. The statement on the hazard held only for a hazard model with tilted laws, and needs three hypotheses | restated so; proved piece by piece, with the two denominators not 0; the identity law by law and move by move is checked; a hazard form exists exactly if the survival factorises; no claim for the length of a step | 2.9 |
| 12. A summary's waiting time is exact only if the law is attached to the transition | the law is attached to the whole move | 2.5, 2.10 |
| 13. The "stepwise hypothesis" was never stated, and one state policy cannot be stepwise at a coarse resolution | behaviour is indexed by the aim; the named assumption "one target at a time"; a sequence is evaluated leg by leg | 5.3 |
| 14. The third named property (reads the group's information and its own record) was imprecise | dropped: a believed policy reads the tuple of information states by its type | 3.2, 3.3 |
| 15. "The same weight under every multiplicative weight function" separates laws that every discount identifies | `SameDiscount`: the same weight under every standard discount, for laws in one time unit; versions with tied factors for two units | 2.8 |
| Addition: Ψ as a finite measure | confirmed; only (Ψ, p₀) up to a common factor matters | 4.1 |
| Addition: the claim on exact fits | confirmed, with the link between the numbers that was implicit | 2.7 |
| A search claim on `occ` was inaccurate | corrected | 2.12 |

### 12.2 The conformance review

| Finding | What the specification does now | Section |
|---|---|---|
| 1. A joint policy read the whole state; ruling 12 asks the tuple of information states, as a law or by type | `InfoPolicy`: by type | 3.2 |
| 2. The device for correlation (a later sub-move reads the earlier ones) could not live under ruling 12 as worded | the own sub-move is part of the owner's information state in the Round domain (a choice, Section 11.1, item 16) | 3.3, 11.1 |
| 3. The hierarchy was excluded and "nothing" concluded, against rulings 13, 14 and 16; no inputs for skipped steps and group players; no datum for where a model starts | numbers at blind spots, in a form that each candidate fixes (ruling 30), with the replacement of a step as one candidate; a fine model beneath a coarse step and two models side by side examined on paper; links named; the batch not started | 7.2, 7.3, 9, 10 |
| 4. The aiming map was moved into the believed behaviour without saying so | said: it is believed behaviour (ruling 19), indexed by aim labels | 5.3 |
| 5. The time unit was a field of nothing; γ "per time unit" | `unit`, a field of the world model; γ stands for e^(−ωu) (`FactorFits` over the real numbers, the tie of two factors in a generic field); that the number s agrees in its two places is a named property, not a law | 2.3, 2.4, 2.7 |
| 6. Utility goals could not use the common record | goal families without volume; the record is generic in the kind of family | 5.1, 6.1 |
| 7. "World model" was the form with Ψ, but everything took the bare form; Ψ was frozen into volumes | the objects take the world model, the Round domain has a map to one (`RoundModel.toWorld`); the laws of the record and the capability read the form inside it; the trajectory goal set is built from the world model; (Ψ, p₀) up to a factor | 4, 6.2, 8.1, 8.2 |
| 8. "The paper's π_ℋ is admitted as it stands" was false of its index; (C1) speaks of an average | settled by ruling 22: the equations stand, written with π_H(g_h) and π⁰_H; a policy for a profile of goals is no datum; (C1) is formalised without its averaging clause | 6.6, 8.6 |
| 9. `cond h g` for whole sequences had no reader; nothing related `cond` to `joint` | `cond` is indexed by aims; `OthersIgnoreAim`, `OthersAsJoint` | 5.3, 6.3 |
| 10. Data without a place: the belief about the present state; who is alive; other robots; the resolution of ambiguity; storage | the belief is a separate item of the modeller's state and a metric stays a function of the state (ruling 23); no rule for ambiguity is fixed (ruling 24); other robots are believed (ruling 17); who is counted is the rule of each candidate (ruling 28). Storage: open | 6.6, 7.3, 7.4, 11.2 |
| 11. Readings stated as settled: whose Ψ; one record per model; meanings per human | marked as readings where they stand and in Section 11.2; whose Ψ: ruling 25 | 0, 4.1, 5.1, 6.1, 9.3, 11.2 |
| 12. Cells need not be a partition; resolution and p₀ free per human and robot; the note stores c and K̃ in the coarse model | partition: a named property; the yardstick: per modeller and model (ruling 25); c and K̃: numbers at blind spots, no data of a model (rulings 16, 30) | 5.2, 7.2 |
| 13. Plan passages not listed | listed, with the list of Version 1 itself | 10.2 |
| 14. `UnitWeight` ties world models to a metric; `syncProd` keeps the first component's law; a summary depends on behaviour | `UnitWeight` is a hypothesis of statements, no law of a model; said in Section 2.11; ruling 18 | 2.6, 2.11, 1.3 |
| Q1, the time unit | ruling 20 | 2.4, 2.7 |
| Q2, who sets the yardstick | ruling 25 | 0, 4.1 |
| Q3, the aim | ruling 19 | 5.3 |
| Q4, the others when they do not react | open: question 1 | 6.3, 11.3 |
| Q5, utility goals | ruling 21 | 5.1 |
| Q6, axiom (C1) and the paper | ruling 22 | 6.6, 8.6 |
| Q7, the uncertainty about the present situation | rulings 23 and 24 | 7.3, 7.4 |
| Q8, behaviour inside a coarse model | ruling 18 | 1.3 |
| Q9, other robots | ruling 17 | 3.4, 6.1 |

### 12.3 The Lean review

| Finding | What the specification does now | Section |
|---|---|---|
| 1. The new clause of `IsRound` on the players is false in every product | dropped; the owners of charged draws say it | 8.3 |
| 2. The ruling, read literally, admits only products in the Round domain | the own sub-move in the information state | 3.3 |
| 3. A property over histories needs a start state, which `IsRound` has not | the property is dropped | 3.3, 8.3 |
| 4. "For every group" holds for subgroups only | the statement went with the property | 3.3 |
| 5. `HumanModel.WF` did not compile | compiled, with `IsPolicyOn` and `believed` defined | 6.2 |
| 6. `WaitPiece.mapK` was not defined | defined (the reviewer's port) | 2.3 |
| 7. Ten snippets failed for missing binders | every snippet of this version is checked against the compiled files | the header |
| 8. Missing hypotheses: an ordered ring; 0 ≤ ω | added | 2.3, 2.7 |
| 9. The integral fails for ζ = 0 and for boundary values other than 0 | hypotheses added | 5.4 |
| 10. The interpretation of a joint law is not legal at every pair of an event type and a state | one notion of legality, at the draws (`IsPolicyAtDraws`); the laws of the interpreted record are proved from the hypothesis `ProbAtDraws`, which is not yet proved from `IsJoint` | 3.4, 8.2, 11.2 |
| 11. `CapBelowVolume` over all states forces volumes of at least 1 | stated on a set of states | 5.6 |
| 12. Six inaccurate counts of declarations | corrected | 2.12, 3.6 |
| 13. Changes of the code that were not listed | listed | 10.3 |
| 14. One label type for all humans, and `H.cond h [c]` needs labels that are lists; no Boolean checker; no exit marker; no object reads `relevant` | aim labels; the checker and the marker are stated as prices or choices; the aggregating metrics take the humans whose power counts as an argument, by default `relevant` (ruling 12), and who is summed where is the rule of each candidate (ruling 28) | 5.1, 5.3, 6.6, 8.1, 11.1 |

### 12.4 The rulings since Version 1

| Ruling | Where it is taken up |
|---|---|
| 12, what a joint policy reads; who counts; volume 1 and no exits in the Round domain | Sections 3.2, 6.1, 7.1, 8 |
| 13, a model is a summary of a part of reality | Sections 1.1, 7.3, 9 |
| 14, nothing is applied before the specification is right | the header; Section 10 |
| 15, no constraint between two models of one modeller | Sections 1.4, 5.5, 9.3 |
| 16, inputs at blind spots; with ruling 30, their form is the candidate's | Sections 7.2, 8.7 |
| 17, other robots | Sections 0, 3.4, 6.1 |
| 18, behaviour inside a coarse world model; ambiguity | Sections 1.3, 3.1, 7.4 |
| 19, one behaviour for each target; the assumption "one target at a time" | Section 5.3 |
| 20, the law on the whole move; real time; one rate rule per unit of real time, the same in all models of a modeller (ruling 20 (ii)), by human and state (ruling 27) | Sections 2.1, 2.4, 2.5, 2.7 |
| 21, goals of every kind in one type; volume only for the lumpy kinds | Sections 5.1, 5.2, 6.1 |
| 22, the candidate metrics; the symbols π_H(g_h) and π⁰_H; the link to the paper | the header; Sections 6.1, 6.6, 8.6 |
| 23, a metric is a function of the state; the belief is a separate item of the modeller's state | Sections 0, 7.1, 7.3 |
| 24, no rule for ambiguity is fixed; the entry law belongs to the link | Sections 7.3, 7.4, 9.1 |
| 25, every model has its own weight on states; p₀ with the goal set | Sections 0, 4.1, 5.2, 8.2 |
| 26, no law between π_H(g_h) and π⁰_H | Sections 6.3, 8.6 |
| 27, discount rates only in metrics, flexible per human and state | Sections 1.2, 2.1, 2.7, 6.6, 7.1, 8.1 |
| 28, who is counted is part of each candidate; the paper's candidate on a constant population | Sections 6.6, 8.1, 8.6 |
| 29, a truncation axiom; does it force ρ = 1 | Section 8.7 |
| 30, the form of numbers at blind spots emerges from axioms; candidates only | Sections 7.2, 8.1, 8.7, 9.2 |
| 31, continuation values are the metric's own quantities in the full model; a short summary | Section 8.7; `model-design-summary.md` |

### 12.5 Design changes that no finding asked for

- A weight for each move replaces the weight function on laws in the machinery (Section 2.6).
  It follows from ruling 20. In the replacement candidate the data at a skipped step replace
  the step (Section 7.2).
- The duration of an event sits on the move that ends it (Sections 2.5 and 11.1, item 1).
- The record says which movers are the modeller's own, in place of who is an AI player
  (ruling 17; Section 6.1).

## 13. What changed since Version 2

Version 2 is commit `6410b3d`. Two independent checks of it reported: a conformance check with
twelve findings, and a mathematics review with the items A1 to F3. Rulings 23 to 25 came after
Version 2. "Departed" means that Version 2.1 does something other than what the finding asked,
or leaves it open; the reason is given. This section records Version 2.1; where Version 2.2
changed what it did, Section 14 says so.

### 13.1 The conformance check of Version 2

| Finding | What Version 2.1 does | Section |
|---|---|---|
| 1. Two notions of legality; the laws of the record of the Round domain were not claimed | one notion, at the draws (`IsPolicyAtDraws`); `closeWith_isPolicy`, `aimed_isPolicy` and `plain_isPolicy` are proved for it; `toHumanModel_wf` is proved from `ProbAtDraws`. Departed: `ProbAtDraws` is not proved from `IsJoint`, and the port's lemmas with `IsPolicy` are not proved again | 3.4, 6.2, 8.2, 11.2 |
| 2. One rate (ruling 20): γ a free argument of every object; γ_h against γ_r; ω in no signature | a record `Discount` (rate and factor) for each place of discounting; `TPObject` and `LPObject` take two; in a generic field the tie of two factors (`FactorsTied`, `Discount.Tied`); "one rate for each place" is a reading, put to the user | 2.1, 2.7, 8.1, 11.3 |
| 3. Ruling 16 only partly in the types: fields without a reader; no slot for what is collected inside a step; the factor needs support and can exceed 1; no row for a human left to chance | the input at a skipped step is a replacement (c*, K*), with readers (`linValueRepl`, `gacRepl`); the factor form is the special case; the row is added. Departed: the inputs for a player that stands for several people and for an absent human have no reader, and a sequence goal has no slot for a replacement | 7.2, 11.2 |
| 4. Rulings 11 and 13 to 15 narrower than ruled: two models side by side not examined; `Link` typed for one case; "consistent" and "contained" not defined; indices swapped between the two notes | two models neither of which contains the other are worked out on paper and checked with a script; `Link` covers a fine model beneath a state, beneath an action, and two models side by side; both words defined datum by datum; one convention for the indices | 9; `model-families.md` 7, 8 |
| 5. The list of plan passages of Version 1 itself was gone | restored, with the missing ranges | 10.1, 10.2 |
| 6. Section 11 incomplete; the questions not in plain words | items 16 to 20 of Section 11.1; items 13 to 20 of Section 11.2; the questions rewritten | 11 |
| 7. Readings stated as settled | marked as readings where they stand, and collected | 0, 1.4, 5.1, 5.5, 6.1, 11.2 |
| 8. The Round domain had no map to a world model; "signatures of today"; "the laws take the world model" against "relative to a form" | `RoundModel.toWorld`, with the time unit 1; the sentence on the signatures corrected; one statement: the objects take the world model, the laws of the record read the form inside it | 4.2, 6.2, 8.1, 8.2 |
| 9. Names with two meanings; "instances" for models | `believed` for the believed players, `Leg` and `aimed` for sequences, `boundary` for boundary values, θ for the hazard factor, ν for joint laws, t′ in equation (4), π′ for a second profile; "random models", "random pairs" | the header; throughout |
| 10. The two "others" properties depended on the order of hidden sub-moves | stated through the law of what the players other than h do in one event; in the Round domain through marginal laws. Departed: the equivalence of the two forms is not proved | 6.3, 8.2, 11.2 |
| 11. Named but not defined; may an aimed behaviour read the elapsed time; `Link.exit`; the second clause of `InstantSubmoves` | "the race at x is stated coherently" and "the cells are a partition" are defined in words, "contained" datum by datum; the link is redesigned; the second clause is said. Departed: the elapsed time is open | 2.3, 2.5, 5.2, 9.1, 11.2 |
| 12. Section 12 overstated in four rows; one sentence of Section 10.3 | the rows and the sentence are corrected | 10.3, 12 |

### 13.2 The mathematics review of Version 2

| Item | What Version 2.1 does | Section |
|---|---|---|
| A1. Lemmas not ported to weights per move: confirmed; the versions with a minimum or maximum need weights that are not negative, on forms with `DrawOnly` | hypothesis stated | 2.6, 11.2 |
| A2. The terminal hazard: the identity confirmed; the sentence on forms needs hypotheses | the identity law by law and move by move; a hazard form exactly if the survival factorises, `DrawOnly` sufficient and not necessary, with the counterexample; the condition on the new state where the landing carries the survival; `hazard_piece` with the two denominators not 0 | 2.9 |
| A3. A summary with the law on the coarse move: confirmed | marked as checked | 2.10 |
| A4, D1. The default at prefixes of mass 0: confirmed under hypotheses; the interpreted product is still not `Uncorrelated` at every tuple | hypotheses stated; `UncorrelatedAtDraws`, with `Uncorrelated.atDraws` proved | 3.3, 3.5 |
| A5. The belief as a chance move put in front: ambiguous | removed as a construction, with the reason; the mean over the belief only for quantities that are linear in the law of the start state | 7.3 |
| A6. Two levels: the coarse value of L at the exits suffices only for ρ = 1 | stated; the boundary datum for other ρ; open where ρ is no whole number | `model-families.md` 3.5; 11.2 |
| A7, B1. Where the duration of an event sits: equal values only under three conditions | the three conditions, each with its counterexample; `DrawOnly` is weaker than the first for several sub-moves; `ofDraw` is for one move per event | 2.5, 11.1 |
| B2, B3. The weight per move and the formulas of Section 2: confirmed | marked as checked | 2.2 to 2.7 |
| B4. `WaitLaw.length` needs ω ≠ 0 | said | 2.7, 11.2 |
| B5, D4. `SameDiscount` needs equal time units | said; `SameDiscountTied` and `SameDiscountReal` for two units | 2.8 |
| C1, C5. The two routes agree; the consistent case: confirmed | marked as checked | 9.2; `model-families.md` 6 |
| C2. What is collected inside a step must not be scaled by the weight | c* is a datum of its own in the replacement | 7.2 |
| C3. The factor form fails where the coarse model gives the probability 0: the exact condition | stated: the two agree exactly if Σ K*(x′)·V(x′) over the x′ outside the support is 0 | 7.2; `model-families.md` 6 |
| C4. The factor can exceed 1; then `UnitWeight` and the landing bound fail | a replaced step is a sub-probability from the mass of K* (`replStep_isSubProb`, proved); the landing bound needs the kernels below the bound (`StepsBelow`) | 7.2 |
| D2. The direction of the merge inequality for ζ ≤ 0 | corrected: reversed only for 0 < ζ < 1; equal at ζ = 0; for ζ < 0 as for ζ > 1 | 5.5 |
| D3. The integral needs ζ > 0, not ζ ≠ 0 | corrected | 5.4 |
| E1. Equations (1) to (5) agree with the plan: confirmed | unchanged | 6.6 |
| E2. The objects of (4) need both factors | `TPObject` and `LPObject` take two records `Discount` | 8.1 |
| E3. ℋ inside (4) read two ways; ρ with two meanings | the list is fixed at the state of evaluation, as a choice; the second profile is π′ | 6.6, 8.1, 11.1 |
| F1. Coarser cells merge goals only if the fine cells are disjoint and exhaust the coarse cell | hypothesis added, with the example | 5.5 |
| F2. "Acts on every discounted quantity" | replaced by the precise claim | 2.9 |
| F3. Brackets: monotone only for values that are not negative and positive exponents | said | 7.2, 11.2 |

### 13.3 Rulings 23 to 25, and one decision

| Ruling or decision | Where it is taken up |
|---|---|
| 23, a metric stays a function of the state; the belief about the present state is an input of an evaluation (in Version 2.2: a separate item of the modeller's state; "input" is the note's wording); two named properties | Sections 0, 7.1, 7.3 |
| 24, no rule for ambiguity is fixed and the list of rules is open; where a finer model starts belongs to the link | Sections 7.3, 7.4, 9.1 |
| 25, every model of every modeller has its own weight on states; p₀ is stored with the goal set; ruling 9 is read with it | Sections 0, 1.4, 4.1, 5.2 |
| The input at a skipped step is a replacement and not a factor (a technical decision of the main session) | Sections 7.2, 9.2, 11.1 (item 17); `model-families.md` 6 |

### 13.4 Other changes

- The tie of two discount factors in a generic field: γ₁^a = γ₂^b whenever a·u₁ = b·u₂, for
  whole numbers a and b (Section 2.7). Over the real numbers it follows from γᵢ = e^(−ω uᵢ).
- `model-families.md` has two new sections: two models neither of which contains the other
  (Section 7), and "consistent" and "contained" datum by datum (Section 8).
- New in the scratch files: `V21Sync` and `V21More`; in `V2Objects` the statement that the
  capability with no inputs is the capability of Section 6.4 (`capabilityWith_none`).
- The scripts of this version are in private storage, folder `v2-scripts/`: `others_marginal.py`
  (Sections 3.3, 6.3, 8.2), `repl_input.py` (Section 7.2), `overlap.py` and `refine_pair.py`
  (Section 9.2).

## 14. What changed since Version 2.1

Version 2.1 is commit `4abc979`. One independent check of it, of what changed since Version 2,
reported; the main session took its findings up as the decisions G1 to G8. Rulings 26 to 31
came after Version 2.1. "Departed" means that Version 2.2 does something other than what the
decision asked, or leaves it open; the reason is given.

### 14.1 The check of Version 2.1

| Decision | What Version 2.2 does | Section |
|---|---|---|
| G1. One reading of the replacement formula, printed once; the splice convention for waypoint flags; tested exactly | the formula with B, the value below the target, printed once, and every other mention refers to it: the pair replaces the coarse landing law and the weight for the duration, and keeps the coarse move's arrival terms; the convention (exit moves carry the coarse draw's flag; what the fine model collects is in c*) with the counterexample; exact test on 1000 random pairs; the defining equation `linValueRepl_eq` proved; with ruling 30 the replacement is a candidate, and the common types carry no shape for it | 7.2, 9.2, 8.8; `model-families.md` 6 |
| G2. The paper's setting needs "uncorrelated" as well; quantify over aims in the carrier and over states that are not terminal | `PaperSetting` = `UncorrelatedAtDraws` and `OthersIgnoreAim` for every relevant human, with the example "alike" against "unlike"; the "others" properties of both layers quantified so | 6.3, 8.2, 8.6 |
| G3. The landing bound with data: a bound on the steps that end an event and mass at most 1 on the others | `LandsBelow`, replacing `StepsBelow`, with the two examples (not necessary, not sufficient); a sequence goal reads only K*. Departed: "the landing bound implies capability at most volume" with data stays **[one route]** | 7.2 |
| G4. Well-posedness of two overlapping models | the powers of the hand-over matrix tend to 0; "every cycle loses weight" is withdrawn, with the counterexample | 9.2; `model-families.md` 7.3 |
| G5. The belief: L(b), the separate item, the wording | L(b) = −log₂ E_{s ∼ b} 2^(−L(s)); L removed from the quantities without a value at b; the belief is a separate item of the modeller's state; "input of an evaluation" is marked as the note's wording; Sections 1.2, 7.1, 7.3, 10, 12 and 13 agree | 1.2, 7.1, 7.3 |
| G6. The list of humans inside (4): the metric's choice; its source | superseded by ruling 28: no object takes a list, and the candidates (A), (B) and (C) are named. The reading "count only the humans alive now" came from a background remark of the user, not from ruling 12, as Version 2.1 said; the sentence is gone from this note. Version 2.2 left it in `model-families.md` (Section 3.4) and removed the argument of ruling 12; Version 2.3 corrects both (Section 15) | 6.6, 8.1, 11.1 |
| G7. The merge inequality for ζ < 0 needs C_i > 0 | said, with the example | 5.5 |
| G8. Consistency of the text and the scratch files | `Inputs` and its readers are gone from the scratch files and the note; declarations without a reader are listed in the header; each object printed once and the stale sentence dropped; the reference to Section 9.2 fixed; the table headers of Section 12 say "now"; "players other than h" says whom it includes; item 10 of Section 11.1 in plain words; the Round domain has its weight, with the counting measure as default (ruling 25); the scratch files compiled again in the order of their imports | header, 7.2, 8.1, 8.2, 11.1, 12 |

### 14.2 Rulings 26 to 31

| Ruling | Where it is taken up |
|---|---|
| 26, no law between π_H(g_h) and π⁰_H; statements name what they assume | Sections 6.3, 8.6, 11.3 |
| 27, discount rates only in metrics; one rate for the robot and one for all humans in the paper's candidate; flexible per human and state otherwise | Sections 1.2, 2.1, 2.7, 6.6, 7.1, 8.1, 9.3, 11.1 (item 10) |
| 28, who is counted is part of each candidate; the paper's candidate on a constant population; candidates (A), (B), (C) | Sections 6.6, 7.1, 8.1, 8.6, 11.1 (items 14, 18), 11.3 |
| 29, a truncation axiom, and whether it forces ρ = 1 | Section 8.7: the axiom, and the theorem that it holds exactly for ρ ∈ {0, 1} or γ_r = 0, proved on paper and checked |
| 30, the form of numbers at blind spots emerges from axioms; candidates and proposed axioms only | Sections 7.2, 8.1 (`GACObjectAt`), 8.7 (the refinement axiom and what it forces), 8.8, 11.1 (item 17) |
| 31, continuation values are the metric's own quantities at the boundary in the full model; a short summary for the user | Section 8.7; `model-design-summary.md` |

### 14.3 Other changes

- Section 8.8 lists where the note fixes how a metric behaves, and of what kind each place is.
- Item 16 of Section 11.1 explains the own sub-move in the information state as bookkeeping
  (the user's question 3), and names one joint draw per round as the open alternative.
- Section 11.3 has three new questions; the three of Version 2.1 are answered or explained.
- The example recorded with ruling 29 (a sum of 2 against sums of 0 and 4) is not realisable by
  a model, since the sum in (4) contains its first term, which is positive; the smallest pair of
  models is given in Section 8.7.
- In the scratch files: the discount rule and the objects without a list, and `GACObjectAt`
  (`V2Objects`); the weight of a model of the Round domain (`V2Sync`); the defining equation of
  the replacement, its values with no data, `LandsBelow`, `seqCapRepl`, `capabilityRepl` and
  `PaperSetting` (`V21More`).
- New scripts in private storage, folder `v2-scripts/`: `truncation_rho.py` (Section 8.7) and
  `splice_flags.py` (Section 7.2).

## 15. What changed since Version 2.2

Version 2.2 is commit `0e0a208`. One independent check of it and of the summary reported; the
main session took its findings up as the decisions K1 to K10. No ruling came after Version 2.2.
"Departed" means, as in Section 14, that Version 2.3 does something other than what the
decision asked, or leaves it open; the reason is given. No decision is departed from.

### 15.1 The check of Version 2.2

| Decision | What Version 2.3 does | Section |
|---|---|---|
| K1. Across a boundary, (1) reads B, the value below the target, not C; correct 7.2, 8.7 and the summary; the Round domain is unaffected; B is one of the metric's own quantities (ruling 31 (a)) | B is in the continuation datum D; 7.2 says that the formula reads hit + (1 − hit) · B at arrival, that `boundary` is B, gives the counterexample, and says why the Round domain needs only C; the theorem of 8.7 claims (1) to (5) on the Round domain and the general (1) on every domain with B; the splice check names the case of an entry state in the target, which the check of Version 2.2 covered; the summary with K10 | 7.2, 8.7 |
| K2. The data at blind spots are per human and goal; make the type of `GACObjectAt` say so, compile, correct the stated case | `GACObjectAt` takes an argument of type S.M → Γ → D S X; the replacement candidate takes `StepInputs` for each human and goal, with the example of two goals at one exit; compiled again with the files that import it | 7.2, 8.1, 11.1 (item 8) |
| K3. `model-families.md` still read the list of humans at the state of evaluation (ruling 12, "third answer"); replace by ruling 28 | the sentence is replaced: which humans are summed at which state is the rule of each candidate, (A), (B) or (C); Section 14.1 says where Version 2.2 left it | 14.1; `model-families.md` 3.4 |
| K4. Ruling 20 (ii) stands: a rate per unit of real time, the same rate rule in all models of one modeller; ruling 27 adds dependence on the human and the state; only the coarse-against-fine reading of a state-dependent rate is a later requirement | said so, with the user's words of ruling 20 (ii), in 2.1, 2.7, 6.6, 7.1, 8.1, 9.3 and 11.2, in the table of 1.2 and in 8.8; `model-families.md` 3.6 likewise; the summary with K10 | 1.2, 2.1, 2.7, 6.6, 7.1, 8.1, 8.8, 9.3, 11.2; `model-families.md` 3.6 |
| K5. Restore ruling 12: the relevant humans are a field and an argument of the aggregating metrics; the candidates' rules (A), (B), (C) act within it; mark the combination as a reading | PP, TP and LP take an argument of type X → List S.M, by default `relevant`, and their Round-domain versions one list; (A), (B) and (C) are stated within the argument; the combination is marked as a reading in 6.6, 8.1, 11.1 and 11.2; compiled; the summary with K10 | 1.2, 6.6, 7.1, 8.1, 8.6, 11.1 (item 14), 11.2 (item 7), 12.2 |
| K6. The summary's "(1) to (3) and (5) satisfy both axioms" is wrong with π_r from (5); use the check's wording; check the long note | the summary takes the check's wording (with K10); 8.7 now says the same explicitly, with the check's example (π_r(r)(b) = 64/65 against 188/191), and item 2 of the theorem names π_r and what reads it | 8.7 |
| K7. Restrict `UncorrelatedAtDraws` as `OthersIgnoreAim` is restricted; compile; restate `PaperSetting` | `HumanModel.UncorrelatedAtDraws` takes the goal family and asks only the joint law and the laws under the aims of goals in the carrier of relevant humans; draws exist only at states that are not terminal; `PaperSetting` restated with it; a record uncorrelated at every tuple is uncorrelated at the draws, proved; compiled | 3.5, 6.3, 8.2 |
| K8. Complete the table of 8.8; cite ruling 20 (ii) in the 2.7 row; reconcile item 7 of 11.1 with 8.8 | rows added for 2.8 (`SameDiscount`), 2.11 and 8.1 (the Round-domain objects with their factors fixed), 5.4 (the count kernel with K = 0 where Ψ({x′}) = 0), 8.6 ((C1) without its averaging clause, the other axioms as printed; ruling 22 (i)), 9.2 item 3 (the joined system, hand-overs as instant moves that are no waypoints) and `model-families.md` 3.4; the 2.7 row cites ruling 20 (ii); item 7 of 11.1 calls the boundary values by state and cells passed data of the replacement candidate | 8.8, 11.1 (item 7) |
| K9. Minor points: question 1 of 11.3; ηρ > 0 for (B); the commit of Version 2.1; what the [checked] claim for ρ = 1 covers; supp K* ⊆ supp P; refinement as uniqueness of the joined system | question 1 asks only whether to accept ρ = 1; the table of 6.6 and question 2 say "for ηρ > 0"; `4abc979` in the header and in Section 14; the script's claim names trees, one human and no choice of the robot, and the check's own run, which covers π_r from (5), is cited; the factor form needs inclusion of the supports (7.2, 11.1); the proof of 8.7 argues by the unique solution of the joined system, well founded by the rank of M | header, 6.6, 7.2, 8.7, 11.1 (item 17), 11.3, 14 |
| K10. The summary: every text correction of the check; the missing rulings; at most four pages; one plain sentence each for "draw", "waypoint" and B; safe rendering | rewritten with all corrections of the check, rulings 16 (brackets), 20 (ii), 22 (i) and (ii) and 26, and the corrections of K1 and K4 to K7; 1989 words of prose, 2149 counted with the mathematics; `\lbrace 0,1\rbrace`, no `\,`, no asterisk and no underscore after a non-letter in inline maths, display maths in `$$` blocks on lines of their own, without blank lines inside | `model-design-summary.md` |

### 15.2 Other changes

- In the scratch files: `GACObjectAt` takes its data for each human and goal, and PP, TP and LP
  take the humans whose power counts (`V2Objects`); `HumanModel.UncorrelatedAtDraws` takes the
  goal family and is restricted, `PaperSetting` is restated, and a record uncorrelated at every
  tuple is shown uncorrelated at the draws (`V21More`). All seven files compile again in the
  order of their imports, without `sorry`; every snippet of this note stands in them or in the
  port, as the header says.
- The summary (`model-design-summary.md`) is rewritten for Version 2.3 (K10).
- On 6 December 2026 the summary was rewritten again from scratch, at the user's request, as an
  introduction for readers new to the project, without a page limit (ruling 31 (b), superseded
  as to length and audience), with the principles of ruling 32, and then corrected after two
  checks (a test by a reader who saw only the summary, and a check of conformance with this
  note and the rulings). The row K10 above describes the earlier version. From that check this
  note takes three corrections: item 2 of the theorem of 8.7 claims the failure for (5) only
  with β_r ≠ 0 and a model in which the robot has a choice (sharpened on 6 December 2026 after
  the checks of the whitepaper draft: the choice must lie before the models of (R), the further
  state must be the same in both models, and a quantity that reads π_r fails only on models in
  which it depends on the choice); and the
  readings of ruling 17 (Section 0) and of ruling 23 (Section 7.3 and the table of 8.8) are
  marked as readings.
- On 7 December 2026 Section 2.13 was added, which records ruling 34 on the laws of motion of
  continuous models, with one row of Section 10.2. It has not been checked independently.
- On 9 December 2026 Section 6.7 (orders of aggregation, ruling 36) and the four objects per
  human of Section 8.1 were added; the objects are compiled (`V3Orders`), the rest has not been
  checked independently.
- On 7 December 2026 Section 7.5 was added (ruling 35): how the aspiration-based decision rules
  of plan test case 2 fit this note, and why active inference needs nothing here yet. It has not
  been checked independently.
- On 10 December 2026 the time units were removed (ruling 38); the header lists the sections
  rewritten. New in substance: the factor function χ of a rate in the place of one factor per
  time unit; `expFactor`; `Discount.Fits` without a world model, and `Discount.ofRate`;
  `SameDiscount` over the real numbers; the remarks of Section 2.7 on what an example over the
  rational numbers can state exactly. Withdrawn: `WorldModel.unit`, `unitFactor`,
  `FactorFits`, `FactorsTied`, `Discount.Tied`, `SameDiscountTied`. The rewritten text has not
  been checked independently.
