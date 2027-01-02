# Families of models of partial scope: what a modeller holds, and what a metric on two models needs

Status: a working note of 4 December 2026, on paper only, revised with Versions 2.1 to 2.3 of
`model-design.md` and, in Sections 3.6, 4 and 8, for ruling 38 (no time units, 10 December
2026). Nothing in it is applied, and it contains no Lean. It works out rulings 11,
13 to 16, 24 and 25 of `what-belongs-where.md` far enough to test one claim of
`model-design.md` (its Section 9): that the single-level types of that specification do not
stand in the way of several models of partial scope. It does not design a hierarchy, which
stays the work of Stage 6 (plan Section 5.9, provisional under decision 14).

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

*25 December 2026 (plan task 6.1): Section 9 added, the design in Lean with its first theorems. It
corrects three statements of Sections 7.4, 7.6 and 8 (listed in Section 9.7). Second round, the same
day: Sections 9.9 to 9.11 (the count, the hierarchy of levels, the examples of Sections 3 and 6) and
a part of Section 9.3. Section 7.6 and three rows of the table in Section 8 are corrected in place;
the other older sections are kept as they were.*

What is tested, and how far:

- the user's own example of two levels (Section 3): derived by hand; the count of Section 3.3
  was checked against an enumeration;
- a fine model beneath one coarse step (Section 6): checked with exact arithmetic;
- two models neither of which contains the other (Section 7): checked with exact arithmetic;
- Section 8 defines the two named special cases of ruling 15, *consistent* and *contained*,
  for each datum of a model.

Notation: R the analyst's finest model, which is taken as reality; M₀, M₁ two models of one
modeller, of which M₀ is the coarser or wider and M₁ the finer or narrower (the same convention
as in `model-design.md`); in Section 7, where neither is the coarser, the two models are A and
B. Xᵢ the states of Mᵢ; Ψᵢ its weight on the states (the importance measure); Hᵢ the
modeller's record of the other players over Mᵢ (`model-design.md`, Section 6); ζ the exponent
of a power metric; p₀ the parameter of a precision-defined trajectory goal set; ω a discount
rate.

The modeller of the examples is a robot. The analyst holds a hierarchy of models too
(ruling 25), and what is said of a robot's family holds of the analyst's coarser models.

## 1. The picture, from the analyst's side (ruling 13)

Every model that a modeller holds is described by two independent things.

- **Its part of reality.** The situations from which it starts and the situations at which it
  stops, its *exits*. A part may be a region, a stretch of time, or what happens while the robot
  does a certain thing.
- **Its coarseness.** Which real states it lumps together, which agents it lumps into groups or
  leaves to chance, which small events it skips.

A model of partial scope is a summary of a part of reality. Two models overlap where their parts
intersect, and neither need contain the other. For the analyst this is an *interpretation map*
from the states of R to the states of the model (plan Section 5.10, "Interpretation maps"), which
ruling 11 makes partial: it is defined on the model's part only.

## 2. What a robot holds (rulings 9, 10, 15, 16, 23 to 25)

Reality is not available to the robot. It holds, as attributes of its state:

1. **Models.** Several world models Mᵢ, each an event game form with its importance measure Ψᵢ,
   and beside each one a record Hᵢ of the other players: which movers are the robot's own
   (ruling 17), the relevant humans, the goals of each human, the believed joint behaviour
   π_H(g_h) of all other players while a human h has the goal g_h (for a sequence of targets:
   while its next target is a given one, ruling 19), and the believed joint behaviour π⁰_H that
   is not conditioned on any goal (ruling 22).
2. **Links between its models.** Reality cannot serve as the link, so the robot holds links of
   its own.
   - *Names.* Agents and goals carry labels from one vocabulary, and each model gives a label
     its own meaning (plan Section 5.10, "A shared vocabulary"). "The same human" and "the same
     goal" in two models are the same label.
   - *A correspondence of states.* For two models that overlap: which state of the one and
     which state of the other can describe the same situation. In the nested case, in which the
     part of M₁ lies inside the part of M₀, the correspondence contains an *exit map* φ that
     sends each exit of M₁ to the state of M₀ at which the coarse description takes over (the
     nested-model drafts, register lit-namdp).
   - *Hand-overs.* Where the description passes from one model to another, and with which law
     of the other model's states: the *entry law* of a finer model beneath a coarse state or
     beneath a coarse action, and the law at an exit. The entry law belongs to the link and to
     neither model (ruling 24). One type covers these cases (`Link`, `model-design.md`,
     Section 9.1).
3. **For each metric that it uses** (ruling 10): the metric's parameters, and the *numbers at
   blind spots* of each model (ruling 16): the values beyond exits, inside skipped steps and
   inside players that stand for several people, computed from a finer model where the robot has
   one and estimated otherwise, possibly as a bracket. Their form is part of each candidate
   metric (ruling 30); where they are computed from a fuller model, they are the metric's own
   quantities at the boundary states of that model (ruling 31; `model-design.md`, Section 8.7).
4. **Where it is.** For each model a belief about the present state (ruling 23;
   `model-design.md`, Section 7.3).

None of these is constrained by the others in the types (ruling 15). Two descriptions of one
part may disagree. The two named special cases, *consistent* and *contained*, are defined for
each datum in Section 8.

## 3. The worked example: a wide coarse model and a fine short-term model

The user's example (ruling 10): M₀ is long-term and wide; M₁ is short-term and "restricted to
what can happen until the next high-level state change". So:

- the robot is at the state x* of M₀ and at the state y* of M₁;
- the states of M₁ are interior states and exits; an exit is a terminal state of M₁, reached
  when the state of M₀ changes; φ sends the exit e to the new coarse state φ(e);
- while the play of M₁ is at an interior state, the state of M₀ is x*.

A metric "takes both levels into account in some way". The natural way, and the one of the
nested-model drafts: inside its part M₁ is used, and from an exit on M₀ is used. Each quantity
below is then **the single-level formula on M₁ with boundary values taken from M₀ through φ**.

### 3.1 The capability for a goal of the coarse model

Let g be a goal label of the human h whose meaning in M₀ is a set T₀ of coarse states, and let
C₀(x) be the capability for g that the single-level formula gives in M₀ at the state x (with
M₀'s own boundary values, which are inputs of the kind of Section 2, item 3). In M₁ no interior
state is in the target, since the coarse state does not change before an exit. The two-level
capability at a state y of M₁ is

  C(y) = E[ (discount up to the exit e) · C₀(φ(e)) ],

the expectation over the plays of M₁ from y under the robot's policy in M₁ and the joint policy
`H₁.cond h g`. This is the core's linear formula on M₁ with no contribution inside, the weights
of the metric's weight function on M₁, and the boundary values C₀ ∘ φ.

What it needs: (i) boundary values as an argument; (ii) a conditioned joint policy in H₁ for a
goal label whose target is not a set of states of M₁; (iii) the exit map.

### 3.2 The capability for a goal of the fine model

A goal label g′ whose meaning in M₁ is a set T₁ of states of M₁ is treated in M₁ alone. What
its capability is at an exit that is not in T₁ (0, if the goal is missed for good when the
stretch ends; or a value from M₀, if the robot regards g′ as a part of a coarse goal) is for
the metric to say. Either way it is a boundary value.

### 3.3 The count of trajectory goals

In a model Mᵢ the count of the human h is defined by its kernel (`model-design.md`, Section
5.4): Kᵢ(x, x′) = μᵢ([x′])^(1−ζ) · qᵢ(x′ | x)^ζ with the volume μᵢ([x′]) = Ψᵢ({x′})/p₀ and with qᵢ
the discounted law of the next waypoint when h aims at x′; and Vᵢ = 1 + Kᵢ Vᵢ. The two-level
count at a state y of M₁ is

  V(y) = 1 + Σ_{y′} K₁(y, y′) · V(y′)  at interior states,   V(e) = V₀(φ(e))  at exits.

It is the count of M₁ with the boundary values V₀ ∘ φ. Checked against an enumeration of the
sequences described next (120 random pairs of models, ζ = 2, exact arithmetic; the mathematics
review of Version 2, item A6). The boundary values serve because φ is a map; for a hand-over with
a spread law see Section 7.6.

- *What it counts.* Sequences that consist of fine targets inside the stretch, the last of
  which is an exit e, followed by a sequence of coarse targets from φ(e) on. The volume of such
  a sequence is the product of the volumes of its parts, and so is its capability under the
  assumption "one target at a time" (`model-design.md`, Section 5.3). A sequence that ends
  inside the stretch is counted by the summand 1.
- *No target is counted twice.* The exit e is a target of M₁, with the volume Ψ₁({e})/p₀;
  V₀(φ(e)) counts what follows after φ(e) and not the arrival there.
- *Compared with M₀ alone.* V₀(x*) = 1 + Σ_{x′} K₀(x*, x′) · V₀(x′). The two-level count
  replaces the first coarse step by the fine description of it. The two numbers differ in
  general; when they agree is the content of the conditions of the trajectory-power note
  (unresolvability, strong lumpability; plan Section 5.9), which become named properties of the
  pair (M₀, M₁) and are not required.
- p₀ must be the same in both goal sets for the product of volumes to make sense. This is a
  property of consistency as well.

What it needs: (i) and (iii) as before; (iv) believed joint behaviour in H₁ while the next
target of h is c, `H₁.cond h c`, also where the target c is an exit.

### 3.4 Aggregating over humans

Humans are identified by their labels. Let N₁ be the humans relevant in M₁ at y*, and N₀ those
relevant in M₀ at x*.

- For h in N₁ the individual power is computed on both levels, as in 3.1 to 3.3.
- For h in N₀ and not in N₁, a human outside the part of M₁, it is the value of M₀ at x*. It
  does not change while the play is inside M₁, because the coarse state does not change.
- A player of M₀ that stands for several people contributes through inputs at blind spots
  (ruling 16), unless its members are in N₁.
- The humans whose power counts are an argument of the metrics that aggregate over humans, by
  default the relevant humans (ruling 12). Which of them are summed at which state is the rule
  of each candidate metric, within that argument (ruling 28; `model-design.md`, Section 6.6;
  the combination is a reading): (A) every human, alive or not; (B) the humans alive at the
  state where the sum is taken; (C) the humans alive at the state of evaluation, for the whole
  sum. The paper's candidate is defined only on models with a constant
  population, where the three agree.

What it needs: (v) labels for the movers of each model in one vocabulary, so that no human is
counted twice; (vi) inputs for groups.

### 3.5 Long-term power

The recursion of long-term power on M₁, with boundary values from M₀ at the exits. The
aggregate power that it sums at a later interior state y′ is that of 3.4 at y′.

**Which boundary values.** Long-term power is L = −log₂ E S^ρ, where S is the discounted sum of
the terms 2^(−η P) along the path (equation (4) of `model-design.md`, Section 6.6).

- For ρ = 1 the mean E S is linear, and the value L₀ ∘ φ of M₀ at the exits is a sufficient
  boundary value.
- For ρ ≠ 1 it is not: E (a + γ S′)^ρ is no function of E S′^ρ. Example with ρ = 2 and
  a = γ = 1: the tail "S′ = 2 for sure" and the tail "S′ = 0 with the probability 3/4 and 4
  with the probability 1/4" both have E S′² = 4, and so the same L₀; yet E (1 + S′)² is 9 for
  the first and 7 for the second (the mathematics review of Version 2, item A6). The example
  shows the arithmetic; no model realises a tail sum 0, since the sum contains its own first
  term, which is positive. `model-design.md`, Section 8.7, has the smallest pair of models that
  realises the effect, and the theorem: the metric's own value at the cut suffices exactly for
  ρ ∈ {0, 1}, or γ_r = 0.
- What the boundary datum must then be: the law of the discounted tail sum S at the coarse
  state. For a whole number ρ ≥ 1 its moments E S^k for k = 1, …, ρ suffice, because
  (a + γ S′)^ρ expands into them, and each moment has a linear recursion of its own. For other
  ρ no finite datum is known to this note. It is open (`model-design.md`, Sections 8.7 and
  11.2).

### 3.6 Time

Real time is common to all models and is measured on one scale; no model has a time unit
(rulings 20 and 38). A duration is a real number that is not negative, and a stretch of time
has the same duration in every model that describes it. Discount rates are the metric's (ruling
27). A rate is per unit of time, and the metric's rate rule is the same in both models: "a
metric is not free to discount differently in different models of one robot" (ruling 20 (ii)).
Ruling 27 lets the rule depend on the human and on the state; how a rate that depends on the
state, read at a coarse state, relates to the rates at the finer states that it summarises is a
consistency requirement for later (`model-design.md`, Section 2.1). For a rate ω the factor of
a duration d is e^(−ωd) in both models, which is not a separate choice. In a generic field the
metric gives, beside the rate, its factor function χ, where χ(d) stands for e^(−ωd); it is the
same function in both models (the same note, Section 2.7). Boundary values need no conversion:
they are values at a moment.

What it needs: (vii) the discount in each model. It is there: the weight of every move is
computed from the model's duration laws, the rate and the factor function (`model-design.md`,
Sections 2.6 and 2.7).

### 3.7 Policies

- The robot's policy is an argument for each model: its policy in M₁, and for the values of M₀
  a policy model in M₀ (decision 13).
- The humans' behaviour is read from H₁ inside the part and from H₀ beyond it.

## 4. What the example needs, and where it comes from

| Need | Where it comes from | In `model-design.md` |
|---|---|---|
| (i) boundary values as an argument of every linear formula | the core's argument `cont` | there today; kept (Section 7.2) |
| (ii) a conditioned joint policy for a goal label without a target in the model | `HumanModel.cond` is a function on all labels; the meaning can be a set of states that is empty | expressible; the law `cond_isPolicy` speaks only of the goals in the carrier of the goal set, so such a label must be in the carrier, with a volume, or the law must speak of more labels |
| (iii) the exit map | a link: a hand-over at each exit of M₁, a point mass on a state of M₀ | outside the single-level types; the type `Link` shows the shape (Section 9.1); Stage 6 |
| (iv) believed behaviour while the next target is c, exits included | `HumanModel.cond h c`, for the aim label c | there (Sections 5.3 and 6.1) |
| (v) the same human in two models | labels: a map from the movers of each model into one vocabulary | outside the single-level types; `relevant` lists movers of its own model |
| (vi) inputs for players that stand for several people | arguments of the aggregating formula | not in the twelve abstract objects, which are objects of models without exits and without groups (Sections 7.2 and 8.1); with the hierarchy |
| (vii) the discount in each model | the factor e^(−ωd) of a duration d, from the metric's ω; the same in all models, which have no time unit (ruling 38) | there (Section 2.7); in a generic field the factor function χ beside the rate |

**Result.** On this example no single-level type of the specification has to change. What the
example needs beyond them are links between models and inputs of formulas, and both live
outside the single-level types.

**Limits of the result.** It is one example: two models, nested, one robot, exits that coincide
with the changes of the coarse state. Row (ii) shows a point to settle when goal sets of two
models are related: over which goals a two-level power metric integrates. For trajectory goals
the answer is canonical (the sequences of 3.3). For listed goals it is not: adding the goals of
M₁ to those of M₀ counts a fine goal and the coarse goal that contains it twice.

## 5. Not covered

- More than two models in one metric; sequence goals across models.
- The robot's choice between coarse actions when each has its own fine model beneath it (the
  nested-model drafts): it compares values across several fine models. Section 6 treats one
  pair of a coarse state and a coarse action, under a given policy.
- Updating: the family is a value in the robot's state and changes along a trajectory of the
  analyst's model (ruling 11); how a robot decides where to refine is the subject of the
  nested-model drafts.
- Exactness: when a two-level value equals the value in a single finer model (requirement R2).
- Other robots in a robot's model are modelled as humans are (ruling 17): their behaviour is
  believed, and whether an agent counts as a human is read from the state. No example with a
  second robot is worked here.
- The analyst's side: how far a robot's family is from reality (interpretation maps that
  commute or fail to commute with the dynamics; plan Section 5.10).

## 6. A fine model beneath one coarse step

**The setting.** A coarse action is a partial strategy that runs for a while (ruling 18). At the
coarse state x*, while the robot carries out the coarse action a*, a fine model M₁ describes
what happens. It starts from an *entry law* ε on its states and stops at its exits; φ sends each
exit to the coarse state at which the coarse description takes over. Every other step of M₀
stays as it is.

**The summary of the fine model.** Take a quantity of a metric that is linear: its value at a
state is a contribution plus a weighted mean of what the metric reads on arrival at the next
states. For such a quantity the fine model acts on the coarse values as an affine map,

  value of the step (x*, a*) = c* + Σ_{x′} K*(x′) · (what the metric reads on arrival at x′),

- c* = Σ_y ε(y) · C(y), where C is the quantity in M₁ with the boundary values 0: what the
  metric collects inside the step;
- K*(x′) = Σ_y ε(y) · Σ_{e : φ(e) = x′} Q(y, e), where Q(y, e) is the quantity in M₁ with no
  contribution inside, the boundary value 1 at the exit e and 0 at the other exits: the
  discounted weight with which the step ends in x′.

Both depend on the metric's parameters and on the policies, so the metric computes them; they
are no data of a model (ruling 16). How a metric takes such numbers is part of each candidate
metric (ruling 30); the pair (c*, K*) is the data of the *replacement candidate*. The affine
form holds for quantities that are linear in the boundary values; for the candidate metric with
ρ ≠ 1 it does not (`model-design.md`, Section 8.7).

**Two routes.**

- *A, the replacement at the coarse step.* M₀ is evaluated as it is, except at the step
  (x*, a*). There c* and K* stand in place of the model's own landing law and of the weight for
  the duration of the step; the coarse move's own arrival terms stay. The formula, in the one
  reading used everywhere, is that of `model-design.md`, Section 7.2: with B the value below the
  target and hit read with the waypoint flag of the coarse draw,
  B(x) = [x terminal] · boundary(x) + E ( c* + Σ_{x′} K*(x′) · (hit + (1 − hit) · B(x′)) ),
  and C(x) = 1 in the target, B(x) elsewhere. Of the core it needs, per step, a constant that is
  not scaled by any weight and a finite measure on the landing states. K* may give weight to
  coarse states to which the landing law of M₀ gives none.
- *B, one spliced model.* The step (x*, a*) of M₀ is replaced by M₁: under a* the play enters
  M₁ by ε at once, by a move that is no waypoint move, and each exit e is identified with φ(e).
  The single-level formula is applied to this one model. This needs an operation on models (the
  sum of the two types of states, one signature for both, the waypoint flags of the spliced form,
  the policies and records of both). It is not designed; Stage 6.
- *The splice convention for waypoint flags.* A fine move into an exit carries the waypoint flag
  of the coarse draw, for the coarse target. What M₁ collects inside the step, with its own
  flags and its own counterpart of the target, is in c*. Example: the coarse draw is a waypoint
  draw and lands for sure at p, in the target, terminal, with the boundary value 0; M₁ reaches
  its exit e with φ(e) = p by a move that is no waypoint move. Route A gives 1; a splice in
  which the exit move kept the fine flag would give 0.

**The check.** The two routes give the same values. The reason is that the recursion is linear
in its boundary values. Checked with exact rational arithmetic on 700 random pairs of models
(models without cycles, 4 to 6 coarse states, 3 to 5 fine states of which two are exits, a
random weight and contribution for each move): the routes agree in all 700. In 389 of them M₁
can end at a coarse state to which M₀ gives the probability 0. For the capability with explicit
waypoint flags, on 1000 random pairs: route A equals the splice with the convention above in
all 1000; a splice with the fine flag at the exits differs from it in 418. The scripts
(`repl_input.py`, `splice_flags.py`) are in private storage.

**The factor candidate**, which Version 2 of this note had as the form of route A: the weight
K*(x′) / P₀(x′ | x*, a*) on M₀'s own landing law, with the contribution c* beside it.

- It is the replacement exactly if the mass of K* outside the support of P₀ counts for
  nothing: the sum of K*(x′) times what the metric reads at x′, over the x′ with P₀(x′) = 0,
  is 0. Of the 389 pairs above it differs from route B in 336 and agrees in 53, which are the
  pairs with that sum 0. Smallest example: P₀ gives p the probability 1; M₁ ends at p and at
  q with the weight 1/2 each. Route B gives V(p)/2 + V(q)/2, the factor form V(p)/2.
  (the mathematics review of Version 2, item C3, with its own scripts: 312 of 356 differ, 44 agree.)
- Its weight is no probability weight: it exceeds 1 wherever K*(x′) > P₀(x′). Example:
  P₀ = {p: 1/4, q: 3/4} and M₁ ends at p for sure: the weights are 4 and 0. The step is still
  a sub-probability, since Σ P₀ · w = Σ K* ≤ 1 (the same review, item C4: 283 of 600 pairs).
- The contribution c* must not be multiplied by the weight. Example: the goal is attained
  inside the step for sure, c* = 1 and K* = 0; the value of the step is 1 (the same review,
  item C2).

Ruling 15 lets M₀ and M₁ disagree, so the support condition is not granted. Of the two
candidates, the replacement is the more general, and the factor candidate a way of computing it
where the condition holds; neither is fixed by the framework (ruling 30).

**The consistent case.** Suppose that the landing law of M₀ at (x*, a*) is the image under φ of
the law of the exits of M₁ from ε, that the duration law of each move to x′ has the discount of
the fine duration given the landing at x′, and that the quantity collects nothing inside the step
and does not stop there (a capability for a goal of M₀, Section 3.1). Then c* = 0 and K*(x′) is
P₀(x′ | x*, a*) times the model's own weight: the input of route A is the model's own step and
changes nothing. Checked on 296 random pairs, exact (the mathematics review of Version 2, item
C5).

**Not covered.** Quantities that are not linear in the capability (a count with ζ ≠ 1): how the
waypoints of M₁ count for a sequence goal of M₀ is not examined; Section 7.6 has one statement
on the entry law. Behaviour: the policies inside the step are those of M₁ and its record H₁;
how they relate to the believed behaviour at x* in H₀ is no constraint in the types
(ruling 15); the consistent case is defined in Section 8.

## 7. Two models neither of which contains the other (rulings 13, 14, 15)

### 7.1 The setting

Two models A and B of one modeller describe two parts of reality that overlap, and neither
part contains the other. Examples: A describes the kitchen and the hall, B the hall and the
street. Or in time: A describes what happens until the visitor has left, B what happens from
the moment the visitor enters the hall.

- Each model has interior states and exits, the terminal states at which its description
  ends.
- **The link** between them (Section 2, item 2) holds two things.
  - The *correspondence*: which state x of A and which state y of B can describe the same
    situation. These pairs are the overlap.
  - The *hand-overs*: at some exits e of A a law ε_e on the states of B, "at e the description
    passes to B, which is entered with the law ε_e"; and the same from B to A. A hand-over law
    is a point mass where the exit corresponds to one state of the other model, and a spread
    law where the other model is finer there.
- An exit without a hand-over is an exit of the family: the value there is an input
  (ruling 16).
- That a hand-over law gives weight only to states that correspond to the exit is a named
  property of a link, and no law.

### 7.2 The joined system for a linear quantity

A linear quantity in one model satisfies V(x) = c(x) + Σ_{x′} K(x, x′) · V(x′) at the interior
states, with the boundary values at the exits. Here c(x) is what one move from x contributes in
the mean, and K is the kernel with the metric's weights. For a capability of a goal, c(x) is
the weighted probability of a waypoint move into the target and K the weighted kernel of the
other moves.

Over the two models the quantity is the solution of one system on the states of both:

```text
V_A(x) = c_A(x) + Σ_{x′} K_A(x, x′) · V_A(x′)      x an interior state of A
V_A(e) = Σ_y ε_e(y) · V_B(y)                       e an exit of A with a hand-over
V_A(e) = the input at e                            e any other exit of A
```

and the same three lines with A and B exchanged.

- This is the single-level formula on the disjoint union of the two sets of states, in which
  a hand-over is an instant chance move that is not a waypoint: nothing happens in reality
  when the description changes. So the single-level formula needs nothing new. What is needed
  is the joined model as an operation on models, as in route B of Section 6.
- **The route by inputs.** Each model is summarised as in Section 6: its values are an affine
  function of the values at its exits, V_A(x) = c*_A(x) + Σ_e Q_A(x, e) · V_A(e). With the
  hand-over equations this gives a small linear system on the values at the handed-over exits
  alone. Its solution is put into each model as boundary values, and each model is then
  evaluated by itself. So a metric can evaluate each model with the single-level formula and
  inputs at its exits (ruling 16); the inputs are computed from the other model.
- The two routes give the same values, by linear algebra (checked: Section 7.5).
- For a goal label, c and K are formed in each model with that model's meaning of the label
  and that model's record. Nothing asks the two meanings to fit on the overlap (ruling 15).

### 7.3 When the joined system is well posed

Inside one model the rank law makes every play finite. Across two models a play can pass from
A to B and back.

- **Finite play across the family.** There is a rank on the states of both models that falls
  with every move and every hand-over. Then the system is triangular and has exactly one
  solution. This holds, for instance, if the hand-overs go one way only.
- **Otherwise** the hand-overs can form a cycle. The system on the values v at the handed-over
  exits has the form v = d + W v, where W(e, e′) is the weight with which a play goes from
  the hand-over at e to the hand-over at e′. It has exactly one solution exactly if I − W is
  invertible. For W that is not negative, the solution is the sum over passages, Σ_n Wⁿ d,
  exactly if the powers Wⁿ tend to 0 (the spectral radius of W is below 1). This holds, for
  instance, if every row of W has a sum below 1, which discounting gives where every passage
  through a model takes time.
- *"Every cycle loses weight" is not enough*, read cycle by cycle, as Version 2.1 of this note
  had it. Two cycles from the hand-over e back to e, each of weight 1/2, each lose weight, but
  W(e, e) = 1/2 + 1/2 = 1 and I − W is singular.
- *Example.* One hand-over each way; a passage through A has the weight w_A and through B the
  weight w_B, and A collects 1 on each passage. The determinant is 1 − w_A · w_B. With the
  weights 1 and 1 there is no solution: the play goes round for ever. With 9/10 and 1 the
  solution is (10, 10), with 1/2 and 1/2 it is (4/3, 2/3).

Well-posedness is thus a named property of a family, not of one model.

### 7.4 When the two models disagree on the overlap

A situation of the overlap is described by a state x of A and a state y of B that correspond.
The joined system gives two numbers, V_A(x) and V_B(y), and the types do not relate them.

**What the result depends on.** On which model the evaluation is in at that situation, and on
where the hand-overs lie, since they decide which description is used for which stretch. The
metric's rule says both (ruling 15: a metric that reads two models says which one it uses
where).

**The condition under which it does not.** Take an equivalence relation on the states of both
models that contains the correspondence. Call it *compatible with the joined system* if
related states have

- equal contributions c (at exits of the family: equal inputs), and
- for every class of related states, equal weight K into that class,

where a handed-over exit e counts as a state with the contribution 0 and the kernel ε_e. Then,
if the joined system is well posed, related states have equal values. In particular
V_A(x) = V_B(y) for every corresponding pair, and the hand-overs can be moved along the
correspondence without changing any value.

*Reason.* The functions that are constant on the classes form a space that the joined kernel
maps into itself and that contains the contributions; the unique solution therefore lies in
it.

*Special case.* Both models are exact refinements of one common description Q of the union of
the two parts: each state of A and of B belongs to one state of Q, corresponding states belong
to the same one, and each model sends from a state the weight into every class that Q sends
from its class. The values are then those of Q. The analyst's reality serves as Q where both
models are consistent with it.

The condition speaks of the kernel of one quantity of one metric. It is the form that
*consistent* takes for two models side by side (Section 8).

### 7.5 The check

Exact rational arithmetic; the script (`overlap.py`) is in private storage.

- *Construction.* A common description on 8 classes of states, with 2 further classes outside
  both models that carry inputs; at most 9/10 of weight leaves a state in one move. A
  describes the classes 0 to 4 and B the classes 3 to 7, each with 1 to 3 states for each
  class and its own random split of the weights. The overlap is the classes 3 and 4. A
  hands over to B where it reaches a class 5 to 7, and B to A where it reaches a class 0 to
  2, each with a random law on the states of that class.
- *300 random families.* The joined system has exactly one solution in all. It gives the
  values of the common description in all. The route by inputs gives the same values in all.
  At all 2476 corresponding pairs of the overlap the two values agree.
- *Disagreement.* After a change of B's weights on the overlap, some common situation has
  two values in 300 of 300 families; in one of them 1135786126171/661915839896 (about 1.72)
  in A against 177/160 (about 1.11) in B.
- *Cycles.* The example of Section 7.3.
- *The count.* Section 7.6: 178 of 200 and 0 of 200.

### 7.6 The count across a hand-over

*Corrected on 25 December 2026: the older text had only the first of the two formulas below, and
said that it is the mixture of the counts "only if" ε is a point mass or ζ = 1. The statements
are proved in `Trial/Levels/FamilyCount.lean`, `FamilyCountGoals.lean` and `FamilyCountRead.lean`.*

The count (Section 3.3) is not linear in the probabilities when ζ ≠ 1: its kernel is
K(x, x′) = μ([x′])^(1−ζ) · q(x′ | x)^ζ. At an exit e of A that is handed over with the law ε, the
next target is a state y′ of B. It is reached through the hand-over, which is a chance move and no
waypoint. There are two ways to count, and the framework fixes neither:

```text
(i)   V(e) = 1 + Σ_{y′} μ_B([y′])^(1−ζ) · ( Σ_y ε(y) · q_B(y′ | y) )^ζ · V_B(y′)
(ii)  V(e) = Σ_y ε(y) · V_B(y)
```

The second is the formula of `hierarchy-metric.md`.

- *Compared.* For ζ ≥ 1 the first is at most the second, for 0 ≤ ζ ≤ 1 at least, and for ζ = 1
  they are equal. For ζ > 1 they are equal exactly if for every y′ of positive volume and count the
  probability q_B(y′ | y) is the same for all entry states y that ε charges
  (`EntryCount.inside_eq_mean_iff`). So they agree at a point mass, and also at a spread law whose
  entry states have equal rows. For all rows at once they agree exactly if ε is a point mass.
- *Example.* ζ = 2, ε = (1/2, 1/2), each entry state leads for sure to a target of its own, and
  all volumes and counts are 1: 3/2 in (i) and 2 in (ii).
- *What each expresses.* Both are sums over goals, and they differ in what a goal is. In (i) it is
  one sequence of targets for all entry states: it is fixed before the entry state is known, and
  its capability is the mean of its capabilities from the entry states. In (ii) it names the entry
  state and the sequence from there on: it is fixed after the entry state is known, and its volume
  and its capability are split in proportion to ε.
- *What does not differ:* whether the human sees the entry state before they act. In both they do,
  since q_B(· | y) belongs to the behaviour at y. A human who does not see it, and so has one
  action for all entry states, has a third count, which is at most (i) (`EntryCount.unseen`).
- Section 3.3 is right to use boundary values, because an exit map is a map; there the two ways
  agree. With a spread hand-over, or with the entry law of Section 6, only (ii) is a boundary value:
  it is computed from the counts at the entry states, and it is the count as a value of a family
  (Section 9.9). (i) needs more than these counts, namely the row of the kernel at e: the joined
  model, or an input that is computed from this row.
- The check of the older text compared (i) with (ii) for ζ = 2: with a spread law they differ in
  178 of 200 random examples, with a point mass in 0 of 200.

## 8. Consistent and contained, datum by datum (rulings 15, 23, 25)

The types put no constraint on two models of one modeller. Ruling 15 names two special cases.
This section says what they mean for each datum. The definitions are proposals of this note;
those with a Lean statement, in `model-design.md` or in the files of Section 9, are marked with its
name.

**The setting.** M₀ is the coarser model and M₁ the finer, on their common part. p maps the
states of M₁ on that part to the states of M₀ (the correspondence is its graph). Where M₁ lies
beneath a coarse step, ε is its entry law and φ its exit map (Section 6). The *summary* of a
datum of M₁ is what it becomes when the interior states are eliminated and p is applied.

**Consistent: the coarse datum is the summary of the fine one.**

| Datum | Consistent means | Lean statement |
|---|---|---|
| Landing laws | under corresponding behaviour, the law of the coarse landing state is the image under φ of the law of the exit of M₁ entered by ε: P₀(x′) = Σ_y ε(y) · P₁(the play from y ends in φ⁻¹(x′)) | at every real state `StepData.ConsistentWith.land` (Section 9.3); in the mean over ε `ModelFamily.ConsistentMean.landing` |
| Durations | the law of the waiting time of the coarse move to x′ has, at every rate, the weight of the summary: the mixture over the fine paths that end in φ⁻¹(x′) of the sequence of their waits (`model-design.md`, Section 2.10). It is asked for each option and each x′; for the waiting time of an option as a whole it does not suffice (Section 9.3) | `StepData.ConsistentWith.wait`; for two laws of waiting times `SameDiscount` (Section 2.8); the versions for two time units went with ruling 38 |
| The weight on the states | Ψ₀ on the common part is the image of Ψ₁ under p | `MergedAlong` |
| Goal sets | the coarse goals are merged from the fine ones along a map of labels: the carriers correspond and the volumes add up; and the target of a merged goal, pulled back along p, is the union of the targets of its parts | `GoalSet.IsMerge` for carriers and volumes; none for the targets |
| Relevant humans | at corresponding states the two lists carry the same labels, for the humans inside both parts; the members of a group player of M₀ are the relevant humans of M₁ that it stands for | none |
| Believed behaviour | for π⁰_H and for every aim label of every human: with corresponding own policies, the two closed models are consistent in their landing laws and durations. The coarse believed policy is then the summary of the fine one, each coarse action standing for a fine partial strategy (ruling 18) | `StepData.ConsistentWith.act`, for one pair of closed models, so one for each aim label |
| The belief about the present state | the belief in M₀ is the image under p of the belief in M₁ (ruling 23) | `MergedAlong` |

**Contained: the coarse datum is a set of possibilities, and the summary of the fine datum is
one of them.**

- For dynamics and behaviour the set is given by the moves of the ambiguity agent of M₀:
  *contained* means that some resolution of that ambiguity makes the pair consistent.
- For a number (a weight of a state, a volume, an input at a blind spot) the set is a bracket,
  a lower and an upper value: *contained* means that the summary lies between them.
- For the relevant humans and for the present state the set is a belief of M₀ that is spread
  over several states: *contained* means that the image of the fine datum has weight only
  where that belief has.
- Consistent is the case in which the set has one element.

**Two models side by side.** For two models neither of which contains the other, *consistent
for a quantity of a metric* is the condition of Section 7.4. A form that does not name a
metric: both models are consistent, in the sense of the table, with one common description of
the union of their parts.

**What these definitions are for.** They are named properties, hypotheses of later statements
and possible later requirements (ruling 25). No type asks them. Ruling 15 was given for the
descriptions of a part of reality and ruling 25 for the weights; that the same two cases apply
to the other rows is a reading of this note.

## 9. The design in Lean (plan task 6.1, 25 December 2026)

Files in `Trial/Levels/`: `Family.lean`, `FamilyStep.lean`, `FamilyPosed.lean`,
`FamilyCycle.lean`, `FamilyConsistent.lean`, `FamilyMean.lean`, `FamilyContained.lean`,
`FamilySide.lean` (first round); `FamilyData*.lean` (Section 9.3), `FamilyCount*.lean` (Sections
7.6 and 9.9), `FamilyCompound*.lean` (Section 9.10), `FamilyExamples*.lean` (Section 9.11) (second
round). What this section states is proved
there, unless it is marked `[by hand]` or `[open]`.

### 9.1 The objects, and what is a choice

- **What a linear quantity reads from one model** (`PartModel`): the exits, the payments c and the
  weighted moves K of Section 7.2, for a fixed behaviour of all players and with the weights of the
  metric. It is a reading and not the model. A game form gives one for each weight, policy and
  meaning of a goal (`EventGameForm.part`), and the metric's own value function is a value of that
  reading (`EventGameForm.part_isValue`). So the single-level types need nothing new.
- *Choice: an exit is where the model stops, not where the world stops.* At an exit the value is an
  input. A state at which the world ends is no exit: it has a payment and no moves.
- **A link** (`PartLink`) from one model to another: the correspondence of states, and at some
  states a hand-over, each with its entry law (ruling 24). There is a link for each ordered pair of
  models. The map back from a finer model into the coarse one is the hand-over of the link in the
  other direction. That entry laws stay in the correspondence (`PartLink.Fits`) and have the mass 1
  (`PartLink.EntryProb`) are named properties and no laws.
- *Choice: a hand-over may lie at an exit or at any other state.* Where it is used, it replaces what
  the model itself says there, as a finer model beneath a part of a coarser one does. A hand-over
  from a *step* under one action needs that step as a place of its own; the reading by states and
  steps (`stepPart`) has it and changes no value (`stepPart_isValue_iff`).
- **The family** (`ModelFamily`): the models and the links. No order, no commutation and no
  agreement is asked (rulings 13 and 15).
- *Choice: which link is used where is a rule of the metric* (`PassRule`, ruling 15), and so are the
  inputs at the exits at which none is used (ruling 16). Neither is part of the family.

### 9.2 The joined system

- `ModelFamily.IsValue` is the system of Section 7.2 in its three lines, for any set of models. It
  is one linear system of the form that the core solves (`ModelFamily.isValue_iff`).
- **The route by inputs**: a function solves the joined system exactly if in each model by itself it
  solves that model's system, with the inputs at its blind spots computed from the values in the
  others (`ModelFamily.isValue_iff_cut`).
- **When it is well posed.** For finitely many models with finitely many states, entry laws of mass
  1 and weights of a move that sum to at most 1: exactly if from every place one can pass, by moves
  and hand-overs of positive weight, to a place that loses weight. Such a place is an exit at which
  no link is used, or a state in use whose weights sum to less than 1, because time passes or the
  world can end there (`ModelFamily.wellPosed_iff`). Hand-overs alone lose nothing.
- Hand-overs that go one way only, with finite play in each model, give a rank for the whole family
  (`ModelFamily.joinKern_rank_of_oneWay`); then the value is the core's `linSolve`
  (`ModelFamily.value_eq_linSolve`).
- The example of Section 7.3 is well posed exactly if w_A · w_B ≠ 1
  (`FamilyCycle.wellPosed_iff_weights`); with the weights 1 and 1, and with two circles of weight
  1/2 each, there is no value (`FamilyCycle.no_value`, `halves_no_value`).

### 9.3 Consistent, datum by datum

Reality is a play that ends, with its payments and weighted moves on its states Ω. A model i reads
it by a partial map `read i : Ω → Option (St i)`. The map gives nothing where the real state lies
outside the model's part, and nothing in the middle of one of the model's steps. Reality may
itself be a model of the family, and any finer model may take its place.

| Datum of Section 8 | Consistent | Contained |
|---|---|---|
| Landing laws, durations and believed behaviour, together as the weights of a quantity's kernel; its payments | `PartModel.Summarises`, for a family `ModelFamily.Consistent`; in the mean over entry laws `ModelFamily.ConsistentMean`; one by one `StepData.ConsistentWith` | `ModelFamily.Contained`: a set of families, each with its inputs |
| The weight on the states; the belief about the present state | `ImageAlong` | `ImageWithin`: a bracket, or the laws on the support of the belief |
| Relevant humans; targets; every function of the state | `AgreesAlong` | `WithinAlong`: a set of values at each state, for a number a bracket |
| Carriers and volumes of merged goals | `GoalSet.IsMerge` | none |
| The correspondence of two models | `ModelFamily.SameAlong` | none |

- **The theorem.** In a consistent family without a circle of hand-overs alone, the value at every
  state by which a model describes a real state is the value of reality there
  (`ModelFamily.Consistent.value_eq`). So is the value in any model by itself, with the inputs at
  its blind spots taken from the values in the others (`ModelFamily.Consistent.cut_value_eq`).
  Two models that describe one real state agree there (`ModelFamily.Consistent.value_overlap`).
- This form asks that all real states of one coarse state have the same summary, and a model with
  given exits that satisfies it exists exactly in that case (`exists_summarises_iff`). Entry laws
  are then point masses.
- **In the mean.** If a coarse state stands for real states with different futures, each place has a
  law of the real state, given that the family is there. If the payments, hand-overs and inputs are
  means under these laws, and the moves carry the laws along, then in a well-posed family the value
  of each place is the mean of the real values under its law
  (`ModelFamily.ConsistentMean.value_eq`).
- **One datum at a time.** Let the coarse model have at each state a law of the option that is
  chosen, for each option a law of the next state, and for each option and next state a waiting time
  (`StepData`). Let reality choose the option at the described states and follow it until the next
  described state (`RealData`). `StepData.ConsistentWith` asks at every described real state:
  (a) the law of the option is the same; (b) for each option the law of the next state is the image
  of the law of the next described real state; (c) for each option and each next state the waiting
  time has at every rate the weight of the real time until then. Then the weighted kernel is the
  summary of reality at every rate (`StepData.ConsistentWith.kern_eq`), and so is the reading of
  every quantity whose payments are consistent (`StepData.ConsistentWith.summarises`).
- Rows (b) and (c) are also needed, if the model is to be consistent under every behaviour and with
  no discounting among the rates (`rows_iff`). If (c) is asked of the waiting time of an option as a
  whole, the claim is false (`MarginalEnough`, `not_MarginalEnough`): an option leads to one state
  after 1 and to another after 2, with 1/2 each. With the weight 1/2 for one unit of time the
  discounted landing weights are 1/4 and 1/8; the landing law times the mean weight of the time
  gives 3/16 for both.

### 9.4 Contained: bounds on both sides

- The value of reality is the value of one of the possibilities, the same one for all states
  (`ModelFamily.Contained.exists_value`). So whatever bounds the values of all possibilities from
  below or from above bounds the real value (`ModelFamily.Contained.bounds`).
- For weights that are not negative each side has a certificate of its own, which needs no solution
  of the possibilities: a function below one step of every possibility at every place is a lower
  bound (`ModelFamily.Contained.lower`), one above is an upper bound (`.upper`). Fewer
  possibilities keep every such bound (`ModelFamily.IsLower.anti`, `IsUpper.anti`).
- A bracket of the payments and inputs gives both bounds, for payments of any sign
  (`isLower_of_pay`, `isUpper_of_pay`). A bracket of the weights too gives a bound where the
  bounding function is not negative (`isLower_of_bracket`, `isUpper_of_bracket`). With negative
  payments the values with the extreme weights are no bounds (`not_WeightBracket`).

### 9.5 Two models side by side

- If all models refine one common description, the values are those of this description, for every
  rule under which they do (`ModelFamily.RefinesCommon.isValue`).
- More generally, take an equivalence relation on the places such that related places *in use*
  have equal constants and equal weights into every class, and a hand-over has the mass 1 and
  stays in its class (`ModelFamily.Compatible`). In a well-posed finite family related places then
  have equal values (`ModelFamily.Compatible.value_eq`), and two such rules with rows that agree
  give the same values, so the hand-overs can be moved along the correspondence
  (`ModelFamily.Compatible.value_rule`).

### 9.6 What the inputs at a blind spot are

The three forms of the input of ruling 16 have the same place in the design, the argument `b`: a
number that is estimated; a number computed from another model, which `ModelFamily.inputs` is for a
link in use; and a bracket, which is a set of possibilities in the sense of Section 9.4.

### 9.7 Corrections to the older sections

1. **Section 8, the row of the landing laws, does not give equal values.** The row asks that the
   coarse landing law is the image of the fine one, started from the entry law of the coarse state.
   Take a real start from which play goes to s₁ for sure, where 1 is paid, and a coarse state that
   stands for s₁ and for a state s₂ that pays nothing, with the law (1/2, 1/2). All rows are
   consistent, the coarse start has the value 1/2, and the real value is 1 (`LandingEnough`,
   `not_LandingEnough`). Two repairs: the summary at every real state (`ModelFamily.Consistent`),
   or moves that also reproduce the law of the state on which they land
   (`ModelFamily.ConsistentMean`). The second gives the row (`ModelFamily.ConsistentMean.landing`).
2. **Section 7.4, the condition, says nothing at a hand-over.** It counts an exit that is handed
   over as a state with the contribution 0 and the entry law as its kernel, and compares it with
   the states that correspond to it. In a well-posed family no hand-over then stays in its class
   (`ModelFamily.CompatibleRows.not_within`), so an exit is never related to the state at which
   the other model is entered. The repair compares places in use only (Section 9.5). The special
   case of Section 7.4, which is what Section 7.5 checked, is right as it stands.
3. **Section 7.6, "only if ε is a point mass or ζ = 1"**, was false (`not_OnlyIfPointMass`): a
   spread law over entry states with equal rows gives equality too. Section 7.6 is corrected in
   place. It now has both ways of counting at a hand-over, and when they agree.

### 9.8 Open

- `[open]` Quantities that are not linear: optima over the modeller's own policies in a family, and
  the metric with ρ ≠ 1.
- `[open]` How the count of a coarse model and that of a finer one are related when the finer one has targets inside a coarse step. Section 9.9 now characterises finite joined-family cut sums, but their identification with a separately defined canonical trajectory-goal type or an external path law, and spliced-model consistency, remain open. `ModelFamily.Consistent` says when the numbers agree, not when a coarse model has that form; for the metric over levels, `hierarchy-metric.md` Section 3 still records the refinement verdicts, including the failure of (H1) because goals ending inside a step are new.
- `[open]` Error bounds for a family that is consistent up to ε. For one map on a part of the states
  there are bounds in `SafeAgents/Analyst/Partial.lean`.
- `[open]` The rule of a metric is here a function of the place. A rule that depends on the past,
  for example "stay in the model that was entered last", needs that model in the place, as the
  family already has it, or a longer record.

### 9.9 The count as a value of a family

For a fixed behaviour the count of a human is linear in the counts at the next targets, with the
terms μ^(1−ζ) · q^ζ as weights. So the objects of Section 9.1 and the joined system of Section 9.2
apply to it as they stand; only the question of well-posedness is a different one.

- **The reading.** What the count reads from one model is `WayModel.countPart`; its one value is the
  count of the model (`WayModel.countPart_isValue_iff_count`). Models with links give a family
  (`countFamily`), with the weights on states and actions and the discounting in the terms. A value
  of it is Σ_y ε(y) · V(y) at a hand-over, the input at an exit at which no link is used, and
  1 + Σ term · V elsewhere (`countFamily_isValue_iff`). This is the way (ii) of Section 7.6
  (`countFamily_hand_mean`); for ζ ≥ 1 the way (i) gives at most that (`countFamily_inside_le`).
- **Two questions instead of one.** The terms of a state can add up to more than 1, which is the
  usual case for a human who can choose. Then the joined system can have exactly one solution that
  is no count. Example: a human can reach each of two exits for sure, both lead back to the start, a
  move is discounted by 9/10, all volumes are 1, and ζ = 2. The two terms add up to 81/50, the one
  solution is −50/31, and the sum over the sequences is infinite (`not_WellPosedIsCount`,
  `Loops.sums_unbounded`).
- In a finite family with positive payments and inputs, and without a circle of hand-overs alone,
  the sum over all sequences is finite exactly if the family is well posed *and* its value is
  nowhere negative (`ModelFamily.sums_bounded_iff`). The value is then that sum
  (`ModelFamily.value_eq_iSup`).
- **Count-specific finite-cut aggregation [Lean].** **Question:** when are the finite joined-play sums bounded, and what is their supremum? **Answer and formula:** let `F = countFamily M L term p₀ disc h` over `ℝ`, with finite model and state types, probability entry laws, nonnegative waypoint terms, `F.HandEnds r` (no circle consisting only of hand-overs), and positive `b ⟨i,x⟩` at every terminal unused exit. Then

      (∀ p, BddAbove (Set.range fun n =>
        cutSolve (F.joinPay r b) (F.joinKern r) 0 n p)) ↔
          WellPosed ℝ (F.joinKern r) ∧ ∀ p, 0 ≤ F.value r b p.

  Under those two right-hand conditions, at every place `p`,

      F.value r b p = ⨆ n, cutSolve (F.joinPay r b) (F.joinKern r) 0 n p.

  No row-sum bound, `WayModel.RankLaw`, `WayModel.Sound` or acyclicity of ordinary moves is assumed; `HandEnds` restricts hand-over-only circles. Nonnegativity of the value is not redundant: `not_WellPosedIsCount` gives a well-posed family with negative unique value and unbounded finite-cut sums. This aggregates plays of the joined family; it does not identify its cuts with an external canonical trajectory-goal type or path law, and does not prove spliced-model consistency. *Names:* `SafeAgents.countFamily_sums_bounded_iff`, `SafeAgents.countFamily_value_eq_iSup`, `SafeAgents.not_WellPosedIsCount`.
- **A certificate.** For such a family, a function that is nowhere negative and lies above one step
  of the joined system at every place shows that the family is well posed and that the value lies
  between 0 and the function (`ModelFamily.value_le_of_upper`); links may lead back. For ζ ≥ 1,
  larger probabilities and smaller volumes give an upper bound of the count
  (`countFamily_value_le`).
- Where the terms of every state add up to at most 1, one question is enough: the criterion of
  Section 9.2 applies to the count (`countFamily_wellPosed_iff`), and the value of a well-posed
  family is then nowhere negative (`ModelFamily.value_nonneg`).

### 9.10 The hierarchy of levels as a family

`hierarchy-metric.md` has a tree of models, in which a finer model takes over at the start of a
stretch of its parent and hands back at its exits.

- This is a family with two kinds of links, *entering* and *leaving* (`Hierarchy.passLink`,
  `Hierarchy.family`). A situation of the hierarchy is a chain of states. Its *head*, the finest
  model with its state, is a place of the family.
- **Every quantity on the situations that is read model by model is the value of the family at the
  head** (`Hierarchy.ReadBy.eq_value`). So is the count (`Hierarchy.count_eq_value`), and so are
  the later levels of the candidate metric of that note (`Hierarchy.metricVL_eq_value`), whose
  family reads its payments from the values of the first.
- So these numbers depend only on the finest model and its state, and not on the states of the
  coarser models on the chain (`Hierarchy.count_eq_of_head`, `Hierarchy.metricVL_eq_of_head`): an
  exit law depends on the exit alone.
- Not treated: the reading of the count that merges the landings with the same next situation
  (`Hierarchy.mergedCount`), and the robot's rule (`Hierarchy.metricQ`).

### 9.11 The examples of Sections 3 and 6

- **Section 3** (`twoModels`, `twoLevels_isValue_iff`): with an exit map φ, a value on two levels is
  a value of M₀ as it stands, and on M₁ the single-level formula with the boundary values V₀ ∘ φ,
  for every linear quantity. For the count this is the formula of Section 3.3
  (`twoLevels_count_iff`). That the count on two levels and that of M₀ alone differ is seen with one
  more target inside a coarse step: 3 against 2 if all terms are 1 (`Inside.values`).
- **Section 6.** A value of M₁ is affine in its boundary values, with C and Q as there
  (`PartModel.isValue_iff_affine`). The routes A and B have the same values (`routes_agree`), also
  if M₁ describes several steps, and if K* charges states that P₀ does not. In the consistent case
  the finer model changes no coarse value (`routes_consistent`).
- The factor form gives the number of the replacement exactly if what K* charges outside the support
  of P₀ adds up to 0 (`factor_eq_iff`); the three examples are `Factor.loses_half`,
  `Factor.weights` and `Factor.inside_multiplied`.
- `[by hand]` The convention on waypoint flags: what is read on arrival at an exit is then
  hit + (1 − hit) · B(φ(e)), a boundary value to which `PartModel.isValue_iff_affine` applies.
