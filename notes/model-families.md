# Families of models of partial scope: what a robot holds, and what a metric on two levels needs

Status: a working note of 4 December 2026, on paper only. Nothing in it is applied, and it
contains no Lean. It works out rulings 11 and 13 to 16 of `what-belongs-where.md` far enough to
test one claim of `model-design.md` (its Section 6.4): that the single-level types of that
specification do not stand in the way of several models of partial scope. That section argues the
claim point by point; this note tests it on the user's own example of two levels. It does not
design a hierarchy, which stays the work of Stage 6 (plan Section 5.9, provisional under decision
14). Every derivation in this note was made once, by hand, and has not been checked by a second
route.

Notation: R the analyst's finest model, which stands for reality; M₀, M₁ models of one robot;
Xᵢ the states of Mᵢ; Ψᵢ its importance measure; Hᵢ the robot's model of the humans over Mᵢ
(`model-design.md`, Section 5); ζ the exponent of a power metric; p₀ the parameter of a
precision-defined trajectory goal set; ω a discount rate.

## 1. The picture, from the analyst's side (ruling 13)

Every model that a robot holds is described by two independent things.

- **Its part of reality.** The situations from which it starts and the situations at which it
  stops, its *exits*. A part may be a region, a stretch of time, or what happens while the robot
  does a certain thing.
- **Its coarseness.** Which real states it lumps together, which agents it lumps into groups or
  leaves to chance, which small events it skips.

A model of partial scope is a summary of a part of reality. Two models overlap where their parts
intersect, and neither need contain the other. For the analyst this is an *interpretation map*
from the states of R to the states of the model (plan Section 5.10, "Interpretation maps"), which
ruling 11 makes partial: it is defined on the model's part only.

## 2. What a robot holds (rulings 9, 10, 15 and 16)

Reality is not available to the robot. It holds, as attributes of its state:

1. **Models.** Several world models Mᵢ, each an event game form with its importance measure Ψᵢ,
   and beside each one a model of the humans Hᵢ: who is an AI player, the relevant humans, a
   goal set with volumes for each human, the joint policy conditioned on a goal, and the joint
   policy that is not conditioned.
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
3. **For each metric that it uses** (ruling 10): the metric's parameters, and the *inputs at
   blind spots* of each model (ruling 16): the values beyond exits, inside skipped steps and
   inside players that stand for several people, computed from a finer model where the robot has
   one and estimated otherwise, possibly as a bracket.
4. **Where it is.** Its current state in each model, or a belief about it (plan Section 5.9,
   item 4).

None of these is constrained by the others in the types (ruling 15). Two descriptions of one
part may disagree. The named special cases, for two models with an exit map:

- *consistent*: what M₀ says about the part is the summary of M₁. For the dynamics: the law of
  the coarse step, with its waiting time, is obtained from M₁ by eliminating the interior
  states and applying φ (`model-design.md`, Section 1.3, "Summaries"). For Ψ: Ψ₀ is the image
  of Ψ₁ on the part. For goal sets: volumes add up (the same note, Section 3.5);
- *contained*: M₀ gives a set of possibilities for the part, and the summary of M₁ lies in it.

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
3.4): Kᵢ(x, x′) = μᵢ([x′])^(1−ζ) · qᵢ(x′ | x)^ζ with the volume μᵢ([x′]) = Ψᵢ({x′})/p₀ and with qᵢ
the discounted law of the next waypoint when h aims at x′; and Vᵢ = 1 + Kᵢ Vᵢ. The two-level
count at a state y of M₁ is

  V(y) = 1 + Σ_{y′} K₁(y, y′) · V(y′)  at interior states,   V(e) = V₀(φ(e))  at exits.

It is the count of M₁ with the boundary values V₀ ∘ φ.

- *What it counts.* Sequences that consist of fine targets inside the stretch, the last of
  which is an exit e, followed by a sequence of coarse targets from φ(e) on. The volume of such
  a sequence is the product of the volumes of its parts, and so is its capability under the
  stepwise hypothesis. A sequence that ends inside the stretch is counted by the summand 1.
- *No target is counted twice.* The exit e is a target of M₁, with the volume Ψ₁({e})/p₀;
  V₀(φ(e)) counts what follows after φ(e) and not the arrival there.
- *Compared with M₀ alone.* V₀(x*) = 1 + Σ_{x′} K₀(x*, x′) · V₀(x′). The two-level count
  replaces the first coarse step by the fine description of it. The two numbers differ in
  general; when they agree is the content of the conditions of the trajectory-power note
  (unresolvability, strong lumpability; plan Section 5.9), which become named properties of the
  pair (M₀, M₁) and are not required.
- p₀ must be the same in both goal sets for the product of volumes to make sense. This is a
  property of consistency as well.

What it needs: (i) and (iii) as before; (iv) conditioned joint policies in H₁ for the goals with
one target, `H₁.cond h [c]`, also where the target c is an exit.

### 3.4 Aggregating over humans

Humans are identified by their labels. Let N₁ be the humans relevant in M₁ at y*, and N₀ those
relevant in M₀ at x*.

- For h in N₁ the individual power is computed on both levels, as in 3.1 to 3.3.
- For h in N₀ and not in N₁, a human outside the part of M₁, it is the value of M₀ at x*. It
  does not change while the play is inside M₁, because the coarse state does not change.
- A player of M₀ that stands for several people contributes through inputs at blind spots
  (ruling 16), unless its members are in N₁.
- The list is read at the state of evaluation and then held fixed (ruling 12, third answer).

What it needs: (v) labels for the movers of each model in one vocabulary, so that no human is
counted twice; (vi) inputs for groups.

### 3.5 Long-term power

The recursion of long-term power on M₁, with the boundary values L₀ ∘ φ at the exits, where L₀
is long-term power in M₀. The aggregate power that it sums at a later interior state y′ is that
of 3.4 at y′.

### 3.6 Time

M₁ and M₀ may have different time units u₁ and u₀. A metric has one discount rate ω. Its factor
for one time unit is γᵢ = e^(−ω uᵢ) in the model Mᵢ; in a generic field the two factors are
supplied as numbers. Boundary values need no conversion: they are values at a moment.

What it needs: (vii) the weight function is given for each model. It is: the weight function is
an argument of every evaluation (`model-design.md`, Section 1.5).

### 3.7 Policies

- The robot's policy is an argument for each model: its policy in M₁, and for the values of M₀
  a policy model in M₀ (decision 13).
- The humans' behaviour is read from H₁ inside the part and from H₀ beyond it.

## 4. What the example needs, and where it comes from

| Need | Where it comes from | In `model-design.md` |
|---|---|---|
| (i) boundary values as an argument of every linear formula | the core's argument `cont` | there today; kept (Section 6.4, point (b)) |
| (ii) a conditioned joint policy for a goal label without a target in the model | `HumanModel.cond` is a function on all labels; the meaning can be a set of states that is empty | expressible; the law `cond_legal` speaks only of the goals in the carrier of the goal set, so such a label must be in the carrier, with a volume, or the law must speak of more labels |
| (iii) the exit map | a link, a function from the exits of one model to the states of another | outside the single-level types; Stage 6 |
| (iv) conditioned policies for goals with one target, exits included | `HumanModel.cond h [c]` | there (Section 6.3) |
| (v) the same human in two models | labels: a map from the movers of each model into one vocabulary | outside the single-level types; `relevant` lists movers of its own model |
| (vi) inputs for players that stand for several people | arguments of the aggregating formula | not in the twelve abstract objects, which are objects of models without exits and without groups; with the hierarchy |
| (vii) a discount factor for each model | the weight function is an argument | there (Section 1.5) |

**Result.** On this example no single-level type of the specification has to change. What the
example needs beyond them are links between models and inputs of formulas, and both live
outside the single-level types.

**Limits of the result.** It is one example: two models, nested, one robot, exits that coincide
with the changes of the coarse state. Row (ii) shows a point to settle when goal sets of two
models are related: over which goals a two-level power metric integrates. For trajectory goals
the answer is canonical (the sequences of 3.3). For listed goals it is not: adding the goals of
M₁ to those of M₀ counts a fine goal and the coarse goal that contains it twice.

## 5. Not covered

- Two models neither of which contains the other, in one metric: which description is used on
  the overlap is for the metric to say (ruling 15); no example is worked here.
- A fine model beneath one coarse action among several (the nested-model drafts): the robot's
  choice between coarse actions then compares values across several fine models.
- Updating: the family is a value in the robot's state and changes along a trajectory of the
  analyst's model (ruling 11); how a robot decides where to refine is the subject of the
  nested-model drafts.
- Exactness: when a two-level value equals the value in a single finer model (requirement R2).
- Other robots in a robot's model: asked of the user on 4 December 2026, not answered yet.
- The analyst's side: how far a robot's family is from reality (interpretation maps that
  commute or fail to commute with the dynamics; plan Section 5.10).
