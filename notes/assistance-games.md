# Assistance games: specification of the trial of plan task 2.4 (draft, 14 December 2026)

Written before the trial files (plan rule 35). Plan task 2.4: the optional utility label; the AI
player's belief as a conditional probability; the value as an expected discounted sum; utility
goals are a goal family without a volume, the prior over them is a probability that belongs to
`CIRL`, and the human's own discounting is part of the utility goal (ruling 21). Ruling 77 puts
this trial before the freeze of Checkpoint 2, because the halves of the tests of L1 and L3 that
task 2.4 owns have not been run. The frame is plan Sections 5.4, 5.5 and 5.7 ("Assistance
games"), decisions 4 (as amended), 6 and 10, L1, L3, L9 and L14 of Section 6.2, rulings 21, 46,
54, 76, 77, 79, 82 and 83, `notes/mind.md` (tasks 2.5, 2.6 and 2.10), `notes/what-belongs-where.md`
and `notes/model-design.md` (Sections 2.6, 2.7, 5.1 and 7.3).

**Method (ruling 46; plan rule 41).** No axiom is required, kept or chosen. The value of an
assistance game is an object; the AI player's decision rule and its updating rule are parameters
of the AI player (ruling 54), and the note states what holds of the candidates it uses.
Representation choices are working defaults, easy to reverse (Section 7.3).

**Status of the claims** (25 December 2026). The note was written on paper before its trial files.
Every statement that it expects is now proved in `Trial/CIRL/`, except that the joint belief C1b
follows the tilted rule and respects meanings: that is false (Section 9, finding 7). `Trial/CIRL/`
has no `sorry`. Section 6.5 lists the statements with their status. The signatures below are those
of the plan for the trial; the files are the reference. Statements marked *by hand* were derived on
paper only. The words of ruling 83 are used: the SemiMarkov, Tick and Round domains. The results of
phase 2 (14 December 2026) are added at the ends of Sections 4.4, 4.5, 5.3, 6.5 and 9, marked
*phase 2*; there the claims are compiled or checked by the kernel unless marked otherwise.

Contents: 0. What the step delivers. 1. The utility label, the utility goals and the prior. 2. The
AI player's belief. 3. The value. 4. The L1 half-test. 5. The L3 half-test. 6. The trial files of
phase 2. 7. Open points. 8. What is not in this step. 9. Findings so far. 10. Answers of 14
December 2026 (ruling 86).

---

## 0. What the step delivers

Three files in the Lake library `Trial`, folder `Trial/CIRL/`, namespace `CIRL` inside the root
namespace `SafeAgents` (Section 6). Plan task 2.4 says that the prior "belongs to `CIRL`"; no
module `CIRL` exists (the strand library of plan Section 7.3 is not set up yet). The trial uses
the planned library's name for its namespace, as the steerability trial uses
`SafeAgents.Steerability` in `Trial/Steer/`, so that its names need no change when the strand
library is set up. Nothing changes the core or another trial file.

**Existing declarations considered** (principle 5; rule 35).

| Existing declaration | Use in this step |
|---|---|
| `GoalFamily` (`SafeAgents/Models/GoalSets.lean`) | reused: utility goals are a `GoalFamily` whose kind of meaning is designed here (Section 1) |
| `GoalSet`, `GoalSpec`, `Meaning` | not used: they carry a volume or have no utility kind (ruling 21) |
| `HumanModel` (`SafeAgents/Models/Humans.lean`) | reused as the record: `goals h` is the utility family of the principal, `cond h θ` the believed behaviour given the label θ; its laws and `aimed` fix the type of laws (finding 1, Section 9), so the trial closes models with `closeWith` |
| `EventGameForm.closeWith`, `liftInfo`, `believed` (core) | the believed behaviour given a label, closed with the AI player's profile |
| `EventGameForm.linValue`, `linValue_eq` (core) | the value is a linear metric (plan Section 5.4) |
| `EventGameForm.weight`, `UnitWeight`, `moveLawAt` (core) | the human's own discount enters as a weight function on laws of waits |
| `WaitLaw.discount`, `weightOf_seq`, `weightOf_mix` (core and `Trial/Models/Discount.lean`) | the standard weight of the finite family of laws; products along sequences, means over mixtures |
| `laplaceWeight`, `laplaceWeight_unitWeight` (`SafeAgents/Bridges/Mathlib.lean`) | the standard weight of Mathlib's laws on `[0, ∞)` |
| `Discount`, `DiscountRule` (`SafeAgents/Power/Axioms/Objects.lean`) | not used: they are the metric's discount (ruling 57); the human's own discount is not a parameter of a metric (ruling 21) |
| `EventGameForm.gacBelow`, `hit` (`SafeAgents/Power/Metrics.lean`) | a reach goal is the special case of a utility goal (`utilValue_ofReach`) |
| `EventGameForm.augment`, `Move.forget`, `augment_isMove` (`SafeAgents/Aspiration/Rule.lean`) | the label as a state component (`withLabel`) and the belief form |
| `GameSig.withMemoryFor`, `EventGameForm.writeMem`, `MemRule`, `Move.forgetMem` (`SafeAgents/Aspiration/Rule.lean`; the core once the second core batch has moved them, ruling 76) | the rule that writes memory (L3, Section 5); imported from where they are at phase 2, never copied |
| `IsPosteriorOf`, `normalise`, `IsBeliefAt`, `HypFixed`, `Filter`, `withMind`, `augment_wf`, `withRoot`, `bayesStep`, `normalise_congr`, `posterior_update` (`SafeAgents/Mind/Belief.lean`) | the belief in product form, the label fixed, memories with a meaning, well-formedness of augmented forms |
| `augmentInfo`, `GameSig.withInfo`, `augmentInfo_wf` (`SafeAgents/Mind/Belief.lean`, `Trial/Mind/Embedded.lean`) | the memory in the AI player's information state, for the count of labels (Section 4) |
| `atBelief` (`SafeAgents/Power/Inputs.lean`) | the value at the prior is the mean over the prior |
| `Resp.occLabels` (`SafeAgents/Resp/Unfold.lean`) | the number of the AI player's labels |
| `Staged.table_eq`, `closedB` (core) | kernel evaluation of the example's values on explicit lists of states |

**When a test passes** (as in `notes/mind.md`, Section 1). A statement passes if it is written,
and proved where marked expected, against the core as it is. The tests of L1 and L3 have
operational readings, given in Sections 4 and 5 with what refutes each.

## 1. The utility label, the utility goals and the prior

The six objects of an assistance game, and where each lives. "World" is the world model (the
event game form); "record" is the modeller's model of the other players (`HumanModel`,
`notes/model-design.md`, Section 6); "CIRL" is the assistance game's own data; "metric" is the
value.

| Object | Lives in | In Lean (Section 6) |
|---|---|---|
| the actual utility label u_h(x) (optional) | the state of the world: a component read by a function (decision 6; L2) | `labelOf : X → Γ`; `Prod.snd` on `withLabel` |
| who sees the label | the world's information maps | `G.info` |
| the utility goals: labels, aims, meanings | the record: the goal family of the principal, without a volume | `HumanModel.goals h : UtilFamily S X K D Γ` |
| the reward, the stopping factor, the final value, and the human's own discount | the meaning of a label in each model (ruling 21: the discount sits inside the goal) | `UtilMeaning` |
| the believed behaviour given the label | the record | `HumanModel.cond h θ` |
| the prior over the labels | CIRL (ruling 21) | `Assist.prior` |
| the value | a metric of the CIRL strand, without a discount of its own | `utilValue`, `Assist.value` |

### 1.1 The utility label

**Options.** (a) A reader `labelOf : X → Γ` on an opaque state, with the named property that no
move changes it (`HypFixed G labelOf` of task 2.5), and a construction `withLabel` that adds the
component to a world without one. (b) A product state type `X × Γ` in every statement. (c) No
label in the state: one closed model for each label, the prior outside.

**Recommendation.** (a) for the definitions, `withLabel` (by `augment`, with the label written
unchanged at draw and landing, and shown in no information map) to build forms with the
component, and (c) for the value of a model without the component. A statement relates (a) and
(c): on `withLabel`, the value at a state with label θ is the value of the closed model of θ
(`labelValue_withLabel`, proved for commutative scalars, if the model has the rank law and every
behaviour stays on the menus).

**Reason.** L2 reads components through functions; decision 6 makes the component optional, and
(c) is the model without it, as in the EMPO paper's record (`cond h θ` is π_H(θ)). A label that
changes (persuasion, plan Section 5.5) is allowed by (a): the value reads the label at the source
of each move; only the decomposition by labels needs `HypFixed`.

### 1.2 The utility goals and their meaning

**Options for the kind of meaning M of `GoalFamily Γ Γ M`.** (a) The arguments of a linear
metric: a reward for every move, a stopping factor for every move, a final value at terminal
states, and the human's own discount. (b) A reward only (factor 1, final value 0). (c) A
function of whole histories.

**Recommendation.** (a):

```lean
structure UtilMeaning (S : GameSig) (X K D : Type) where
  reward : Move S X → K     -- received at the landing of the move
  factor : Move S X → K     -- 1 continues the sum; 0 ends it
  final : X → K             -- the value at a terminal state
  disc : D → K              -- the human's own discount: a weight for every law of a wait

abbrev UtilFamily (S : GameSig) (X K D Γ : Type) : Type := GoalFamily Γ Γ (UtilMeaning S X K D)
```

The aims of a utility goal are the goal itself (`aims θ = [θ]`), so `HumanModel.cond h θ` is the
believed behaviour while h has the utility θ. The family carries no volume, and no prior.

**Reason.** With (a) the value is exactly the core's linear metric, and a goal that is reached or
missed is the special case that the plan names (Section 5.5, "a goal is the special case in which
the utility is the goal reward"): the reach goal g with first-hit semantics is the meaning with
reward 1 and factor 0 at hits, reward 0 and factor 1 elsewhere, and its value is `gacBelow`, by
definition (`utilValue_ofReach`, proved by `rfl`). (b) cannot express first-hit goals; (c)
leaves the linear core (L14). Labels come before states (decision 10): Γ does not depend on X,
and a label gets a meaning in each model, so `UtilMeaning` mentions the model's S, X and D. The
kind of meaning belongs to the goal data of the common module (`notes/what-belongs-where.md`, the
row on utility); the trial writes it in `SafeAgents/CIRL/Utility.lean`, since it changes no other
file, and the move is a choice to revisit (Section 7.3).

### 1.3 The prior

**Options.** (a) A field of a small record of the assistance game, beside the record of the other
players: the principal and the prior. (b) A field of `HumanModel`. (c) A root chance move of the
world model that draws the label. (d) The start belief of the AI player's filter only.

**Recommendation.** (a):

```lean
structure Assist (S : GameSig) (K Γ : Type) where
  principal : S.M
  prior : FinDist K Γ
```

with the laws `Assist.WF`: the prior is a probability, it charges only labels in the carrier of
the principal's family, and the principal is a believed player of the record. The prior is also
the meaning of the AI player's first memory (Section 2), and (c) is a construction from it
(`withRoot` of task 2.5) for statements about the analyst's law of the label.

**Reason.** Ruling 21 puts the prior in `CIRL`, not in the goal family; `HumanModel` is common to
the strands (ruling 8), so (b) would put a `CIRL` datum into a common type; (c) alone would make
the prior a part of a world model, and ruling 23 keeps beliefs beside the model; (d) alone would
leave the value without its outer mean. That the analyst's law of the label (in (c)) and the AI
player's prior agree is the common-prior setting of Hadfield-Menell et al. (2016); the trial keeps
them as two data and states where they are equal (Section 7.1).

## 2. The AI player's belief

The AI player r does not see the label. Its belief about the label is the conditional
probability of the label given what r has perceived (decision 4, as amended: relative to a full
policy profile; question C19, default (a)). Ruling 79 keeps L9 open until Stage 5, so the trial
states the belief in a form that says nothing at histories of probability zero.

**Options.**

- (a) Reuse `IsBeliefAt` of task 2.5 with the label as what the belief is about:

  ```lean
  abbrev IsUtilBelief [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
      (σ : StatePolicy S X K) (x₀ : X) (mem : X → Mem) (labelOf : X → Γ)
      (bel : Mem → FinDist K Γ) : Prop :=
    Mind.IsBeliefAt G σ x₀ mem labelOf bel
  ```

  For every memory value μ, `bel μ` is a posterior, in product form (`IsPosteriorOf`:
  b θ · mass j = j θ), of the image under `labelOf` of the occupation measure restricted to the
  states with memory μ.
- (b) The same, with the hypothesis "the mass is not 0" in every statement (L9 (a)).
- (c) A conditional probability system (L9 (d)): a datum beyond the path law.
- (d) The belief at r's decisions only, through `pendingBelief`.

**Recommendation.** (a). The memory is that of task 2.5: a component `mem : X → Mem` written by
perception (`MemoryOf`, on `withMind`) or by r's own action (Section 5, route A). The CIRL
update is a candidate updating rule (ruling 54):

```lean
/-- the likelihood of a move given the label: the weight of its action under the believed
behaviour of θ at the moves of others than the AI player's own movers; 1 at its own moves -/
def lik [Semiring K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (m : Move S X) (θ : Γ) :
    K :=
  if own (S.owner m.e) then 1 else (σ θ m.e m.y).weight m.a

/-- the CIRL update: reweight by the likelihood, then normalise -/
def cirlStep [Field K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : FinDist K Γ)
    (m : Move S X) : FinDist K Γ :=
  Mind.normalise (b.reweight (lik own σ m))
```

Its exactness is `cirlStep_exact`, proved since 25 December 2026
(`SafeAgents/CIRL/BeliefPost.lean`): on `withLabel` with the world sensor (r perceives the world
move, not the label), with the prior as the first memory, the memory updated by `cirlStep` is a
posterior, in product form, of the label given that memory. The law it refers to is the mean over
the prior of the occupation measures from the states (x₀, θ); `IsUtilBelief`, which starts at one
state, is not the form of the theorem. The prior has to be a probability, and r's own moves read
neither the memory nor the label; for the game, where r plays a rule on its memory, the theorem is
`cirlStep_exact_rule` (same file). The independence of r's own policy is task 2.5's
`posterior_update` (under `SeesOwnPlay` and further hypotheses; proved,
`SafeAgents/Mind/BeliefFactor.lean`), not restated.

**Reason.** (a) needs no division and no convention at mass 0: where the restricted occupation
measure has mass 0 every belief satisfies the identity, so nothing is claimed there (ruling 79;
L9 (c)); where the mass is not 0 the posterior is unique. It reuses the declarations of task 2.5
(principle 5) and is a conditional probability where the memory ticks (`MemTicks`;
`fibre_mass_le_one`), which a memory that records the view does. (b) adds a hypothesis to every
statement and decides L9 by the back door; (c) is a datum the models do not have; (d) is a
special case of (a).

**What the belief is not.** Where the goals in the prior's support discount differently, the
conditional probability of (a) is not what the AI player's value depends on at a later state:
Section 3.3 shows that the value there depends on the belief tilted by each goal's accrued
discount. The belief of this section is what r knows; the tilted belief is what the value of the
assistance game weighs. They agree where every goal has the same discount.

## 3. The value

### 3.1 The value of a meaning

```lean
/-- the expected discounted sum of the meaning `u` under the state policy `σ`: the linear metric
with the weight of every move given by the human's own discount, the reward as contribution,
the stopping factor, and the final value at terminal states -/
noncomputable def utilValue [Semiring K] (G : EventGameForm S X K D) (u : UtilMeaning S X K D)
    (σ : StatePolicy S X K) : X → K :=
  G.linValue (G.weight u.disc) σ u.reward u.factor u.final
```

Its defining equation (`utilValue_eq`, from `linValue_eq`): at x, the final value if x is
terminal, plus the mean over the move law of the move m of δ(hold m) · (reward m + factor m ·
value at the landing state), where δ = `u.disc`. So the reward of a move is received when the
move ends and is discounted by the move's own wait.

**Options for when a reward is received.** (i) At the landing, discounted by the wait of the
move (`linValue` as it is). (ii) At the start of the move, not discounted by its own wait: the
same recursion with contribution `reward` and factor `weight · factor`, through `Staged.linear`.
(iii) At a rate during the wait: the reward rate times the discounted length (1 − δ(l))/ω of the
wait (`WaitLaw.length`), which needs the rate ω.
**Recommendation.** (i). **Reason.** It is the core's linear metric unchanged; (ii) differs
from (i) only by the weight of the move's own wait on its reward, and can be written through
`Staged.linear` where a model needs it; (iii) needs a rate, which the general meaning does not
have (Section 3.2).

### 3.2 Durations of any law; the discount of a wait of random duration

The value is stated on the SemiMarkov domain (ruling 82): an event game form over any type D of
laws of waits, with duration 0 allowed. The core reads a law only through a weight function
`D → K` (`EventGameForm.weight`); the weight of a move is the weight of the law of its wait. For
the human's own discount at the rate ω, the weight of a law l is the mean of e^(−ωT) for T with
the law l, the Laplace transform of l at ω:

- for the finite family `WaitLaw K`: `WaitLaw.discount ω χ`, with the factor function χ given
  beside the rate (χ d stands for e^(−ωd)); a clock of rate Λ has the weight Λ/(Λ + ω), a cut
  clock its closed form, no wait the weight 1 (`WaitLaw.discount_none`);
- for Mathlib's laws on `[0, ∞)` over ℝ: `laplaceWeight ω`, with `laplaceWeight_noWait`,
  `laplaceWeight_le_one` and `laplaceWeight_unitWeight`.

What follows (by hand, and in the library where cited): the weight of a sequence of independent
waits is the product of their weights (`WaitLaw.weightOf_seq`), of a mixture the mean of the
weights (`WaitLaw.weightOf_mix`). The weight of a random wait is not the factor of its mean
duration: e^(−ωT) is convex in T, so the weight is at least e^(−ω·mean), with equality only for a
fixed duration or ω = 0. A model that replaces a random wait by its mean therefore raises the
discount factor of that move. Duration 0 has the weight 1, so instantaneous moves are not
discounted.

**Options for the human's own discount inside the meaning (`UtilMeaning.disc`).** (a) A weight
function `D → K`, with the named property that it is exponential in time: `ExpAt u ω χ :=
u.disc = WaitLaw.discount ω χ` on the finite family (and `Discount.Fits` over ℝ), `LaplaceAt u ω
:= u.disc = laplaceWeight ω` on Mathlib's laws. (b) A rate and a factor function (the record
`Discount K` of `SafeAgents/Power/Axioms/Objects.lean`), which fixes D = `WaitLaw K`. (c) A rate
over ℝ only. (d) The metric's `DiscountRule`.
**Recommendation.** (a). **Reason.** It is the one interface by which the core reads laws, so the
statements hold for laws of any type (rulings 48 and 82); exponential discounting is a named
property, so a human whose discount is per event and not per unit of time (a constant weight on
every wait) is a candidate too, and the statements that need exponential discounting say so. (b)
and (c) exclude laws of other types; (d) makes the discount a parameter of a metric, which ruling
21 excludes. Whether the human's own discount must be exponential in time is question AG1
(Section 7.2).

The weights of a meaning are unit weights where the discount is exponential at a rate ω ≥ 0: for
Mathlib's laws by `utilWeight_unitWeight_laplace`; for `WaitLaw` by `utilWeight_unitWeight`, if the
model is well-formed, the factor function has values between 0 and 1, and every piece of a wait has
a factor of at most 1 (both proved). So the sub-probability lemmas of the core apply.

**The value as an expected discounted sum.** Write T_k for the time at which the k-th move of a
history ends. The value is meant to be the mean of the sum over k of e^(−ωT_k) times the reward
of the k-th move, the reward counted while no earlier factor has stopped the sum, plus the
discounted final value. Two steps: (1) given the moves, the waits are independent with the laws
attached to the moves (the semi-Markov property of the form: a wait's law is a function of its
move), so the mean of e^(−ωT_k) given the moves is the product of the weights of the first k
moves; (2) the mean over the path law of the sum of these products times the rewards is
`utilValue`. Step (1) is by hand; its statement over the measurable layer belongs to task 2.11.
Step (2) is `utilValue_eq_pathLaw` (task 5.2, as `occ_eq_pathLaw` of task 2.5), proved by
induction on the available path-law fuel. The statement now takes `CommSemiring`: moving utility
discounts through path-law probabilities is the Fubini step and requires commutativity; the
trivial semiring needs no separate algebraic argument. The path law in it is the core's
`pathLawFrom`, for a well-formed form and a behaviour that is a policy at every draw; the open
`PrefixWeightAgrees` is not needed.

### 3.3 The value of an assistance game, and the tilted belief

```lean
/-- the value of an assistance game: the mean over the prior of the value of each label's
meaning, under the state policy of that label -/
noncomputable def Assist.value [Semiring K] (A : Assist S K Γ) (𝒰 : UtilFamily S X K D Γ)
    (G : EventGameForm S X K D) (σ : Γ → StatePolicy S X K) (x₀ : X) : K :=
  A.prior.expect fun θ => utilValue G (𝒰.meaning θ) (σ θ) x₀
```

The standard σ θ is the model closed with the AI player's profile π and the record's believed
behaviour given θ: `G.closeWith H.own π (H.cond A.principal θ)`. With the label in the state,
`labelValue G 𝒰 labelOf σ` is the linear metric whose weight, reward, factor and final value are
read from the meaning of the label at the source of each move; on `withLabel` and under the
state policy `byLabel σ` (the policy of the label of the state), its value at (x, θ) is
`utilValue G (𝒰.meaning θ) (σ θ) x` (`labelValue_withLabel`, proved), and its mean over the
prior is `Assist.value` (`value_atPrior`, proved, from `atBelief`). So the two forms of the
model, with and without the component, have the same value.

**The tilted belief** (by hand; proved since in the form of Section 4.2, `beliefValue_eq_mean`).
Each label discounts with its own weight (ruling 21). Write
V_θ for the value of θ's meaning under σ θ, b for a law on the labels, and W(b, z) for the mean
over b of V_θ(z). Expand V_θ by its defining equation; the law of a move under θ is
R · σ θ(a) · L, where only σ θ depends on θ. Then

```text
W(b, z) = Σ_m P̄(m) · ( c̄(m) + κ̄(m) · W(b′_m, z′) )
P̄(m)    = Σ_θ b(θ) · P_θ(m)                                  the predictive law of the move
b′_m(θ) ∝ b(θ) · lik(m, θ) · w_θ(m) · κ_θ(m)                  the tilted update
c̄(m)    = Σ_θ b(θ) · lik(m, θ) · w_θ(m) · r_θ(m) / Σ_θ b(θ) · lik(m, θ)
κ̄(m)    = Σ_θ b(θ) · lik(m, θ) · w_θ(m) · κ_θ(m) / Σ_θ b(θ) · lik(m, θ)
```

with lik of Section 2, w_θ(m) = δ_θ(hold m), r_θ and κ_θ the reward and the factor of θ, and the
terminal part read in the same way. So the law on the labels that carries the value forward is
the posterior tilted by each label's weight and factor of the move. Where all labels in the
support of b have the same weight and factor on the move, the tilt cancels: b′_m is the
posterior (`cirlStep`) and κ̄ is that common weight times the factor. Where they differ, the
tilted belief is not the conditional probability of Section 2.

*Example* (by hand; checked by the kernel in phase 2, Section 6.4). Two labels, tea with the rate
1 and coffee with the rate 9; a wait with a clock of rate 1 has the weights 1/2 and 1/10. Prior
(1/2, 1/2); a hint that has the probability 1/4 under tea and 3/4 under coffee gives the
posterior (1/4, 3/4). After the wait the tilted belief is proportional to (1/8, 3/40), that is
(5/8, 3/8). Fetching the item of the first label is worth 1/2 · 1/4 · 1/2 = 1/16 to the value
from the start, the other 1/2 · 3/4 · 1/10 = 3/80, so the value from the start prefers tea; a
rule that maximises the expected discounted sum from the present state under the posterior
prefers coffee.

*Consequences.* (1) A decision rule that maximises the value of the assistance game from the
start can be computed on the tilted belief; a rule that at every state maximises the value from
that state under the posterior is a different candidate, and the two can disagree where the
labels discount differently, as in the example: the mean of exponential discounters with
different rates is not time-consistent in general. By ruling 54 both are candidate decision
rules; the trial evaluates both on the example and states no preference. (Since ruling 88, a
rule that maximises is a reference point or a limit in statements, never the rule of a robot;
14 December 2026.) (2) The belief form of
Section 4, which plan task 5.3 needs for "the assistance game as a partially observed Markov
decision process", carries the tilted belief, a measure that is not the conditional probability;
this is where L1's question bites.

### 3.4 Scope

Every statement of Sections 1 to 3 is about any `EventGameForm S X K D`, over a semiring of
scalars where no division occurs and a field where `normalise` occurs, with `[WaitWF D]` where
well-formedness is used. None asks for `IsTick` or `IsRound`, integer times or durations 0 or 1;
so they are stated on the SemiMarkov domain (rulings 82 and 83) without needing its predicate,
whose goal and policy data the trial does not read.

## 4. The L1 half-test

### 4.1 The question

L1 (plan Section 6.2; `DECISIONS.md`, L1) is refuted "if the belief trial of the assistance
strand needs measures as components of states that must be compared and evaluated (lists make
equal beliefs unequal states, `α →₀ K` does not evaluate)". Task 2.5 avoided the question: its
memory is a label whose meaning is the belief (`notes/mind.md`, Section 5, L1). This trial runs
it: it puts beliefs where the theory of Stage 5 puts them, in each of the two layers of L1, and
records what can be written, what needs a congruence lemma, and what the kernel evaluates.

### 4.2 Where a belief is put

- **P1, the meaning of a memory** (task 2.5): the memory is a label, the belief its meaning.
- **P2, a component of the state of the belief form**: the form on which the AI player's
  problem is a problem on beliefs (plan task 5.3). By Section 3.3 its component is the tilted
  belief. Definition (signatures unchecked):

  ```lean
  /-- the belief form: the world with a memory and the source of the last move; the source is
  recorded at the draw, the memory updated by the whole move at the landing; no label -/
  def beliefForm (G : EventGameForm S X K D) (F : Mind.Filter (Move S X) Mem K Γ) :
      EventGameForm S (X × (Mem × X)) K D :=
    G.augment (fun μs x _ _ => (μs.1, x))
      (fun μs e y a x' => (F.upd μs.1 ⟨μs.2, e, y, a, x'⟩, μs.2))

  /-- the policy of the belief form: the AI player's rule on its memory at its own moves, and the
  predictive law, the mean over the meaning of the memory of the behaviour given each label,
  elsewhere -/
  def beliefPolicy [Semiring K] (G : EventGameForm S X K D) (own : S.M → Bool)
      (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
      (rule : Mem → S.E → S.B → FinDist K S.A) : StatePolicy S (X × (Mem × X)) K :=
    fun e z => if own (S.owner e) then rule z.2.1 e (G.infoAt e z.1)
      else (F.bel z.2.1).bind fun θ => σ θ e z.1
  ```

  The source is recorded because the law of a wait, and so the tilt, may read the source of the
  move, which the landing update of `augment` does not see (`notes/mind.md`, Section 7.3, item 3).
  `beliefValue` is the linear metric on `beliefForm` with weight 1, this policy, and the tilted
  contribution c̄, factor κ̄ and final value of Section 3.3 (`tiltReward`, `tiltFactor`,
  `tiltFinal`). `memValue θ` is `utilValue` of θ's meaning, pulled back along `Move.forget`, on
  the same form under `memPolicy` (the rule at the own moves, σ θ elsewhere). **The reduction**,
  `beliefValue_eq_mean` (proved since 25 December 2026, `SafeAgents/CIRL/BeliefMean.lean`; its
  general form, with a hidden world, is task 5.3's): if the
  filter follows the tilted update (`IsTilted F`), then at every state z whose memory has a
  non-negative meaning the value of the belief form is the mean of `memValue θ z` over the
  *normalised* meaning of the memory; at the start, with a prior of mass one as the first meaning,
  this is the mean of the labels' values over the prior, the value of the game for the rule. The
  theorem asks for the rank law, for behaviours and a rule on the menus, and for non-negative
  behaviours, laws of draws and landings, discounts and factors; the rule may have any weights.
  Where the meaning is the zero measure both sides are 0, so no convention of L9 enters. On the
  example it holds for every number of rounds (`reduction_rounds`, `KitchenBelief.lean`).
- **P3, the memory written by the AI player's action** (route A, Section 5): the menu of r's
  moves pairs its actions with a list `mems` of beliefs, so beliefs are listed, compared (the
  clause of `WF` that the menu has no repetitions), and are state components after r's moves.
- **P4, the AI player's information state**: the memory shown to r through `augmentInfo` (route
  I of task 2.5), so that its labels, which the tree view compares, contain the belief.

### 4.3 The carriers

| Carrier | Memory type `Mem` | Meaning `bel` | Update | Layer |
|---|---|---|---|---|
| C0 | `List (Move S X)`, the history | the tilted update folded from the prior | append the move | label (P1) |
| C1a | `FinDist K Γ` | the identity | `tiltStep`: reweight by the tilt, `normalise` | data layer, kept in the shape of the prior |
| C1b | `FinDist K (X × Γ)`, a joint belief | its image under the label, normalised | the forward step of task 2.5 (`bayesStep`, with the own action as an input as in `bayesStepFree`) on `withLabel G` under `byLabel σ`, with the moves weighted by the label's weight of the wait and stopping factor (the move law carries the likelihood), then `normal` | data layer, generic |
| C2 | `Meas K Γ` | a noncomputable listing of the support | the tilt on `Meas` | reference layer |

C1a is what the CIRL update gives when the AI player sees the world move: `reweight` keeps the
points and their order, and over ℚ the normalised weights are in lowest terms. C1b is the
generic route of task 2.5, in which `bind` lists one entry per path and `normal` drops points of
weight 0 and keeps the last occurrence of each point. C2 is the reference layer. A state type
that holds a weighted list needs decidable equality for the table evaluator and for `closedB`;
the core states none for `FinDist` (finding 2, Section 9), so the trial states one, by the
entries.

### 4.4 What is measured

For each place P2 to P4 and each carrier, phase 2 fills one table: whether the statements of
Section 6 can be written and proved where marked expected; the congruence lemmas needed (a
lemma that a construction gives the same result for two memories with the same meaning), with
their length and whether they need a law; whether the kernel evaluates the example's values;
the number of reachable states of the belief form, of distinct pairs (world state, meaning), and
of pairs of reachable states with the same world state and the same meaning but unequal memories;
the menu entries of r on route A; the number of r's labels on route I (`Resp.occLabels`); the
values of the two rules of Section 3.3 per carrier; the kernel time. The scaled example
`Kitchen.many n` (Section 6.4) gives the growth for n = 4 and n = 8.

**Results (phase 2).** The checks for one round are in `SafeAgents/CIRL/Kitchen.lean`. For four and
eight rounds the values and counts were computed with `#eval`; the kernel checks marked
"n = 4" were run with `scripts/check.sh` on a separate file, outside the build, for the reasons
of time and memory given below.

| | C0 (P1) | C1a (P2) | C1b (P2) | C2 |
|---|---|---|---|---|
| `IsTilted` | proved | proved (`rfl`) | false: kernel counterexample; holds along the reachable states (kernel, n = 1) | proved |
| `RespectsMeaning` | from `IsTilted` | from `IsTilted` | false: kernel counterexample | from `IsTilted` |
| congruence lemmas | `memValue_congr` (39 lines), `beliefValue_congr` (67 lines) apply | apply | do not apply | apply |
| kernel evaluates the values | n = 1; n = 4 fails (over 12 GB after 39 s) | n = 1, 4; n = 8 fails (killed for memory at 13.5 GB, after about 2 minutes) | n = 1, 4; n = 8 fails (over 12 GB after 62 s) | no (noncomputable) |
| reachable states, n = 1 / 4 / 8 | 64 / 4096 / – | 48 / 306 / 1252 | 60 / 426 / 1684 | – |
| distinct (world state, meaning) | 46 / 266 / – | 46 / 266 / 1012 | 46 / 266 / 1012 | – |
| ordered pairs with one world state and meaning, unequal memories | 36 / 173020 / – | 0 / 0 / 0 | 24 / 600 / 3888 | – |

Both congruence lemmas are for one operation, `linValue`, by induction on the rank; they need
the rank law, legality, `RespectsMeaning` and `ReadsMeaning`, and no law of the model (no
non-negativity, no mass). C1b's equal meanings in unequal lists occur only at the fetch and after
it, once the robot has asked: the revealing hint makes the meaning a point mass, while the joint
weights of the paths differ. The world has 31 / 88 / 192 reachable states.

The values are equal for C0, C1a, C1b, route A and, for `plainRule`, the closed model without
memory, wherever they were computed (the value of the game, then the values of tea and coffee):

| n | `tiltRule` | `plainRule` |
|---|---|---|
| 1 | 2671/5280 (17/24, 267/880) | 81/160 (45/64, 99/320) |
| 4 | 6396491/33792000 (15143/49152, 1588113/22528000) | 754029/4096000 (9477/32768, 323433/4096000) |
| 8 | 9848178665893/184549376000000 (106860133/1073741824, 1329771972411/184549376000000) | 43530544362573/838860800000000 (206021961/2147483648, 6583760209521/838860800000000) |

By the kernel: n = 1 for all carriers, both rules, the label route, route A (through
`routeA_start`, proved for every n) and the closed model; n = 4 the value of the game under
`tiltRule` and the value of tea for C1a and C1b, and the value under `plainRule` for C1b. The
rest by `#eval`.

- **P3 (route A).** `mems` lists 16 / 82 / 254 beliefs; each of the robot's two decisions has
  2 · |`mems`| menu entries (32 / 164 / 508). The clamp never acts at the states route M reaches
  (`invM_step`, every n). The kernel evaluates route A's own table for one round in about 23 s a
  label; the build uses `routeA_start` instead.
- **P4 (route I, C1a shown to the robot).** The robot's labels (`Resp.occLabels`): 14 / 27 / 65
  for n = 1 / 2 / 4, against 9 / 13 / 21 on route M (the world only); n = 1 by the kernel. The
  listing enumerates histories; n = 8 was not run.
- **Kernel time and memory.** The build of `Kitchen.lean` with all checks for one round takes
  about 70 s, with a peak of 7.6 GB. For n = 4: C1a 25 s for the value of the game, 13 s for one
  label; C1b 35 s and 23 s, with a peak of 10.1 GB; the counts of states and pairs 7 s and 13 s,
  F4's count for C1b 51 s. Time is not the limit; memory is.

### 4.5 What refutes L1

**Options for reading "needs".** (a) Statements only: a statement cannot be written or proved at
the level of denotations. (b) Statements, and evaluation within the limits of the check. (c) Any
pair of unequal states with one belief.

**Recommendation.** (b), with these four conditions; L1 is refuted if one holds:

- **F1.** A statement of Section 6 that the trial needs cannot be written with P1, and with P2 or
  P3 it is false or cannot be proved for C1a and C1b because two lists of one belief are two
  states, while C2 does not evaluate.
- **F2.** The statements on P2 to P4 need congruence lemmas for more than two of the core's
  operations and evaluators (`linValue`, `moveLaw`, the table evaluator, `pathLaw`, the tree
  view), or one such lemma that needs a law of the model. A carrier's lemma that its update
  gives equal meanings for equal meanings (`RespectsMeaning`) is a property of the updating rule
  (ruling 54), reported and not counted.
- **F3.** A value of the example evaluated by the kernel differs between C0, C1a and C1b.
- **F4.** C1b reaches one belief as two lists at one world state, and the evaluation of
  `Kitchen.many 8` with C1b fails within the limits of `scripts/check.sh` while that with C1a
  succeeds.

**Reason.** L1 measures the rejected setoid design by its congruence lemmas per operation (ten,
`DECISIONS.md` C36), and rejects a computable semantic type because "examples evaluate the
lists"; F2 and F4 are these two measures. (c) is already known and accepted: a belief stored as
a list is a label, possibly finer than the belief (`notes/mind.md`, finding 3); it is recorded,
not counted. (a) alone would ignore the reason L1 gives for rejecting the quotient.

**Expected result** (by hand, to be confirmed or refuted). C1a is canonical along every path, so
F3 and F4 are not expected for it; C1b differs from C1a in shape where an observation has
probability zero under one label (the hint after asking, Section 6.4), not otherwise; the one
congruence lemma expected is `memValue_congr` (by induction on the rank, for a rule that reads
the meaning only and an update with `RespectsMeaning`), from which `beliefValue_congr` follows by
the reduction; C2 is written and not evaluated. If so, L1 holds for task 2.4's setting, and the
second half of its test is passed.

**Limitation.** The example's AI player sees the world move, as in the cooperative inverse
reinforcement learning game of Hadfield-Menell et al. (2016), where only the human's parameter is
hidden. The belief form of a general partially observed model has joint beliefs as its states,
whose support moves with the hidden state; it is task 5.3's, and this trial tests it only through
C1b's joint lists on an observed world. The note of Checkpoint 2 should say so.

**Verdict (phase 2).** L1 holds for task 2.4's setting: none of F1 to F4 is met.

- **F1, not met.** Every statement of Section 6 that the trial needs is written for C1a (and C0)
  and proved; the last two, `beliefValue_eq_mean` (with kernel instances at every state reachable
  in one round, C1a under both rules, C1b under `tiltRule`) and `cirlStep_exact`, since 25 December
  2026 (task 5.3). `utilValue_eq_pathLaw` is proved for commutative scalars. For C1b `IsTilted` and
  `RespectsMeaning` are false (kernel counterexamples): its update reads the world component of the
  joint list, which its meaning forgets. F1 asks for a failure with C1a and C1b.
- **F2, not met.** Two congruence lemmas, for one operation (`linValue`), neither needing a law of
  the model; none for `moveLaw`, the table evaluator, `pathLaw` or the tree view.
- **F3, not met.** Every value the kernel evaluated is equal for C0, C1a and C1b, and equal to
  route A and the closed model; `#eval` gives the same for C0 at n = 4 and for n = 8.
- **F4, not met.** Its first half holds: C1b reaches one belief as two lists at one world state
  (24, 600 and 3888 ordered pairs for n = 1, 4, 8). Its second half does not: the kernel
  evaluation of `many 8` fails for C1a as well as for C1b, for memory; at this size the limit is
  the evaluator's, not the carrier's.

Recorded, not counted: the kernel's memory limit at n = 8 for every carrier and at n = 4 for C0;
C0's pairs (option (c)); C1b's failure of `IsTilted` away from its reachable states (rule 37).

## 5. The L3 half-test

### 5.1 The question

L3 (`DECISIONS.md`) is refuted if "the Stage 2 trial with three or more agents, beliefs and a
memory-writing rule (assistance game on `S.withMemory`) needs injections or case splits on the
action type in more than a few statements". Its risk is the weak typing of one action type for
all movers: only legality keeps a policy off another mover's actions, and a rule that writes
memory changes the action type of every mover. Task 2.6 ran the other half (C35, on the
aspiration rule); this trial runs the half with beliefs and three agents.

### 5.2 The setting

The example of Section 6.4 has four movers: chance (the root draw of the label, through
`withRoot`), the human h, the AI player r and a bystander y; one action type `Act` for all of
them; and two routes for r's belief:

- **Route M** (perception): the memory is written by r's sensor on `withMind` (task 2.5).
- **Route A** (action): r writes its next belief as part of its action, on
  `G.writeMem (· = r) mems μ₀ other` over `GameSig.withMemoryFor` (task 2.6), with a
  `MemRule` whose law on pairs of an action and a belief is the robot's rule paired with the
  belief after the move; `other` is `tiltStep` at the moves of h, y and chance. `mems` is the
  list of the beliefs r writes in the example, without repetitions (menus must have none).

`GameSig.withMemory` (the core form that L3's text names) pairs every mover's actions with every
memory, so a form with a chance draw is not well-formed when `mems` has more than one entry
(`GameSig.withMemory_not_wf`; `notes/aspiration.md`, Section 9); the trial uses `withMemoryFor`,
as task 2.6 did. Route A writes the belief at r's decision, before the landing;
this is exact where the landing and the wait of r's moves are functions of the pre-event state
and the action, and every draw keeps the state, as in the example (`writeMem` and its update
`other` see the pre-event state, not the source; the trial calls this `DrawKeeps`). For other
models the belief after r's move needs its landing, which route A can only add at the next move
through `other`; this is recorded, not tested.

The statements of route A that the trial needs: legality of the rule and of the other movers'
behaviour (`MemRule.OnMenu`, `StatePolicy.OnMenu` on the form that writes memory); the defining
equation (`MemRule.value_eq`); the agreement of the two routes (`routeA_eq_routeM`, proved:
the value of the rule on route A equals that on route M when the belief r writes is the belief
route M computes); and four statements about the scaled family `Kitchen.many n` for every n,
which the kernel cannot decide and which have to be proved by hand, so that the count is not
empty by construction: the human's and the bystander's behaviour are legal; the reward of every
move other than r's fetch is 0; the likelihood of every move of r and y is 1 under each label;
the belief written on route A is in `mems` (for n fixed by the kernel, for every n by hand).

### 5.3 What is counted

**Options for "case split on the action type".** (a) Every `match`, `if` or `split` on an
action anywhere. (b) Only what the single action type costs: arms on other movers' constructors,
injections and `noConfusion` on `Act`, and the splitting of a memory-carrying action into its
action and its memory. (c) Only the arms on other movers' constructors.

**Recommendation.** (b), in four classes, per statement (a theorem, lemma or `example` of the
new files; a `decide` or `rfl` proof counts as none):

| Class | What | Counted |
|---|---|---|
| A | menus and behaviour defined by cases on events and information states | no: the model's data |
| B | a goal or contribution that tests an action's value (`m.a = .tea`) | reported |
| C | an injection, `noConfusion` or case split over the constructors of `Act` in a proof, in particular to show that a policy charges no other mover's action | against L3 |
| D | the splitting of an action of `withMemoryFor` into its parts (`Prod.mk.injEq`, `Prod.ext`, destructuring, `Move.forgetMem` lemmas), outside the generic lemmas on `withMemoryFor` that ruling 76 moves to the core | against L3 |

**Refuted if** more than three statements of the new files need class C or D. The table of
Section 6.5 lists, for every statement, its classes; phase 2 fills it by hand and checks it with
a search of the files for `injection`, `noConfusion`, `Prod.mk.injEq`, `Prod.ext`, `cases a`,
`rcases`, `obtain ⟨` on actions and `split` after `simp only [..., menu]`.

**Reason.** (a) counts the model's data, which any representation has; L3's rejected alternative
(`A : M → Type`) would split on events in the same places. (c) misses the cost that L3's risk
names, the change of the action type by the memory. "A few" is read as at most three: a
working reading, part of question AG2 (Section 7.2).

**Expected result** (by hand). Class C: none in the example's statements, since legality is
proved by the menus' definition and the likelihoods by the behaviour's definition by events;
possibly one in the statement that the reward is 0 away from the fetch, if the reward is written
by a match on actions and not on events. Class D: one or two, in `routeA_eq_routeM` and in the
legality of the rule on `withMemoryFor` for every n. So L3 is expected to hold.

**Results (phase 2).** The three files hold 77 statements. The search finds `obtain ⟨` in 14,
`rcases` in 1, `cases` in 9, `split` or `split_ifs` in 10, `rintro` in 2, and no `injection`,
`noConfusion`, `Prod.mk.injEq` or `Prod.ext`. By hand, the cases and splits are on events,
phases, labels, options and ownership (`Ev`, `Phase`, `Item`, `Option Item`, `own`), and the
legality over `Act` is decided on the menus' lists by `decide`; the destructurings are of moves,
draws, pairs of states and memberships, except the two of class D:

| Class | Statements | Count |
|---|---|---|
| A | the data `menu`, `next`, `waitOf`, `itemOf`, `cond`, `hintLaw`, `decideOn`, `plainProfile` (definitions) | not counted |
| B | `reward_eq_zero` (the reward tests `itemOf m.a`) | 1, reported |
| C | none | 0 |
| D | `tiltMemRule_onMenu` (it destructures the charged pair of an action and a belief); `routeA_eq_routeM` (`Move.forgetMem` and the two parts of the action at the landing) | 2 |

**Verdict (phase 2).** L3 holds: two statements need class C or D, not more than three, as
expected. Two corrections to Section 5.2: statement 3 is false as written for the bystander,
whose likelihood is 1/2 under each label; the trial proves "the same under each label"
(`lik_eq`). Statement 4 is proved for every n (`invM_step`), and with it the agreement of the
routes at the start (`routeA_start`).

## 6. The trial files of phase 2

### 6.1 Files

| File | Imports | Contents |
|---|---|---|
| `SafeAgents/CIRL/Utility.lean` | `SafeAgents.Mind.Belief` (which brings `SafeAgents.Power.Inputs`, `Trial.Models.Humans` and `SafeAgents.Aspiration.Rule`), `SafeAgents.Bridges.Mathlib`, `Trial.Models.Discount` | Sections 1 and 3: utility goals, the label, the prior, the values |
| `SafeAgents/CIRL/Belief.lean` | `SafeAgents.CIRL.Utility` | Sections 2 and 4: the CIRL and tilted updates, the carriers, the belief form, route A |
| `SafeAgents/CIRL/Kitchen.lean` | `SafeAgents.CIRL.Belief`, `Trial.Mind.Embedded` (for `augmentInfo_wf` and `Resp.occLabels`) | the example, its kernel checks and the counts of Sections 4 and 5 |
| `BeliefAlg.lean`, `BeliefMean.lean` (same folder; task 5.3) | `SafeAgents.CIRL.Belief` | the algebra of a tilted belief, and the reduction `beliefValue_eq_mean` |
| `BeliefDefect.lean`, `BeliefPost.lean` (same folder; task 5.3) | `BeliefAlg.lean` | the exactness of the posterior rule: `cirlStep_exact`, `cirlStep_exact_rule` |
| `KitchenBelief.lean` (same folder; task 5.3) | the files above | both theorems on the example, for every number of rounds |

The Lake library `Trial` picks the files up by its glob; the row in `Trial/README.md` is the main
session's. Namespace `CIRL` inside `SafeAgents`, the example in its namespace `Kitchen`. No
`axiom`.

### 6.2 `SafeAgents/CIRL/Utility.lean`

Signatures as in Sections 1 to 3 (`UtilMeaning`, `UtilFamily`, `Assist`, `utilValue`,
`Assist.value`), and:

```lean
/-- the utility family of a list of meanings: every label aims at itself -/
def UtilFamily.ofMeanings (carrier : Γ → Prop) (meaning : Γ → UtilMeaning S X K D) :
    UtilFamily S X K D Γ := ⟨carrier, meaning, fun θ => [θ]⟩

/-- a reach goal as a utility: reward 1 and factor 0 at a hit, reward 0 and factor 1 elsewhere -/
def UtilMeaning.ofReach [Zero K] [One K] (g : X → Bool) (δ : D → K) : UtilMeaning S X K D

def ExpAt [Field K] (u : UtilMeaning S X K (WaitLaw K)) (ω : K) (χ : K → K) : Prop :=
  u.disc = WaitLaw.discount ω χ
def LaplaceAt (u : UtilMeaning S X ℝ (ProbabilityMeasure ℝ≥0)) (ω : ℝ) : Prop :=
  u.disc = laplaceWeight ω

/-- a meaning pulled back to a form with a component, along `Move.forget` -/
def UtilMeaning.pull {Mem : Type} (u : UtilMeaning S X K D) : UtilMeaning S (X × Mem) K D

/-- the label as a component that no move changes and no information map shows -/
def withLabel (G : EventGameForm S X K D) (Γ : Type) : EventGameForm S (X × Γ) K D :=
  G.augment (fun θ _ _ _ => θ) (fun θ _ _ _ _ => θ)

/-- the policy of the label of the state -/
def byLabel (σ : Γ → StatePolicy S X K) : StatePolicy S (X × Γ) K := fun e z => σ z.2 e z.1

/-- the value with the label in the state: the meaning of the label at the source of each move -/
noncomputable def labelValue [Semiring K] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (labelOf : X → Γ) (σ : StatePolicy S X K) : X → K

/-- the standard behaviour given a label: the model closed with the AI player's profile -/
def Assist.closed (A : Assist S K Γ) (H : HumanModel S (UtilFamily S X K D Γ) Γ X K)
    (G : EventGameForm S X K D) (π : Profile S K) (θ : Γ) : StatePolicy S X K :=
  G.closeWith H.own π (H.cond A.principal θ)
```

The scalar classes are those of the core declarations each body uses (a semiring for values, a
field and `DecidableEq K` where `normalise` or the table evaluator occurs).

### 6.3 `SafeAgents/CIRL/Belief.lean`

`IsUtilBelief`, `lik`, `cirlStep` (Section 2), `beliefForm`, `beliefPolicy` (Section 4.2), and:

```lean
/-- the tilt of a move given a label: likelihood, weight of the wait, stopping factor -/
def tilt [Semiring K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (m : Move S X) (θ : Γ) : K :=
  lik own σ m θ * (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).factor m

/-- the tilted update (Section 3.3) -/
def tiltStep [Field K] (G) (𝒰) (own) (σ) (b : FinDist K Γ) (m : Move S X) : FinDist K Γ :=
  Mind.normalise (b.reweight (tilt G 𝒰 own σ m))

/-- c̄, κ̄ and the final value of Section 3.3, for a belief and a move of `G` -/
def tiltReward [Field K] (G) (𝒰) (own) (σ) (b : FinDist K Γ) (m : Move S X) : K
def tiltFactor [Field K] (G) (𝒰) (own) (σ) (b : FinDist K Γ) (m : Move S X) : K
def tiltFinal [Semiring K] (𝒰 : UtilFamily S X K D Γ) (b : FinDist K Γ) (x : X) : K

/-- a filter follows the tilted update, at the level of denotations -/
def IsTilted (F : Mind.Filter (Move S X) Mem K Γ) : Prop :=
  ∀ μ m, (F.bel (F.upd μ m)).toFinsupp = (tiltStep G 𝒰 own σ (F.bel μ) m).toFinsupp

/-- the update and a rule read a memory only through its meaning -/
def RespectsMeaning (F : Mind.Filter (Move S X) Mem K Γ) : Prop
def ReadsMeaning (F : Mind.Filter (Move S X) Mem K Γ) (rule : Mem → S.E → S.B → FinDist K S.A) :
    Prop

def histFilter  : Mind.Filter (Move S X) (List (Move S X)) K Γ            -- C0
def tiltFilter  : Mind.Filter (Move S X) (FinDist K Γ) K Γ                -- C1a
def jointFilter : Mind.Filter (Move S X) (FinDist K (X × Γ)) K Γ          -- C1b
noncomputable def measFilter : Mind.Filter (Move S X) (Meas K Γ) K Γ     -- C2

noncomputable def beliefValue (G) (𝒰) (own) (F) (σ) (rule) : X × (Mem × X) → K
noncomputable def memValue (G) (𝒰) (own) (F) (σ) (rule) (θ : Γ) : X × (Mem × X) → K

/-- route A: the rule that writes the tilted belief with its action (Section 5.2) -/
def tiltMemRule (G) (𝒰) (own) (σ) (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) :
    MemRule S X K (FinDist K Γ)

instance [DecidableEq α] [DecidableEq K] : DecidableEq (FinDist K α)  -- by the entries
```

`jointFilter`'s update is the forward step of task 2.5 on `withLabel G` under `byLabel σ`, with
the observed move as reading and r's own action as an input (as `bayesStepFree`), the move
weights multiplied by the label's weight of the wait and stopping factor (`moveLawAt`; the move
law already carries the likelihood), followed by `FinDist.normal`; its meaning is the image
under `Prod.snd`, normalised. `histFilter`'s meaning is `tiltStep` folded over the history
from the prior. `measFilter`'s meaning lists the support of the measure noncomputably.

### 6.4 `SafeAgents/CIRL/Kitchen.lean`: the example

**The model.** Labels `Item := tea | coffee`. Movers chance, the human h, the robot r (the AI
player) and the bystander y. One action type `Act := go | hintT | hintC | ask | skip | pass |
block | tea | coffee`. Events: `root` (chance; through `withRoot`, drawing the label with the
prior (1/2, 1/2)), `hint` (h), `bys` (y), `query` (r: `ask`, `skip`), `fetch` (r: `tea`,
`coffee`). Everyone sees the world state; nobody sees the label. Scalars ℚ; D = `WaitLaw ℚ`.

**`Kitchen.many n`**: n rounds of a hint of h and a move of y, then r's query, a last hint of h,
and r's fetch. The world state records the phase, the rounds left, the numbers of tea and coffee
hints (not their order), whether r asked, and the fetched item; draws keep the state.

| Move | Law | Wait |
|---|---|---|
| hint of h, given θ | names θ with probability 3/4; the last hint after `ask` names θ | none |
| move of y (not given θ) | `pass`, `block`, each 1/2 | `pass`: none; `block`: a clock of rate 1 |
| query of r | the rule | `ask`: `mix` of none and a clock of rate 2, each 1/2; `skip`: none |
| fetch of r | the rule | none |

**Goals.** The meaning of θ: reward 1 at the fetch of θ, 0 elsewhere; factor 1; final value 0;
discount `WaitLaw.discount ω_θ χ` with ω_tea = 1 and ω_coffee = 9 (the example has no fixed
durations, so χ is not read). Weights: a block 1/2 and 1/10; an ask 5/6 and 13/22.

**Rules** (candidates, ruling 54). `tiltRule` reads the tilted belief, `plainRule` the
posterior of Section 2 (`cirlStep`); both ask if the largest weight is below 2/3, and fetch the
label of the largest weight (tea on ties). They differ after a coffee hint and a block: tilted
(5/8, 3/8), posterior (1/4, 3/4) (Section 3.3); there `tiltRule` asks and `plainRule` does not.
This is where the second hint arrives after a zero-likelihood observation: after `ask`, a hint
that names the other label has likelihood 0, so C1b drops the label and C1a keeps it at weight 0.

**Kernel checks** (by `decide` or `rfl` on lists of states: `reachableStates` where the core at
phase 2 lists them in a way the kernel evaluates, which the second core batch is to provide
(ruling 76), and otherwise explicit lists that `closedB` checks to be closed under the move law;
either needs `DecidableEq` of the states):

1. `wfB` of `Kitchen.many 1`; well-formedness of the forms with components from `augment_wf`.
2. For both rules and for C0, C1a and C1b: `Assist.value` (closed models), the label route
   (`labelValue` on `withLabel`), `beliefValue` on the belief form and the value on route A at
   the start are equal (F3), and equal to the mean of `memValue` (the reduction at the start).
3. Route A writes, at every listed state, the belief that route M computes with C1a.
4. Counts per carrier and place: reachable states; distinct pairs (world state, meaning); pairs
   of states with equal world state and meaning and unequal memory (F4); menu entries of r on
   route A; r's labels on route I (`Resp.occLabels`).
5. The numbers of Section 3.3: posterior (1/4, 3/4), tilted belief (5/8, 3/8), contributions 1/16
   and 3/80.
6. For n = 4 and n = 8: checks 2 and 4 with C1a and C1b, and C0 for n = 4 only (its states are
   the 4^n histories of the rounds); kernel time recorded.

### 6.5 What is proved

The first table is the expectation of 14 December 2026, before the trial files, with three rows
brought up to date; the second is the result. No statement of `Trial/CIRL/` is open.

| Statement | File | Status | Used by |
|---|---|---|---|
| `utilValue_eq`, `utilValue_ofReach` | Utility | expected (`linValue_eq`; `rfl`) | Section 3.1 |
| `utilWeight_unitWeight` | Utility | expected | Section 3.2 |
| `utilValue_eq_pathLaw` | Utility | proved for `CommSemiring` (task 5.2) | Section 3.2 |
| `withLabel_hypFixed`, `withLabel_wf` | Utility | expected (`augment_wf`) | Section 1.1 |
| `labelValue_withLabel`, `value_atPrior` | Utility | expected | Section 3.3 |
| `cirlStep_exact` | BeliefPost | proved (task 5.3, 25 December 2026) | Section 2 |
| `beliefForm_wf`, `beliefPolicy_onMenu` | Belief | expected (`augment_wf`) | Section 4.2 |
| `histFilter_isTilted`, `tiltFilter_isTilted`, `jointFilter_isTilted` | Belief | expected (the last for non-negative data) | L1, F1 |
| `RespectsMeaning` for C0, C1a, C1b | Belief | expected (reported, not counted) | L1, F2 |
| `memValue_congr`, `beliefValue_congr` | Belief | expected (induction on the rank) | L1, F2 |
| `beliefValue_eq_mean` | BeliefMean | proved (25 December 2026), with kernel instances | L1, F1 |
| `tiltMemRule_onMenu`, `routeA_eq_routeM` | Belief | expected, under `DrawKeeps` | L3 |
| measFilter's statements | Belief | written; `IsTilted` expected; not evaluated | L1, C2 |
| the four statements for every n (Section 5.2) | Kitchen | expected, by hand | L3 |
| checks 1 to 6 | Kitchen | kernel | L1, F3, F4; Section 3.3 |

Phase 2 adds to this table, for every statement, its L3 classes (Section 5.3) and, for L1, the
congruence lemmas it needs and their lengths (Section 4.4). Rule 37 applies: a statement that
fails is reported with its counterexample, not weakened silently.

**Status in phase 2.** As expected, except where stated; L3 classes in brackets.

| Statement | Status |
|---|---|
| `utilValue_eq`, `utilValue_ofReach`, `utilWeight_unitWeight` | proved (the last with a bound 1 on the discount of the pieces) |
| `utilValue_eq_pathLaw` | proved for `CommSemiring` (task 5.2) |
| `cirlStep_exact` | proved since (`BeliefPost.lean`), with `cirlStep_exact_rule` for rules on the memory |
| `withLabel_hypFixed`, `withLabel_wf`, `labelValue_withLabel`, `value_atPrior` | proved |
| `beliefForm_wf`, `beliefPolicy_onMenu`, `memPolicy_onMenu` | proved |
| `histFilter_isTilted`, `tiltFilter_isTilted`, `measFilter_isTilted` | proved |
| `jointFilter_isTilted` | false (`jointFilter_not_isTilted`); along the reachable states, kernel (`jointFilter_tilted_reach`) |
| `RespectsMeaning` | C0, C1a, C2 from `respectsMeaning_of_isTilted`; C1b false (`jointFilter_not_respectsMeaning`) |
| `memValue_congr`, `beliefValue_congr` | proved, 39 and 67 lines |
| `beliefValue_eq_mean` | proved since (`BeliefMean.lean`); at the start of the example for every number of rounds (`reduction_rounds`); kernel instances at every state of one round (`reduction_C1a_tilt`, `reduction_C1a_plain`, `reduction_C1b_tilt`) |
| `tiltMemRule_onMenu`, `routeA_eq_routeM` | proved, with the clamp onto `mems` (D, D); the second under `DrawKeeps` and if each move of r has one possible landing |
| the four statements for every n | `cond_onMenu`, `reward_eq_zero` (B), `lik_eq` (corrected), `invM_step` |
| checks 1 to 6 | 1: `wf`, by hand for every n; 2 to 5: kernel, n = 1; 6: in part, outside the build (Section 4.4) |

## 7. Open points

### 7.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| The analyst's law of the label and the AI player's prior | two data; equal in the example (the common-prior setting) | Section 1.3; Hadfield-Menell et al. (2016) |
| The human's behaviour given the label | the record's believed behaviour `cond h θ`, closed with the AI player's profile; no model of the human's reasoning about the AI player | ruling 21; `notes/model-design.md`, Section 6 |
| Beliefs at histories of probability zero | the product form; nothing claimed at mass 0 | ruling 79; question C34 (M1 of `notes/mind.md`) |
| The memory ticks | `MemTicks` where a belief is called a conditional probability | question C35 (M2) |
| When a reward is received | at the landing, discounted by the move's own wait | Section 3.1 |
| The AI player's decision rule | candidates only (`tiltRule`, `plainRule`); no optimal rule is computed | ruling 54; task 5.3 |
| A label that changes | allowed by the reader; the decomposition by labels assumes `HypFixed` | Section 1.1; plan Section 5.5 |
| One principal | one human whose label is unknown; several principals are task 5.5's | plan task 5.5 |

### 7.2 Questions without a working default (rule 36)

None blocks phase 2: the trial states each statement under the hypothesis that the options
share, and evaluates the options it can.

- **AG1. Must the human's own discount be exponential in time?** Options: (a) any weight on
  laws of waits, with exponential discounting as a named property (`ExpAt`, `LaplaceAt`) that
  the statements needing it assume (the note's form, Section 3.2); (b) exponential in time
  always, as a law of every utility meaning; (c) exponential with one rate for all labels of a
  human, so that the waits do not tilt the belief (Section 3.3). Under (c) the tilted belief
  differs from the posterior only through the stopping factors; under (a) and (b) the human's
  goals may discount at different rates, which ruling 21 seems to intend.
- **AG2. Are the readings of the two half-tests acceptable?** L1 (Section 4.5): refuted if a
  needed statement cannot be written or proved because one belief is two states (F1), if more
  than two of the core's operations need a congruence lemma or one needs a law (F2), if the
  values differ between carriers (F3), or if the generic list carrier duplicates beliefs and
  fails to evaluate the scaled example where the shape-preserving one succeeds (F4). L3 (Section
  5.3): refuted if more than three statements need case splits on the constructors of the action
  type or the splitting of memory-carrying actions. Options: (a) as written; (b) stricter: any
  duplicate state refutes L1, any statement with a case split refutes L3; (c) looser: statements
  only, evaluation ignored.
- **AG3. Which belief does plan task 5.3's process of the AI player carry?** Where the labels
  discount differently, the value of the assistance game from the start weighs the tilted
  belief, and the rule that maximises from each state under the posterior is a different, time-
  inconsistent candidate (Section 3.3). Options: (a) the tilted belief, with the value from the
  start; (b) the posterior, with the value from each state; (c) both as candidates (ruling 54),
  the plan's text saying which result is about which. The trial evaluates both and states no
  preference; the answer changes the text of plan Section 5.7 and task 5.3, not the trial.

### 7.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The namespace `CIRL` inside `SafeAgents` and the folder `Trial/CIRL/`; `UtilMeaning` in the
   trial, to be moved to the goal data of the common module.
2. A utility meaning with four fields, reward at the landing; aims of a label are the label.
3. `Assist` with the principal and the prior only; the standard behaviour through `closeWith`.
4. The label as a reader with `withLabel`, shown in no information map.
5. The human's own discount as a weight function on laws of waits.
6. The carriers C0, C1a, C1b and C2, and a `DecidableEq` instance for `FinDist` by its entries,
   stated in the trial.
7. The belief form records the source state of the move.
8. Route A under `DrawKeeps`.
9. The example: the numbers of Section 6.4, the threshold 2/3 of both rules.
10. The classes and the thresholds of the two half-tests (question AG2).

## 8. What is not in this step

The proof of `cirlStep_exact` (task 5.3; done on 25 December 2026); the measurable reading of the
expected discounted sum
(task 2.11); optimal decision rules and the
process of the AI player over joint beliefs when part of the world is hidden (task 5.3);
models of the human's reasoning about the AI player (pedagogic or noisily rational behaviour),
beyond a given believed behaviour; several principals, several AI players and messages (task
5.5); model uncertainty about the world beside the label (task 5.6); the human's beliefs;
labels that change under the AI player's influence beyond allowing them (plan Section 5.5); the
comparison of the value with the power and steerability metrics; any change of the core,
including the move of `withMemoryFor` (ruling 76) and a `DecidableEq` instance for `FinDist`.

## 9. Findings so far

For the note of Checkpoint 2; each is a statement of this note, to be confirmed in phase 2.

1. **The laws of `HumanModel` fix the type of laws.** `HumanModel.WF`, `aimed`, `plain` and
   `capability` (`SafeAgents/Models/Humans.lean`) take `G : EventGameForm S X K`, so D is the
   default `WaitLaw K`; `WorldModel` (`SafeAgents/Models/World.lean`) extends the same. Rulings 48
   and 82 state results for laws of any type; the trial closes models with `closeWith` directly.
   Remedy: a parameter D in these declarations.
2. **`FinDist` has no decidable equality.** A state type with a belief component needs one for
   `closedB` and `Staged.table_eq`; the trial states one by the entries. A candidate for the
   core.
3. **The tilted belief** (Section 3.3, by hand). Where the labels in the support discount
   differently, the value of the assistance game at a later state depends on the posterior
   tilted by each label's accrued discount, not on the conditional probability that plan task
   2.4 names; the rule that maximises from each state under the posterior is not time-consistent.
   Plan Section 5.7 and task 5.3 should say which belief the process of the AI player carries
   (question AG3).
4. **L3 names `S.withMemory`.** With a chance draw it is well-formed only for one memory
   (`GameSig.withMemory_not_wf`, task 2.6); the test is run with `withMemoryFor`. L3's text can
   name `withMemoryFor` once ruling 76's batch has moved it to the core.
5. **Route A sees the pre-event state.** `writeMem`, its update `other` and `MemRule.pol` see
   the pre-event state, not the source, as the sensor of task 2.5 does (`notes/mind.md`, Section
   7.3, item 3); a belief written by the action is exact only under `DrawKeeps`.
6. **`notes/what-belongs-where.md`, the row on utility.** It says that the value of task 2.4
   "today takes its discount from the game form"; the form has no discount weight now (the core
   reads waits through `EventGameForm.weight`). The row's direction, the discount inside the
   goal, is what this note does.

*Phase 2.* Finding 1 is resolved by ruling 85 (a). Finding 2 stands: the trial states
`finDistDecEq`, by the entries, a candidate for the core. Findings 3 to 5 stand; finding 6 is
resolved, the row of `notes/what-belongs-where.md` is updated. New:

7. **C1b is not `IsTilted` and does not respect meanings** (Section 6.5 expected `IsTilted`):
   the joint step reads the world component, which the meaning forgets; from a joint belief at
   another world state it gives the zero measure. It holds along the states C1b reaches in one round
   (kernel), so its values agree, but by evaluation, not by the congruence lemmas.
8. **The belief form reads the normalised meaning** in its predictive law and its final value;
   otherwise the reduction fails at memories whose meaning does not have mass one. The reduction
   needs non-negative data.
9. **Route A needs a clamp.** `MemRule.OnMenu` asks legality at every memory, so the rule clamps
   the written belief onto `mems`; at the states route M reaches the clamp never acts.
10. **`plainRule` needs the posterior somewhere.** The example's world records the last hint
    after an `ask`, so that the posterior is a function of the world state (`postOf`, equal to
    `postFilter`'s memory along the reachable states, kernel, n = 1). With `postFilter`,
    `beliefPolicy` is the predictive law of ruling 89 (b).
11. **The kernel's limit is memory.** At n = 8 every carrier fails; C0 fails at n = 4.

## 10. Answers of 14 December 2026 (ruling 86)

Added on 14 December 2026, before the trial files of phase 2 (plan rule 35). The user answered
AG1 by ruling 86 (a) (option (a)), AG3 by ruling 86 (b) (option (c)), and delegated AG2, for
which the main session took option (a) (ruling 86 (c)). This section says what changes in
Sections 2, 3, 4.5, 5.3, 6 and 9; where it differs from them, it prevails. Sections 0 to 9 keep
their phase-1 text.

### 10.1 AG1: the human's own discount is any weight on laws

No change to Section 3.2: `UtilMeaning.disc : D → K` is any weight on laws of waits, for laws of
any type; exponential discounting is the named property `ExpAt` (the finite family) or
`LaplaceAt` (Mathlib's laws), asked only by the statements that need it
(`utilWeight_unitWeight`, for the sub-probability lemmas of the core). One rate for all labels of
a human (option (c)) is not a law, so the waits tilt the belief, as in the example.

### 10.2 AG3: two candidate updating rules, and which value each goes with

Both rules are candidate updating rules of the AI player (ruling 54); neither is preferred.

- **The tilted rule** `tiltStep` (Section 6.3): reweight by the likelihood, the weight of the
  wait and the stopping factor of each label, then normalise. Its carriers are C0, C1a and C1b
  (`histFilter`, `tiltFilter`, `jointFilter`); C0 and C1a are `IsTilted`, C1b only along the
  states it reaches (kernel, one round; phase 2: Section 9, finding 7). It goes with **the value
  from the start**: the value of the belief form under the tilted belief is the mean, over the
  meaning of the memory, of the per-label values (`beliefValue_eq_mean`, proved,
  `SafeAgents/CIRL/BeliefMean.lean`), so a rule that is best for this value at the start stays best
  at the later states that it reaches (time-consistent; by hand, no theorem).
- **The posterior rule** `cirlStep` (Section 2): reweight by the likelihood only, then normalise;
  the conditional probability of the label given what r has perceived (`IsUtilBelief`,
  `cirlStep_exact`, `cirlStep_exact_rule`, proved). Its carrier is `postFilter` (a `FinDist` in the
  shape of the prior). It goes with **the value from each state**: at a state z with the posterior
  b, the mean over b of the per-label values from z (`meanValue`). Where the labels discount
  differently a rule that maximises this at every state is not time-consistent (Section 3.3; the
  example, Section 6.4).

*When the two beliefs, or the two values, agree* **[Lean]** (`Trial/CIRL/VersionsBelief*.lean`; 26
December 2026). If at each move the discount times the stopping factor is the same number for all
labels, and not 0, then both rules give the same belief (`foldl_tiltStep_eq`,
`tiltFilter_eq_postFilter`); for the number 0 the tilted belief is empty
(`not_sameWeightSameBelief`). Now let the value be read from the posterior. It is the mean of the
per-label values if, at each move that can come next, this number is alike for all labels that are
possible after the move (`right_of_alike`); it may depend on the move, and may be 0. If the state
after a move tells which move it was, and no discount is 0, then this is also necessary for the
value to be right for all rewards and all values of the ends (`right_iff_alike`). Without the first
of these two conditions the errors of two moves can cancel (`not_rightOnlyIfAlike`).

*Wishes that change* **[Lean]** (`Trial/CIRL/VersionsWishes.lean`; 26 December 2026). Above, the
label never changes. Let moves change what the principal wants, and let a move count by the wish
that holds before it. A filter that predicts with these moves is then right about the present wish
(`present_label_exact`), and values follow step by step from this belief if discount times factor
shows in the perception (`labelValue_belief_step`). In an example the robot can talk the principal
into another wish. It gains by the wish at the end, 3/4 against 1/2, and loses by the wish at the
start, 0 against 1/2 (`Talked.talk_gains`, `Talked.talk_loses`).

*Both choose their rules together* **[Lean]** (`Trial/CIRL/VersionsTeam*.lean`; 26 December 2026).
Above, the principal's rule is given. Let principal and robot choose both rules before the play,
with one reward. If neither of them meets the same information twice in a play, a best pair of rules
exists; it needs no lots, nothing with lots is better (`exists_best_rules`), and each rule is a best
answer to the other (`best_answers`). If someone does meet the same information twice, lots can be
better: a driver who does not know which of two crossings they are at gets 4/3 with lots, and at
most 1 without (`not_LotsNeverBetter`). In another example the principal of every best pair presses
the less comfortable button for one of two wishes, to show it (`Shown.best_pair_shows`); against a
robot that does not read the button they never do (`Shown.comfortable_if_fixed`).

*Time as a sign* **[Lean]** (`Trial/CIRL/VersionsHesitate.lean`; 26 December 2026). Let waiting be
an action in short steps, and let the principal act with a rate `λ_θ` that depends on the wish. For
steps that become short, the belief after an act at the time `t` tends to the one with weights
`p(θ) λ_θ e^(−λ_θ t)` (`tendsto_belief`). With the rates 1 and 2 and even chances at first, the
second wish has the chance 2/3 after an act at time 0, and 1/3 after the same act at time `ln 4`
(`two_rates`).

The decision rules of the example are `tiltRule` (reads the tilted belief) and `plainRule` (reads
the posterior); both are candidates. Which result of plan task 5.3 uses which rule is the plan's
text (ruling 86 (b)); the trial states, for each statement, which rule it is about.

### 10.3 AG2: the bars as written

L1 is refuted by one of F1 to F4 of Section 4.5; L3 is refuted if more than three statements of
the new files need class C or D of Section 5.3. The counts are filled in Sections 4.4 and 5.3
after the files have been written, by the search described there and by hand; the files are not
changed to meet the bars.

### 10.4 What else has changed since phase 1

- `GameSig.withMemoryFor`, its lemma `withMemoryFor_menu_length` and `Move.forgetMem` are in the
  core (`SafeAgents/Core/Fin.lean`, ruling 76); route A imports them from there. Finding 4 stays
  a line for the plan: L3's text can name `withMemoryFor`.
- The record is generic in the type of laws (ruling 85 (a)): `HumanModel.aimed` takes a form
  `EventGameForm S X K D`, so finding 1 is resolved and `Assist.closed` is `H.aimed`.
- `reachableStates` is the kernel-evaluable listing by rank (ruling 76), so the kernel checks of
  Section 6.4 list the states with it where the states have decidable equality.

## 11. Optimal finite-horizon rules on hidden-state beliefs (2 January 2027)

**Question.** Can the sophisticated hidden-belief recursion `Mind.sophV` be optimised over finite
action menus, and which belief-based rules does the pure argmax rule dominate? **Answer.** Yes,
for every finite horizon over an ordered field: a pure argmax rule `optRule` is a legal menu
policy and its value `optV` is the greatest among all belief-based rules that satisfy
`MenuPolicy` at every belief, label and action-value function, including every fixed menu-legal
procedure. Writing `optQ` for the action value,

    Q*(b,e,β,a) = c(b,e,β,a) + E_{ω ~ predObs(b,e,β,a)} [V*(U(b,ω))],

and `V*` is the `normalise(b) bind pre` expectation of `max_{a ∈ menu(p)} Q*` at `r`'s moves and
of the policy expectation of `V*` at the other movers, with value `0` at horizon zero and on an
empty menu (`optV_zero`, `optV_succ`). The hypotheses are `Field K`, `LinearOrder K`,
`IsStrictOrderedRing K`; arbitrary state, observation and waiting-law types; non-negative draw,
action and landing laws; a non-negativity-preserving belief update; and a non-negative initial
belief. The comparison class consists of rules
`FinDist K X → S.E → S.B → (S.A → K) → FinDist K S.A`; no rank law or event-game well-formedness
is needed for this algebraic dynamic-programming theorem.

**Path law.** `Trial/CIRL/HiddenWorldPath.lean` proves that for the own-action Bayes update, a
sensor satisfying `Mind.SeesOwnPlay`, a well-formed form, a policy at the draws and a point-mass
start, the finite-horizon `optV` (for a horizon at least the start rank) equals the expected
own-move cost of its induced procedure under the library's complete path law on `Mind.withMind`;
this is the attained greatest path-law value among all fixed menu-legal belief procedures.

**Scope.** Arbitrary history-dependent policies, infinite horizons (or horizons below the start
rank), update rules or sensors other than `ownInput r dec bayes` with `SeesOwnPlay`, and general
different-model exchange, messages, several principals and changing labels remain open. *Names:*
`isGreatest_optV`, `sophV_le_optV`, `sophFixed_le_optV`, `optV_zero`, `optV_succ`, `optRule`,
`optQ`, `isGreatest_optV_fixedPathValue`, `fixedValue_eq_pathLaw`, `optV_eq_fixedPathValue`,
`fixedPathValue_le_optV`.

## References

- Hadfield-Menell, D., Dragan, A., Abbeel, P. and Russell, S. (2016) 'Cooperative inverse
  reinforcement learning', *Advances in Neural Information Processing Systems 29*.
  arXiv:1606.03137. <https://doi.org/10.48550/arXiv.1606.03137>
