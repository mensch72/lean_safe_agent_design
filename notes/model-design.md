# Models after the rulings of 3 and 4 December 2026: specification

Status: a specification for the user's review (plan Section 8.7, rule 35: specification before
code). Nothing in it is applied: no Lean file, no decision text of `plan.md` and no entry of
`DECISIONS.md` is changed by this note. It makes exact what `what-belongs-where.md` records: the
user's rulings 1 to 11 of that note, the accepted design for time, and the answers to its four
questions (B9 to B12 of `questions.md`). The batch that applies it is listed in Section 8 and
starts only after the review.

How to read it.

- Each section first says, in mathematics and plain words, what is to be defined and what each
  statement says; then it gives the Lean shape as signatures; then it says what changes in the
  existing files. The Lean code in this note is text. None of it has been compiled.
- "Today" is commit `0785818`. "Plan n" is line n of `plan.md` at that commit.
- Marks. **[checked]**: the statement was verified by a second route, which is named (a
  numerical check, exact arithmetic on an example, or a comparison with the code).
  **[one route]**: derived by hand once and not checked otherwise. A design statement without a
  mark is a proposal.
- Notation: K the scalars; S a signature (`GameSig`); X the states; G an event game form; x a
  state; (e, y) a draw, that is an event type and a pre-event state; a an action.

## 0. Whose model: who holds what (rulings 9 to 11)

- **Each robot has its own models.** A robot has its own hierarchy of world models and, with it,
  its own goal sets for the humans, its own set of relevant humans and its own belief about
  human behaviour. The joint policies of Section 4 (the policy conditioned on a goal of h, and
  π_H) are such a belief. They are not facts of the world.
- **The analyst's finest model stands for reality.** In it all of these are attributes of that
  robot's state. The plan says this already of the world models, provisionally under decision 14:
  "Each AI player has its own hierarchical model, with its own levels, maps and priors, stored in
  its state as a model code with a meaning map" (plan Section 5.10, "The AI players' own
  models"), and extension point A of plan Section 5.11 is the device, a model code with a meaning
  map. Ruling 9 says the same of goal sets, relevant humans and beliefs about behaviour. How a
  record is stored in a robot's state is the work of Stages 5 and 6 and is not designed here.
- **The humans' actual behaviour** is part of the analyst's finest model. The requirement
  "uncorrelated at the finest level" (Section 4.5) is about that model and about no other.
- **A modeller** is a robot, or the analyst when the analyst evaluates a metric. A metric is a
  function of one modeller's model and of the metric's own parameters. The model may be the
  modeller's whole hierarchy of world models, with that modeller's goal sets, relevant humans and
  belief about behaviour (ruling 10). A metric that reads one level is the special case, and it
  is the only case that this specification covers (Section 6). The analyst who evaluates a
  metric is the same construction with the analyst in the modeller's place.
- **Each robot has its own decision procedure** (ruling 10). It determines the robot's policy
  and may combine several metrics. Decision rules are plug-ins already (plan Section 5.1, design
  principle 8). The review's reading, to be corrected if wrong: the metrics that a robot uses,
  and hence their parameters (the exponents, ω, γ), are per robot as well (Section 9.2).
- **No model is assumed to be total** (ruling 11). A robot's models may be of partial scope and
  overlap only in parts of reality; a robot has typically an almost global, coarse model and
  finer, narrower ones, which are updated. No hierarchy is designed in this note. Section 6.4
  checks that the single-level design permits one.
- **Consequence for the types.** No type below presupposes one record per world. A record of
  Section 5 is a value over a signature and a state type, and any number of such records can
  stand beside one game form. The single-level trial and the first domain have one robot and
  consider one modeller, hence one record; this is why one record beside the game form suffices
  there.
- **"Shared"** is used in this note of code only: a type that lives in a module common to the
  libraries `Power`, `CIRL`, `Steerability` and later `Responsibility` (ruling 8). It never means
  one model common to all agents.

## 1. World model: time

### 1.1 The rulings

- An event game form has no discount weight, and a world model has no discount rate (rulings 1
  and 7). A discount factor is a parameter of a metric (ruling 2).
- How long a step takes follows from when the next event occurs. That is governed by event rates
  that depend on the continuous state, and by events that a state triggers for sure (the user, 4
  December 2026).
- A discrete model is a summary of a finer continuous model. Its laws of waiting times must
  therefore fit the true laws sufficiently well (the user, 4 December 2026).
- The general family is the race with sums and mixtures. It is specialised later where necessary
  (the user, 4 December 2026).

### 1.2 The race

Setting. At a state there are clocks i = 1, …, k with rates λ_i > 0, and possibly one event that
the state triggers for sure after the time c. The clocks are independent and exponential. Write
Λ = Σ_i λ_i. The first clock rings at a time that is exponential with the rate Λ, and it is clock i
with probability λ_i/Λ, whatever the time. So the waiting time is

D = min(Exp(Λ), c).

Write s = e^(−Λc), the probability that no clock rings before c, and g = e^(−ωc), the factor that a
metric with the discount rate ω gives to the fixed time c.

Derivation.

1. The triggered event comes with probability P(Exp(Λ) > c) = s. Its waiting time is exactly c,
   so its factor is g.
2. Clock i comes first with probability (λ_i/Λ)(1 − s). Given that a clock comes first, the
   waiting time has the density Λ e^(−Λt)/(1 − s) on [0, c), the same for every i.
3. E[e^(−ωD); a clock first] = ∫₀^c Λ e^(−(Λ+ω)t) dt = Λ/(Λ + ω) · (1 − s g). Divided by 1 − s,
   the conditional factor of a clock event is

   Λ/(Λ + ω) · (1 − s g)/(1 − s).

4. In total E[e^(−ωD)] = s g + Λ (1 − s g)/(Λ + ω) = (Λ + ω s g)/(Λ + ω).
5. The discounted length of the step is E[∫₀^D e^(−ωt) dt] = (1 − E[e^(−ωD)])/ω
   = (1 − s g)/(Λ + ω).
6. Without discounting the length is the mean, E[D] = (1 − s)/Λ. Given that a clock comes
   first, the mean is 1/Λ − c s/(1 − s).

Limits, as checks.

- c → ∞ (no triggered event): s → 0; the conditional factor is Λ/(Λ + ω), the total is the same,
  and the length is 1/(Λ + ω).
- Λ → 0 (no clock): s → 1; the triggered event comes for sure with the factor g, and the length
  is (1 − g)/ω.
- ω = 0 (no discounting): g = 1; every factor is 1, the total is 1, and the length in item 5
  tends to the mean of item 6.

**[checked]** Items 3 to 6 were compared with numerical integration at three parameter triples
(agreement to nine digits), and items 1 to 3 with a simulation of a race of two clocks and a
constant (400 000 draws; probabilities and conditional factors agree to three digits; the two
clocks have the same conditional factor).

### 1.3 The family, as a normal form

What a race contributes. In a race the waiting time and the next draw are dependent, so the law
of the waiting time is attached to the draw (x; e, y), not to the state. Given the draw, the wait
is one of three things:

- **n time units**: a fixed time, n times the time unit u of the model (the triggered event);
- **a clock of rate Λ**: an exponential time (a clock event where nothing is triggered);
- **a clock of rate Λ cut off before n time units, with survival probability s**: an exponential
  time, given that it is shorter than n units (a clock event that came before the triggered one);
  s is the probability that the clock does not ring within the n units. The model states s as a
  number, since a field has no exponential.

These are the *pieces*. A **law of a waiting time** is a finite mixture of finite sequences of
pieces: with the listed probabilities one of the sequences is taken, and its pieces are waited
for one after another, independently. The empty sequence is "no wait".

```lean
/-- one piece of a waiting time -/
inductive WaitPiece (K : Type) : Type
  /-- exactly `n` time units -/
  | units (n : ℕ)
  /-- a clock of rate `rate` -/
  | clock (rate : K)
  /-- a clock of rate `rate`, given that it rings before `n` time units; `surv` is the
  probability that it does not -/
  | cut (rate : K) (n : ℕ) (surv : K)

/-- the law of a waiting time: a finite mixture of finite sequences of pieces -/
abbrev WaitLaw (K : Type) : Type := FinDist K (List (WaitPiece K))
```

**[checked]** `FinDist K α` is the weighted-list type of the core (a structure with the one field
`entries : List (α × K)`, `SafeAgents/Core/Dist/FinDist.lean`). It asks nothing of `α`, and
`pure`, `bind`, `map`, `mapK`, `expect`, `IsProb` and `Charges` exist for it. The abbreviation is
usable as it stands.

The operations, and what the statements about them say.

```lean
namespace WaitLaw
/-- no wait -/
def none [One K] : WaitLaw K := FinDist.pure []
/-- exactly `n` time units -/
def units [One K] (n : ℕ) : WaitLaw K := FinDist.pure [WaitPiece.units n]
/-- one after another: the sum of two independent waits -/
def seq [Mul K] (l₁ l₂ : WaitLaw K) : WaitLaw K := l₁.bind fun p => l₂.map fun q => p ++ q
/-- one or the other: a finite mixture -/
def mix [Mul K] {ι : Type} (d : FinDist K ι) (l : ι → WaitLaw K) : WaitLaw K := d.bind l
/-- change of scalars: the weights of the mixture, and the scalars inside the pieces -/
def mapK {L : Type} (φ : K → L) (l : WaitLaw K) : WaitLaw L :=
  (l.map (List.map (WaitPiece.mapK φ))).mapK φ
end WaitLaw

/-- the laws of a piece -/
def WaitPiece.WF [Zero K] [One K] [LT K] : WaitPiece K → Prop
  | .units _ => True
  | .clock Λ => 0 < Λ
  | .cut Λ n s => 0 < Λ ∧ 0 < n ∧ 0 < s ∧ s < 1

/-- the laws of a law of a waiting time: a probability over sequences of lawful pieces -/
def WaitLaw.WF (l : WaitLaw K) : Prop :=
  l.IsProb ∧ ∀ ps, l.Charges ps → ∀ p ∈ ps, p.WF
```

- *Closure under "one after another".* `seq` of two well-formed laws is well-formed, and a weight
  function that is multiplicative (Section 1.5) gives it the product of the two weights.
- *Closure under "one or the other".* `mix d l` is well-formed if d is a probability and every
  charged `l i` is well-formed, and a multiplicative weight function gives it the average of the
  weights.
- *The normal form.* A sum of mixtures is a mixture of sums. So the laws that are built from
  single pieces by sums and mixtures are exactly the finite mixtures of finite sequences, which
  is the type above.
- *How a race is written.* A state with a race lists the triggered draw with the weight s and the
  law `units n`, and the draw of clock i with the weight (λ_i/Λ)(1 − s) and the law
  `pure [cut Λ n s]`. Without a triggered event the weights are λ_i/Λ and the law is
  `pure [clock Λ]`. The number s then occurs twice, as a weight in `pre` and inside the pieces.
  That the two agree is a property of a state that is one race. It is not a law of the type,
  because it is lost under sums and mixtures.
- *Summaries.* **[one route]** When states are eliminated, a coarse step stands for several fine
  steps. Given the fine path, the fine waits are independent, each with the law of its draw. So
  the wait of a coarse draw is the mixture, over the fine paths that end in it, of the `seq` of
  their waits, with the conditional probabilities of the paths as weights (which needs division).
  The family is closed under the framework's own way of making a summary.
- *A rate that changes during the wait* is covered: with the rate λ₁ during the first n units and
  λ₂ afterwards, the law is the mixture of `[cut λ₁ n s₁]` with the weight 1 − s₁ and of
  `[units n, clock λ₂]` with the weight s₁.
- *What the family does not contain.* The race of two composite laws, for example the minimum of
  a sum of two clocks and a fixed time, is in general not in the family. It would be needed for a
  product of two models that run in continuous time without common steps. The products of the
  plan are of models with common steps (Section 1.6), so this is left for "where necessary".
- Fixed times are whole numbers of one time unit. Models with fixed times that have no common
  unit are not covered.

### 1.4 The world model's side: the field `hold`

```lean
structure EventGameForm (S : GameSig) (X : Type) (K : Type) where
  info : S.M → X → S.B
  /-- the law of the next draw; no listed draw means terminal -/
  pre : X → FinDist K (S.E × X)
  /-- the law of the waiting time at `x`, given that the next draw is `(e, y)` -/
  hold : X → S.E → X → WaitLaw K
  land : S.E → X → S.A → FinDist K X
  wp : S.E → X → Bool
  rank : X → ℕ
```

- The type parameter `Rate` and the fields `disc` and `occ` go. There is no type parameter in
  their place: the laws of waiting times have the one type `WaitLaw K`.
- Well-formedness. The clauses `disc_unit` and `occ_nonneg` go. One clause comes, and like every
  clause about a transition it speaks of charged draws only:

  ```lean
  hold_wf : ∀ x p, (G.pre x).Charges p → (G.hold x p.1 p.2).WF
  ```

  The checker `wfB` loses `[Enum Rate]` and gets a Boolean form of `WaitLaw.WF`, which needs the
  linear order on K that `wfB` already asks for.
- Sub-moves take no time. The named predicate is stated on `hold`:

  ```lean
  def InstantSubmoves [Zero K] [One K] : Prop :=
    ∀ m, G.IsMove m → G.wp m.e m.y = false →
      ∀ p, (G.pre m.dst).Charges p → p.2 = m.dst ∧ G.hold m.dst p.1 p.2 = WaitLaw.none
  ```

- Change of scalars: `(G.mapK φ).hold x e y = (G.hold x e y).mapK φ`. Well-formedness transfers
  along a strictly monotone ring homomorphism, as today (`wf_mapK_iff`).
- `occ` is dropped without a successor in the world model. **[checked]** No definition reads it
  today: a search finds it in the structure, in `WF`, in `wfB`, in `mapK` and in the toy model
  only. What it stood for, the discounted length of a step, is derived on the metric's side
  (Section 1.5).
- Two of the three limits recorded under L4 (`DECISIONS.md`, "Per-agent rates and random holding
  times") disappear, because the law of the wait is now stored. A model no longer lists the
  rates that a metric uses: each metric computes its weight at its own rate, also at the
  multiples of a rate that the moment recursion of LP needs for ρ ≥ 2. And the length of a step
  is determined by the stored law. The third limit stays: only exponential discounting.
- The named property `DeterministicHolding` that L4 announces becomes definable: every charged
  law is a point mass on a sequence of pieces `units n`.

### 1.5 The metric's side: weight functions

A metric that discounts brings a **weight function** δ, which gives every law of a waiting time
a scalar: the expected discount over that wait. The linear machinery takes δ where it takes a
rate today. Everything else about δ is a hypothesis of the statements that need it.

```lean
/-- the weight of `δ` lies in `[0, 1]` at every charged draw of `G` -/
def EventGameForm.UnitWeight (G : EventGameForm S X K) (δ : WaitLaw K → K) : Prop :=
  ∀ x p, (G.pre x).Charges p →
    0 ≤ δ (G.hold x p.1 p.2) ∧ δ (G.hold x p.1 p.2) ≤ 1

/-- the weight function with the weight `w` for each piece: products along a sequence,
averages over a mixture -/
def WaitLaw.weightOf [CommSemiring K] (w : WaitPiece K → K) (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map w).prod

/-- the standard weight of a piece, for a discount rate `ω` and a factor `γ` per time unit -/
def WaitPiece.discount [Field K] (ω γ : K) : WaitPiece K → K
  | .units n => γ ^ n
  | .clock Λ => Λ / (Λ + ω)
  | .cut Λ n s => Λ / (Λ + ω) * ((1 - s * γ ^ n) / (1 - s))

/-- the standard weight function -/
def WaitLaw.discount [Field K] (ω γ : K) : WaitLaw K → K :=
  WaitLaw.weightOf (WaitPiece.discount ω γ)
```

- *What the old rate becomes.* Every definition that takes `ω : Rate` today takes
  `δ : WaitLaw K → K` (the table of Section 1.7). `preAt δ x` reweights the draw p of `pre x` by
  `δ (G.hold x p.1 p.2)`. A metric with a discount rate ω and a factor γ per time unit passes
  `WaitLaw.discount ω γ`. No discounting is `fun _ => 1`.
- *Where the hypotheses enter.* `UnitWeight` takes the place of the clause `disc_unit` in the
  lemmas that bound a discounted kernel (`moveLawAt_isSubProb` and what follows from it). A
  weight function is **multiplicative** if it is `weightOf w` for some w; the closure statements
  of Section 1.3 are about such functions. `δ WaitLaw.none = 1` is what makes a sub-move
  undiscounted; it holds for every multiplicative δ.
- *The standard weight is the formula of Section 1.2.* Per piece: γ^n for n time units;
  Λ/(Λ + ω) for a clock; Λ/(Λ + ω) · (1 − s γ^n)/(1 − s) for a cut clock. The weights are
  multiplied along a sequence and averaged over a mixture. Over the real numbers, with
  γ = e^(−ωu) and s = e^(−Λnu), this is E[e^(−ωD)] of the law. That statement belongs to the
  measurable layer (Stage 7), where a law gets its denotation as a probability measure on times.
- *Statements about the standard weight.*
  - With ω = 0 and γ = 1 it is 1 on every well-formed law.
  - With 0 ≤ ω and 0 ≤ γ ≤ 1 it is not negative on well-formed laws, and at most 1 on pieces
    `units` and `clock`.
  - **A cut clock needs a condition.** For a well-formed piece `cut Λ n s` the weight is at most 1
    exactly if Λ s (1 − γ^n) ≤ ω (1 − s). **[checked]** The condition holds for the exact values
    γ = e^(−ωu), s = e^(−Λnu) (from 1 − e^(−a) ≤ a ≤ e^a − 1; also checked numerically), and it
    can fail for numbers that do not fit together: Λ = 1, ω = 1/10, n = 1, s = 9/10, γ = 1/2
    give the weight 5 (exact arithmetic). So for a model with cut clocks `UnitWeight` is a real
    hypothesis, which links the numbers of the world model to those of the metric. It is
    decidable on a finite model.
  - Change of scalars: `(l.mapK φ).discount (φ ω) (φ γ) = φ (l.discount ω γ)` for a homomorphism
    φ of fields.
- *The discounted length*, which `occ` was to hold. For ω ≠ 0 the discounted length of a wait
  with the weight d is (1 − d)/ω. **[checked]** Along a sequence the lengths add up with the
  earlier weights as factors, ℓ = Σ_i (∏_{j<i} d_j) ℓ_i, which is (1 − ∏_j d_j)/ω by telescoping
  (exact arithmetic on an example); for one race the average over its draws is the
  (1 − s g)/(Λ + ω) of Section 1.2. The length of a step from x is the average of the lengths of
  its draws:

  ```lean
  def WaitLaw.length [Field K] (ω γ : K) (l : WaitLaw K) : K := (1 - l.discount ω γ) / ω
  def EventGameForm.stepLength [Field K] (G : EventGameForm S X K) (ω γ : K) (x : X) : K :=
    (G.pre x).expect fun p => (G.hold x p.1 p.2).length ω γ
  ```

  For one time unit this is (1 − γ)/ω, the κ of plan Section 5.6. For ω = 0 the length is the
  mean duration, a second function, which takes the time unit u as a scalar: n u for n units,
  1/Λ for a clock, 1/Λ − n u s/(1 − s) for a cut clock; sums along a sequence, averages over a
  mixture.
- *Which scalars.*

| What | Scalars needed |
|---|---|
| `hold`, its laws, the path law | an ordered semiring, as today |
| weights of laws made of time units only (γ^n) | a commutative semiring |
| weights of laws with clocks; conditional mixtures in a summary | a field |
| discounted length | a field and ω ≠ 0; the mean duration: a field and the time unit as a scalar |
| exactness of a model with clocks and fixed times together | a field that contains e^(−Λnu) and e^(−ωu), so the real numbers |

- *The honest limit.* Over the rational numbers a model with clocks only is exact (Λ and ω are
  rational, and so is Λ/(Λ + ω)), and so is a model with fixed times only (γ is rational). A
  model with both is an approximation over the rational numbers: s and γ stand for values of
  the exponential function, and the numbers chosen for them must at least satisfy the condition
  above.
- A metric brings ω and γ as two numbers. That γ = e^(−ω u) is a relation which can be stated
  over the real numbers only. Different metrics bring different pairs (ω_h and γ_h for a human,
  ω_r and γ_r for a robot); nothing of this is in a model.
- The terminal hazard. "The count with the hazard is the count at the discount rate ω_h + λ_∂"
  (plan decision 11) becomes a statement that can be written down: the count in the model with
  the hazard, under `discount ω γ`, equals the count in the model without it, under
  `discount (ω + λ) (γ σ)`, where σ is the survival probability of the hazard over one time unit.
  **[one route]**

### 1.6 The first domain, and products

- In the first domain the first move of a round takes one time unit, and the sub-moves take no
  time. `SyncForm.toGame` loses its arguments `factor` and `mass`:

  ```lean
  hold := fun x _ _ =>
    match x with
    | .round _ => WaitLaw.units 1
    | .mid _ _ _ => WaitLaw.none
  ```

  `toGame_wf` loses its two hypotheses on `factor` and `mass`. The sentences "the models carry
  no durations" (plan 875) and "carries no time data" (plan 3557) are corrected: a model of
  the first domain carries durations, and it carries no discount factor.
- The predicate `IsSync` gets two clauses, in the place where it now says that no clause speaks
  of discount weights:

  ```lean
  hold_round : ∀ x p, (G.pre x).Charges p → stage x = 0 → G.hold x p.1 p.2 = WaitLaw.units 1
  hold_sub : ∀ x p, (G.pre x).Charges p → stage x ≠ 0 → G.hold x p.1 p.2 = WaitLaw.none
  ```

- The product of two game forms with synchronous rounds takes the waiting times of its first
  component, `hold := fun x e y => G₁.hold x.1 e.1 y.1`.
- **[checked]** against the definitions of `syncProd` and `IsSync`, not compiled: the claim of the
  review note that the waits of the two components agree move by move is true, and it needs
  less than the same time horizon. The product has a draw only at pairs of states with the same
  stage, and by the two clauses the wait of a member of the first domain is a function of the
  stage alone. So at every charged draw of the product the two components have the same law,
  and nothing is left to choose. (The same time horizon is needed for another statement: both
  components stop together.)
- **[one route]** The statement of independence, `IsSync.prod_nextWaypointAt`, changes. Today
  it is stated at a rate at which neither component is discounted (hypotheses `hd₁`, `hd₂`).
  The reason was hidden by the old design: one round of the product takes one time unit, not
  two, so with discounting the kernel of the product carries the factor of one unit once, and
  the product of the two kernels carries it twice. The statement is therefore made without
  discounting (δ = `fun _ => 1`) and without the two hypotheses. With a multiplicative δ, the
  kernel of the product is `δ (WaitLaw.units 1)` times the product of the two undiscounted
  kernels.

### 1.7 Every definition that takes the rate through the game form

"σ" is a policy that reads the pre-event state (Section 4.3); where Section 4 is not adopted,
read "π : Profile S K". "hδ" is `G.UnitWeight δ`.

| Declaration (today) | After |
|---|---|
| `EventGameForm S X Rate K`; fields `disc`, `occ` | `EventGameForm S X K`; field `hold` |
| `WF.disc_unit`, `WF.occ_nonneg`; `wfB`, `wfB_iff` and the instance with `[Enum Rate]` | `WF.hold_wf`; the checker without `[Enum Rate]` |
| `InstantSubmoves` (through `disc = 1`) | stated on `hold` (Section 1.4) |
| `preAt ω x` | `preAt δ x`: reweights the draw p by `δ (G.hold x p.1 p.2)` |
| `moveLawAt ω π x`, `stepAt ω π` | `moveLawAt δ σ x`, `stepAt δ σ` |
| `moveLawAt_isSubProb`, `stepAt_isSubProb`, `stepAt_toFinsupp_isSubProb` (from `hG.disc_unit`) | the same with the hypothesis hδ |
| `moveLawAt_updateGroup`, `stepAt_updateGroup`, `stepAt_update`, `moveLawAt_charges` | ω becomes δ; no hypothesis on δ |
| `Staged.linear G ω π cm κ cont`, `Staged.linear_local`, `linConst`, `linKernel`, `linValue`, `linKernel_rankDecreasing`, `linValue_eq`, `Staged.linear_step`, `Staged.linear_value` | ω becomes δ; no hypothesis on δ |
| `mapK`, `wf_mapK_iff` | `hold` is mapped by `WaitLaw.mapK`; same hypothesis on φ |
| `preAt_mapK`, `moveLawAt_mapK`, `stepAt_mapK`, `linValue_mapK`, `Staged.linear_withChoice_step_mapK` | a weight function δ on K and one, δ′, on L, with `∀ l, δ′ (l.mapK φ) = φ (δ l)`; the standard weight satisfies it |
| new | `moveLawAt (fun _ => 1) σ x` denotes `moveLaw σ x`; the same for `stepAt` and `step` |
| `Metrics/Goals.lean`: `gacBelow`, `gac`, `gacKernel`, `gacStaged`, `gacTable`, `gacMinOver`, `gacMaxOver`, `gacChoiceTable`, `seqKernel`, `seqCap`, `capability`, with `gacBelow_eq`, `gac_eq_paper`, `gacStaged_local`, `gacStaged_value`, `gac_eq_table`, the two table lemmas of the choice versions, `gacChoice_value_eq`, `seqCap_eq_table`, `seqKernel_rankDecreasing`, `seqSolve_eq` | ω becomes δ in all of them; the statements keep their form (`gac_eq_paper` with `stepAt δ σ`) |
| `gac_mapK`, `gacChoice_mapK`, `gacMinOver_mapK`, `gacMaxOver_mapK`, `seqCap_mapK`, `capability_mapK` | with δ, δ′ and the hypothesis that links them |
| `Bridges/Mathlib.lean`: `stepAtPMF G hG hπ ω` | `stepAtPMF G hG hδ hσ δ` |
| `Examples/Toy.lean`: `disc` (9/10; 1 for the human's sub-move), `occ`; the values at the rate `()` | `hold` (`units 1`; `none` for the human's sub-move); the same values under `WaitLaw.discount 0 (9/10)` |
| `Trial/Power/Waypoints.lean`: `nextWaypointAt ω π`, `nextWaypointAt_eq` | `nextWaypointAt δ σ`; the same equation |
| `Trial/Power/Sync.lean`: `toGame F factor mass`; `toGame_wf`, `toGame_instantSubmoves`, `toGame_waypointBeforeEnd`, `toGame_isSync`, `toGame_inSyncDomain` | `toGame F`; no hypotheses on `factor` and `mass` |
| `toGame_nextWaypointAt` (the factor `factor ω`) | for δ with `δ WaitLaw.none = 1`: the factor `δ (WaitLaw.units 1)` |
| `Trial/Power/Operations.lean`: `syncProd` (`disc`, `occ` of the first component); `IsSync.prod_nextWaypointAt` | `hold` of the first component, with the agreement of Section 1.6; the statement without discounting |

Counted by a script on the signatures: 27 declarations of `Core/Fin.lean`, 28 of
`Metrics/Goals.lean`, one of `Bridges/Mathlib.lean`, 2 of `Waypoints.lean`, 7 of `Sync.lean` and
one of `Operations.lean` name a rate. Every other declaration over an event game form changes
only in that the type loses the parameter `Rate`.

## 2. World model: the importance measure Ψ

### 2.1 What is settled

Ψ says how much a region of states matters. It is the analyst's choice and a feature of the world
model (the answer to question 2). With ruling 9 this holds of every world model of every
modeller: each has its own Ψ, on its own states. (Plan Section 5.10 lists Ψ among the labels of
the common vocabulary, to which each model gives its own meaning.)

### 2.2 Mathematics

In a finite model Ψ is a finite measure on the states: a weight Ψ({x}) ≥ 0 for each state, and
Ψ(A) = Σ_{x ∈ A} Ψ({x}) for a set A of states. It is not a probability.

- *It adds up when states are merged.* If a map p from the states X to the states Y of a coarser
  model merges states, the coarser model has the image measure: Ψ′(B) = Ψ(p⁻¹ B) for every set B
  of coarse states. In particular the weight of a merged state is the sum of the weights of its
  parts.
- The product of two models has the product measure.

### 2.3 The type of the datum

Recommended: a weighted list, `FinDist K X`, the data form of a finite measure in the core (L1).

- Ψ(A) is `(Ψ.filter A).mass` for `A : X → Bool`; the weight of a state is `Ψ.toFinsupp x`.
- Merging is `Ψ.map p`, and the statement that Ψ adds up is one equation of denotations:

  ```lean
  /-- `Ψ'` is `Ψ` with states merged along `p` -/
  def MergedAlong (p : X → Y) (Ψ : FinDist K X) (Ψ' : FinDist K Y) : Prop :=
    Ψ'.toFinsupp = (Ψ.map p).toFinsupp

  /-- then the measure of a set of coarse states is that of its preimage -/
  theorem MergedAlong.mass_filter (h : MergedAlong p Ψ Ψ') (B : Y → Bool) :
      (Ψ'.filter B).mass = (Ψ.filter (B ∘ p)).mass
  ```

- The one law is `Ψ.NonNeg`.
- The alternative, a function `X → K` as today's `PowerData.stateWeight`, needs no list of the
  support. But then Ψ(A) and the image under a merging map can only be written with lists of
  states that are supplied from outside, and "adds up when merged" is no longer one equation.
- The cost of the recommendation: the support of Ψ is listed. A model with thousands of states
  needs a generated list, of the kind that the table evaluator needs anyway.

### 2.4 Where it is stored

Three options.

| Option | For | Against |
|---|---|---|
| (a) a field `importance` of `EventGameForm` | one object is the world model, as the ruling says | every game form must fill it, also for strands that never read it (`FinDist.zero`, as `occ` is filled today: a field that the core reads nowhere); `WF`, `wfB`, `mapK` and `wf_mapK_iff` of the core grow; the core then holds a datum that only goal sets read |
| (b) a companion record that extends the game form | the core is not touched; a definition that needs Ψ says so in its type | "the world model" is a type beside the game form; products, merging and change of scalars need a version for the record (three short definitions) |
| (c) no record: Ψ is passed where it is needed | nothing new | that Ψ belongs to the world model is then only a convention, and the operations on models do not carry it along |

Recommended: (b).

```lean
/-- a world model: an event game form with its importance measure -/
structure WorldModel (S : GameSig) (X K : Type) extends EventGameForm S X K where
  /-- the importance measure Ψ: a finite measure on the states, not a probability -/
  importance : FinDist K X

structure WorldModel.WF (W : WorldModel S X K) : Prop where
  form : W.toEventGameForm.WF
  importance_nonneg : W.importance.NonNeg
```

- In words: the world model is the event game form together with Ψ; the event game form is its
  dynamics. Whatever does not read Ψ keeps taking the event game form.
- **[checked]** by a search: nothing in `SafeAgents/` reads a weight on the states; in the trial
  only `PowerData.stateWeight` and `LandingBound` do. After the batch Ψ is read in one place, the
  constructor of the precision-defined trajectory goal set (Section 3.3), and in the statements
  about merging.
- The type lives in the module common to the libraries (plan Section 7.3, `Models/`); in the
  trial, in a new folder `Trial/Models/`.

## 3. Goal sets

### 3.1 What is settled

- Goal sets and goal-conditioned policies are types common to `Power`, `CIRL`, `Steerability` and
  later `Responsibility` (ruling 8). A goal set is a modeller's: the goal set that a robot, or
  the analyst, ascribes to a human, over one of that modeller's world models (ruling 9).
- The measure with which a metric integrates over goals is given with the goal set. Goals have a
  volume, which adds up when goals are merged, and which is not a probability (answer to
  question 1).
- p₀ is a specification of the goal set: it sets the size of the trajectory targets. There is a
  type of goal sets, and the trajectory-power note defines a subtype of it, the
  precision-defined trajectory goal set with the parameter p₀ (answer to question 2).
- Goals of the type of a utility function carry no volume; a prior over them belongs to `CIRL`.

### 3.2 Mathematics

A **goal set** of a human is a triple (𝒢, ⟦·⟧, μ):

- 𝒢, the goals;
- ⟦g⟧, the meaning of each goal: something that is reached at a definite moment of a play or
  never. Today a meaning is a set of states (reached at the first waypoint in it) or a sequence
  of cells (the successive waypoints lie in the successive cells);
- μ(g) > 0, the volume of each goal. μ is a measure on the goals, not a probability.

**Integration over goals.** A goal g that is reached with the capability C(g) contributes

μ(g)^(1−ζ) · C(g)^ζ = μ(g) · (C(g)/μ(g))^ζ

and the integral over the goal set is the sum of the contributions. With μ(g) = 1 for every goal
this is the sum Σ_g C(g)^ζ of the EMPO paper (plan Section 3.3, equation (2)). The second form
needs no real power when ζ is a natural number: it is an expression in a field. The stored
quantity is the volume. The metric applies the exponent.

### 3.3 The type, and its two subtypes

```lean
/-- a goal set ascribed to one human, over the states `X`, with the goal labels `Γ` -/
structure GoalSet (Γ X K : Type) where
  /-- which labels are goals of the set -/
  carrier : Γ → Prop
  /-- the meaning of each goal -/
  meaning : Γ → Meaning X
  /-- the volume of each goal: a measure on the goals, not a probability -/
  volume : Γ → K

/-- the one law: goals have positive volumes -/
def GoalSet.WF [Zero K] [LT K] (𝒢 : GoalSet Γ X K) : Prop :=
  ∀ g, 𝒢.carrier g → 0 < 𝒢.volume g
```

**Subtype 1: a listed goal set.** The goals are the labels of a list; each has a meaning and a
volume.

```lean
def GoalSet.listed (goals : List Γ) (meaning : Γ → Meaning X) (volume : Γ → K) :
    GoalSet Γ X K :=
  { carrier := fun g => g ∈ goals, meaning := meaning, volume := volume }

/-- a state-set goal set: every goal is a set of states -/
def GoalSet.StateSets (𝒢 : GoalSet Γ X K) : Prop :=
  ∀ g, 𝒢.carrier g → ∃ t, 𝒢.meaning g = Meaning.reach t

/-- unweighted: every goal has the volume 1, as in the EMPO paper -/
def GoalSet.Unweighted [One K] (𝒢 : GoalSet Γ X K) : Prop :=
  ∀ g, 𝒢.carrier g → 𝒢.volume g = 1
```

The goal sets of the EMPO paper are the listed, unweighted state-set goal sets.

**Subtype 2: the precision-defined trajectory goal set**, with the parameter p₀. Its goals are
the finite sequences of targets. A target is a cell of states; the cells are given by a map
`cell` from cell labels to sets of states, the *resolution*. The volume of a target A is
Ψ(A)/p₀, the number of targets of the importance p₀ that fit into A; the volume of a sequence is
the product of the volumes of its targets; the empty sequence has the volume 1.

```lean
def GoalSet.trajectory [DivisionRing K] [LT K] (W : WorldModel S X K)
    (cell : C → X → Bool) (p₀ : K) : GoalSet (List C) X K where
  carrier := fun l => ∀ c ∈ l, 0 < (W.importance.filter (cell c)).mass
  meaning := fun l => Meaning.waypoints (l.map cell)
  volume := fun l => (l.map fun c => (W.importance.filter (cell c)).mass / p₀).prod
```

- The law of the parameter is 0 < p₀.
- The *finest resolution* has one cell for each state: `C := X` and
  `cell := fun s x => decide (x = s)`. This is the goal set of the trajectory-power note.
- **[checked]** against `seqConst` in `SafeAgents/Metrics/Goals.lean`: the empty sequence is
  reached at once, with the capability 1. Its contribution is the constant 1 of the count.
- "Subtype" is meant literally: a goal set is a precision-defined trajectory goal set if it is
  `GoalSet.trajectory W cell p₀` for some p₀.
- The two roles that p₀ has in the note are now apart. As the unit of volume it is the parameter
  above: a target of the importance p₀ has the volume 1 and counts as one goal. As the bound of
  Assumption A it is the property of Section 3.6.

### 3.4 Integration when the goal set is not a finite list

The trajectory goal set has infinitely many goals, and its label type has no list of all its
members. So the integral over a goal set is not defined as a sum over the type. It is defined as
a relation:

```lean
/-- `v` is the integral of `F` over the goals of `𝒢`: the sum of `F` over a finite list of
goals that contains every goal at which `F` does not vanish -/
def GoalSet.HasIntegral [AddCommMonoid V] (𝒢 : GoalSet Γ X K) (F : Γ → V) (v : V) : Prop :=
  ∃ l : List Γ, l.Nodup ∧ (∀ g ∈ l, 𝒢.carrier g) ∧
    (∀ g, 𝒢.carrier g → F g ≠ 0 → g ∈ l) ∧ (l.map F).sum = v
```

- **[one route]** The value is unique: two such lists differ only in goals at which F vanishes.
- For a listed goal set whose list has no repetitions, the integral of F is the sum of F over the
  list.
- The integrand of a power metric at a state x is F(g) = μ(g) · (C_g(x)/μ(g))^ζ.
- **[one route]** For the trajectory goal set the integral exists in a finite model. The
  integrand at x vanishes at every sequence that is longer than the rank of x (no play from x has
  more moves; `isHistory_length_le` of the core) and at every sequence with a cell that contains
  no state reachable from x. What remains is finite if finitely many cells meet the reachable
  states.
- The list is never built. The count of the note stays *defined by its kernel* (decision 6,
  amendment EM-2; decision 10). In terms of volumes the kernel is
  K(x, s′) = μ([s′])^(1−ζ) · q(s′ | x)^ζ, where [s′] is the goal with the one target s′ and q the
  discounted law of the next waypoint when the human aims at s′; the count is V = Σ_n Kⁿ 1.
- The link is the **agreement theorem** of plan task 3.2, which gets this form: at the finest
  resolution, and under the stepwise hypothesis (the policy for a sequence aims at its next
  target), the count at x is the integral of the integrand at x over
  `GoalSet.trajectory W cell p₀`. The reason is that the volume of a sequence and, at the finest
  resolution, its capability are both products over its targets. At a coarser resolution the
  capability is not a product, since the state inside a cell matters for the next step, and the
  integral is a different number.

### 3.5 "Adds up when goals are merged", as statements

*Merging* is an operation on goal sets. A map m of labels says which goals become one goal.

```lean
/-- `𝒢'` is `𝒢` with its goals merged along `m` -/
structure GoalSet.IsMerge [AddCommMonoid K] (m : Γ → Γ') (𝒢 : GoalSet Γ X K)
    (𝒢' : GoalSet Γ' X K) : Prop where
  /-- the merged goals are the images of the goals -/
  carrier : ∀ g', 𝒢'.carrier g' ↔ ∃ g, 𝒢.carrier g ∧ m g = g'
  /-- **volumes add up**: a merged goal has the sum of the volumes of its parts -/
  volume : ∀ g', 𝒢'.carrier g' →
    ∃ l : List Γ, l.Nodup ∧ (∀ g, g ∈ l ↔ 𝒢.carrier g ∧ m g = g') ∧
      (l.map 𝒢.volume).sum = 𝒢'.volume g'
```

A third clause is about meanings: a merged goal is reached exactly when one of its parts is. For
sets of states the target of the merged goal is the union of the targets of its parts. For
sequences of cells the clause is stated for merges that act cell by cell (below). A general
form needs meanings given by sets of history prefixes, which belong to task 2.2.

The statements:

1. **[checked]** (exact arithmetic on an example with three cells and sequences of length two)
   *Coarser cells merge trajectory goals.* Let a map m_c of cell labels make every coarse cell
   the disjoint union of finitely many fine cells. Then the trajectory goal set at the coarse
   resolution is the merge of the one at the fine resolution along `List.map m_c`. The volume
   clause is the additivity of Ψ and the distributive law.
2. **[one route]** *Merging states merges goals.* If a world model W′ is W with states merged
   along p (Section 2.3), then the trajectory goal set of W′ at its finest resolution has the
   volumes of the trajectory goal set of W at the resolution `cell y x := decide (p x = y)`.
3. **[checked]** (numerically) *When merging does not change the integral.* If on the parts g of
   a merged goal g′ the capability is proportional to the volume, C(g) = c · μ(g), and the
   capability of g′ is the sum of the capabilities of its parts, then the contributions of the
   parts add up to the contribution of g′. This is the algebra behind condition (W2) of the
   note. **[one route]** Without proportionality the two differ; for ζ ≥ 1 the parts
   contribute at least as much as the merged goal (Jensen's inequality).

### 3.6 Assumption A, as a named property

```lean
/-- **Assumption A** for a capability `cap`: no goal is reached with a capability above its
volume -/
def GoalSet.CapBelowVolume [LE K] (𝒢 : GoalSet Γ X K) (cap : Γ → X → K) : Prop :=
  ∀ g, 𝒢.carrier g → ∀ x, cap g x ≤ 𝒢.volume g
```

- It is a property of a goal set together with a capability, hence with a world model and
  policies. It is a hypothesis of the results that rest on it, not a law of the type.
- For a trajectory goal set a condition on the world model alone suffices. It is today's
  `EventGameForm.LandingBound w`, unchanged in form, with the weight w x′ := the volume of the
  goal with the one target x′, that is Ψ({x′})/p₀: no landing of a waypoint move gives a state
  more than that. **[one route]** Under it, for every policy and every weight function with
  values in [0, 1], the capability of every sequence at the finest resolution is at most its
  volume (induction over the sequence).
- With p₀ every smaller value satisfies the property. The count is not indifferent to the
  value: it carries the factor p₀^(ζ−1) once per event (checked in `what-belongs-where.md`,
  Section 7, question 2).
- The awkward spot of today's trial file stays as it is: a waypoint move with a deterministic
  landing forces the volume of its landing state to be at least 1 (question E12).

### 3.7 Not designed here

- *Prevention goals* (`Steerability`): their meanings are sets of history prefixes, because they
  refer to actions. This is a third kind of `Meaning`, to be designed in task 2.2. `GoalSet`
  does not change for it.
- *Goals of the type of a utility function* (`CIRL`): they have a value in place of "reached or
  missed", and no volume. They are not a `GoalSet`. They get a type of their own in task 2.4,
  over goal labels of the same kind, so that the conditioned policies of Section 4, which are
  indexed by labels, serve them as well. The prior over them is a probability and belongs to
  `CIRL`.
- *Responsibility* for a goal being reached or missed: later, with the same types.

### 3.8 Labels before states (decision 10, L6)

The label type Γ stays a parameter that is fixed before the state type.

- Listed goal sets: as today.
- Trajectory goal sets: the labels are the sequences `List C` of cell labels, and C is fixed
  before the states at every resolution but the finest. At the finest resolution C is the state
  type itself. Decision 10 treats this case already: goal types that are canonical in the state
  space need no exemption, because their labels are not stored in states; the sequences of
  states are an index type of integration and of the agreement theorem.
- The rule itself is unchanged: a state type that records an actual goal must not have a label
  type that is built from it.

### 3.9 What becomes of today's declarations

| Today | After |
|---|---|
| `Meaning X` (`reach`, `waypoints`) | unchanged |
| `GoalSpec Γ X K` (`meaning`, `weight`), one for all humans | `GoalSet Γ X K` (`carrier`, `meaning`, `volume`), one for each human; `weight`, the factor in the sum, is replaced by `volume`, and the metric applies the exponent |
| `PowerData.goals : S.M → List Γ` and `PowerData.spec` | the field `goalSet : S.M → GoalSet Γ X K` of the record of Section 5 |
| `PowerData.stateWeight` (Ψ/p₀ on the states, for each human) | goes; it is the volume of the goals with one target in `GoalSet.trajectory W cell p₀`, and Ψ is in the world model |
| `PowerData.WF.goals_nodup`, `weight_nonneg`, `stateWeight_nonneg` | `GoalSet.WF`; "no label twice" is a property of a list where a list is the datum (`SyncModel.goals`) |
| `PowerData.Flat.weight_one`, `stateWeight_one` | `GoalSet.Unweighted` |
| `EventGameForm.LandingBound w` | unchanged in form; w comes from the goal set (Section 3.6) |
| `GoalPolicy`, `AimPolicy`, `GoalPolicy.aimVia` | Section 4.6 |

## 4. Joint policies

### 4.1 What is settled

- A joint policy is a law of the joint action of a group at each step. It may be correlated in a
  coarse model, because a coarse model may not resolve the possibilities of correlation that the
  agents have. Only on the analyst's finest continuous model must it be uncorrelated (answer to
  question 3).
- There are two behaviour primitives of one type, a joint policy of all non-robot agents: for
  each human h and each goal g_h of h, the joint policy conditioned on g_h, of which π_h(g_h) and
  π_{−h}(g_h) are the two parts; and π_H, which is not conditioned (ruling 4; answers to question
  3). The uncorrelated cases are special cases.
- "All non-robot agents" are all players that are not AI players, whether their power is counted
  or not (answer to question 4). Chance and the ambiguity agent stay in the world.
- A joint policy is a modeller's belief about behaviour (ruling 9). In the analyst's finest
  model it is the humans' actual behaviour.

### 4.2 In the first domain as a type

A joint policy of the n humans gives, at each state, a law on the humans' action profiles. An
action profile is a list of n actions, in the order of the humans, as in the transition kernel.

```lean
/-- `σ` is a joint policy of the humans of `F`: at a state that is not terminal, a probability
on the joint actions -/
def SyncForm.IsJoint (F : SyncForm n St Ar Ah K) (σ : St → FinDist K (List Ah)) : Prop :=
  ∀ s, F.terminal s = false →
    (σ s).IsProb ∧ ∀ as, (σ s).Charges as → F.JointAction s as

/-- the law of the next state under a robot policy and a joint policy of the humans -/
def SyncForm.stepLaw (F : SyncForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (σ : St → FinDist K (List Ah)) (s : St) : FinDist K St :=
  (πr s).bind fun ar => (σ s).bind fun as => F.trans s ar as

/-- the product of one policy for each human -/
def SyncForm.prodJoint (πh : Fin n → St → FinDist K Ah) : St → FinDist K (List Ah) :=
  fun s => FinDist.sequence ((List.finRange n).map fun h => πh h s)
```

- **[checked]** against today's definition: `F.stepLaw πr (prodJoint πh)` is today's
  `F.stepLaw πr πh`, the same term. So today's step law is the special case of a product.
- The named property: σ *is a product* if its law at every state denotes that of some
  `prodJoint πh`.
- The paper's π_ℋ(s, g), a joint policy on the humans' action profiles, is admitted as it
  stands. The hypothesis of the embedding theorem that it is a product (decision 6, amendment
  EM-3) lapses.

### 4.3 In the event game form

In an event game form the humans of a round move one after another, as sub-moves, and a
`Profile` gives each mover a policy that reads that mover's information only. That yields
products and nothing else. A joint policy needs more: a later sub-move of the group may depend
on the group's earlier sub-moves of the same event. Recommended (the comparison is in Section
4.4): the path law and the linear machinery are defined for **policies that read the pre-event
state**, and a profile is the special case.

```lean
/-- a policy that reads the pre-event state -/
abbrev StatePolicy (S : GameSig) (X K : Type) : Type := S.E → X → FinDist K S.A

/-- a profile as a state policy: every mover reads its own information -/
def EventGameForm.lift (G : EventGameForm S X K) (π : Profile S K) : StatePolicy S X K :=
  fun e y => π e (G.infoAt e y)

/-- only actions of the menu are charged -/
def StatePolicy.OnMenu (G : EventGameForm S X K) (σ : StatePolicy S X K) : Prop :=
  ∀ e y a, (σ e y).Charges a → a ∈ G.menuAt e y

/-- legal: on the menu, and a probability where the menu is not empty -/
structure StatePolicy.Legal (G : EventGameForm S X K) (σ : StatePolicy S X K) : Prop where
  onMenu : σ.OnMenu G
  prob : ∀ e y, G.menuAt e y ≠ [] → (σ e y).IsProb
```

- **[checked]** against the code: a profile enters the machinery in two places only, as
  `π p.1 (G.infoAt p.1 p.2)` in `moveLaw` and `moveLawAt`, and as `π e (G.infoAt e y)` in the
  action stage of `Staged.linear`. Both are `G.lift π` at the draw. So the machinery for a state
  policy σ is today's with σ in these two places, and today's machinery for a profile π is the
  new one at `G.lift π`.
- `Profile` stays. It is the type of the policies of individual movers (L11); the extensive-form
  view and the bridge into GameTheory are about profiles, and they reach the machinery through
  `lift`. A legal profile lifts to a legal state policy.
- **Named properties** of a state policy σ. They are hypotheses, not laws.
  - *σ is individual for the mover i*: on the event types of i it reads the state only through
    the information of i.
  - *σ is uncorrelated on a group*: on the event types of the group it is the lift of a profile.

    ```lean
    def StatePolicy.Uncorrelated (G : EventGameForm S X K) (grp : S.M → Bool)
        (σ : StatePolicy S X K) : Prop :=
      ∃ π : Profile S K, ∀ e, grp (S.owner e) = true → σ e = G.lift π e
    ```

  - *σ reads only the group's information and its own record within the event.* For any two
    histories from the start state that end before a move of the same event type of a member of
    the group: if the members' information states agree, and the moves that the group has made
    since the last waypoint agree, then σ gives the same law. This is stated over histories, as
    `PerfectRecall` is in the core. It says that a joint policy may pool what the members know
    and may correlate their actions within the event, and that it reads nothing else: not the
    information of movers outside the group, and not what the robot does in the same event.
  - An uncorrelated policy has the last property for every group.
- **Closing a model for a metric.** The policy of the AI players is a profile (decision 13;
  L11). The non-robot players act by a joint policy. Chance and the ambiguity agent keep their
  parts of the profile.

  ```lean
  /-- the policy under which a metric is evaluated -/
  def EventGameForm.closeWith (G : EventGameForm S X K) (ai : S.M → Bool) (π : Profile S K)
      (σ : StatePolicy S X K) : StatePolicy S X K := fun e y =>
    if S.kind (S.owner e) = Kind.player ∧ ai (S.owner e) = false then σ e y
    else π e (G.infoAt e y)
  ```

- **The first domain.** A joint policy σ of the type of Section 4.2 becomes a state policy of the
  interpreted game form: the human who moves at the state `.mid s ar as` draws from the
  conditional law of the next action given the actions `as` already made. The weight of an action
  a is m(as ++ [a])/m(as), where m(p) is the mass of the joint actions of σ s that begin with p.
  - This needs division, and a default where m(as) = 0 (the first action of the menu), so that
    the policy is legal at states that are never reached.
  - It reads s and `as` and not the robot's action `ar`, so it has the third named property.
  - **[one route]** By the chain rule the n successive draws have the joint law σ s. So the
    correspondence `toGame_nextWaypointAt` holds with the step law of Section 4.2.
  - For a product the conditional laws are the factors, and the state policy denotes the lift
    of today's `toProfile`.

### 4.4 The alternatives, with what they touch

Counted by a script on the signatures of the two core files: `Core/Fin.lean` has 141
declarations, of which 17 are in the namespace `Profile` and 49 others take a profile;
`Metrics/Goals.lean` has 34, of which 20 take a profile and 9 an aiming map.

| Option | What it changes | Assessment |
|---|---|---|
| (i) the machinery takes state policies | the argument type in the 49 + 20 declarations, and the values of the aiming map in 9; about 8 new declarations (`StatePolicy`, `lift`, the two laws, update of a group, change of scalars, `closeWith`, the lemma for `lift`). The 17 declarations of `Profile` stay. All 69 are declarations over an event game form and are touched by the removal of `Rate` in any case | recommended |
| (i′) the same by a detour: the game form with full information (information state := state), on which a state policy is a profile | no existing declaration; about 6 new ones. But every statement about a metric then speaks of another game form, with another signature, and moves must be converted between the two | a fallback if (i) is not wanted in the core |
| (ii-a) a chance sub-move that draws a recommendation for each mover | none in the core | not possible after the sorting: the law of a chance move is a datum of the world model, so the world model would contain the behaviour, and it would be another one for each goal g_h |
| (ii-b) a recommender as one more player, whose policy draws the recommendations | none in the core; in every model one more mover and event type, a larger information state for every human (the recommendation), one more sub-move in every event | the world model's signature then holds a device that is not in the world; labels, menus by label and the extensive-form view all see it |

Two records follow for the procedure of plan Section 9.3. Design principle 1 says that a
correlated joint choice "needs a chance sub-move that draws a recommendation for each mover"
(plan 1068–1070); this is superseded. And L6 names, as an observation that would refute it,
"joint goal-conditioned policies that a correlating chance move cannot encode"
(`DECISIONS.md`, L6): after the sorting the chance move is not available, so this has occurred.

### 4.5 "Uncorrelated at the finest level", and decision 9

- **The named requirement.** In the analyst's finest model, every joint policy is uncorrelated
  on the non-robot players (`StatePolicy.Uncorrelated`): the part of each player reads that
  player's own information only. This model stands for reality, and the joint policies in it are
  the humans' actual behaviour.
- It is a requirement on one model, the one that the analyst designates as finest. It is not a
  law of the types, and it is not asked of a robot's models: a robot's finest model is still a
  coarse model of reality.
- **Decision 9** ("sharing information only through explicit message actions", with the reading
  of amendment ST-7 that each member's policy reads only its own information map) keeps its
  text. Its scope becomes explicit: it is the rule for the policies of individuals, that is for
  profiles, and it holds of all behaviour in the analyst's finest model. A joint policy of a
  coarser model may read the pooled information of the group and may be correlated. It then
  stands for message actions and common signals that the coarse model does not resolve.
- **Realisability.** A correlated joint policy of a coarse level should be the image of
  uncorrelated policies of a finer level, as plan Section 5.1 asks of the behaviour of an entity.
  This relates two levels of a hierarchy. It cannot be stated in Lean before hierarchies exist
  (decision 14 is provisional; Stage 6), so it is recorded here in words only.

### 4.6 What becomes of today's declarations

| Today | After |
|---|---|
| `Profile S K` and its 17 declarations | unchanged; the policies of individuals |
| the 49 + 20 declarations that take a profile | take a `StatePolicy S X K` (Section 4.3) |
| `GoalPolicy S Γ K := Γ → Profile S K`, of which the part of one human is read | `Γ → StatePolicy S X K`: the joint policy of all non-robot players conditioned on a goal, read on all of their event types |
| `AimPolicy S X K := (X → Bool) → Profile S K`; `seqKernel`, `seqCap`, `capability` take it | its values become state policies. Recommended in addition (Section 9.1, item 6): `seqCap` takes the list of its stages, each a cell with the policy to be used while that cell is the next target, so that the policy can be the one conditioned on the goal with that one target; `GoalPolicy.aimVia` is then not needed |
| `Profile.LegalFor i` (legality of one mover's part) | the same for a state policy and a group, relative to G |
| `SyncForm.stepLaw πr πh`, `toProfile πr πh` | `stepLaw πr σ`; `toProfile` stays for the robot and for products, and a joint policy is interpreted as in Section 4.3 |

## 5. A modeller's model of the humans: the record that replaces `PowerData`

### 5.1 What it is

One record holds what one modeller assumes about the players beside one of that modeller's
world models: who is an AI player, which humans are relevant, which goal set each human has,
and how the non-robot players behave. The modeller is a robot or the analyst (Section 0). The
record is that modeller's; another robot has another one, over its own world model.

Working name: `HumanModel`, for "a modeller's model of the humans". Other candidates:
`ModelOfHumans` (longer, the same sense); `BehaviourBelief` (too narrow: the record also holds
goal sets). The name says neither "power" nor "shared". The type does not record whose model it
is; that is a matter of where the record is stored (Stages 5 and 6).

```lean
/-- a modeller's model of the humans, beside one of the modeller's world models -/
structure HumanModel (S : GameSig) (Γ X K : Type) where
  /-- the AI players (the kinds of movers do not separate them from the other players) -/
  ai : S.M → Bool
  /-- the relevant humans at each state: those whose power the modeller counts there -/
  relevant : X → List S.M
  /-- the goal set that the modeller ascribes to each human -/
  goalSet : S.M → GoalSet Γ X K
  /-- the belief about behaviour, conditioned: the joint policy of all non-robot players
  given the goal `g` of the human `h` -/
  cond : S.M → Γ → StatePolicy S X K
  /-- the belief about behaviour, not conditioned: the joint policy `π_H` -/
  joint : StatePolicy S X K
```

Of `cond h g` and of `joint` only the parts of the non-robot players are read
(`EventGameForm.closeWith`).

### 5.2 What leaves the record, and where it goes

| Field of `PowerData` | After |
|---|---|
| `humans : List S.M` | `relevant` (Section 5.3) |
| `ai` | stays |
| `goals`, `spec` | `goalSet` (Section 3) |
| `avg`, the measure for averaging over goals | goes without a successor (rulings 3 and 4), with `WF.avg_prob`, `WF.avg_goals`, `Flat.avg_uniform` and `AvgReadsInfo` |
| `stateWeight` | goes; Ψ is in the world model, p₀ in the goal set (Sections 2 and 3) |
| `pol : GoalPolicy S Γ K`, the part of h | `cond`, the joint policy conditioned on the goal |
| none | `joint`, the joint policy π_H |

### 5.3 The relevant humans: a field, an argument, or both

Ruling 9 names the set of relevant humans among the things that a robot holds. The answer to
question 4 gives a use in which the set must not be read afresh at every state: PP at a future
state may sum over the humans alive now, so that LP now does not depend on the future power of
humans who are not yet born.

| Option | Assessment |
|---|---|
| (R1) a field of the record, and the metrics that aggregate over humans take the list as an argument, which is read from the record at the state of evaluation | recommended |
| (R2) an argument only, no field | then the record does not hold what ruling 9 says the robot holds |
| (R3) a field only, read by the metric at every state it visits | cannot express "the humans alive now, held fixed along the future" |

With (R1), "PP now" is the object at the list `H.relevant x` for the present state x, and the
same list is passed on along the future. Whether the field should depend on the state is a
second choice. Recommended: yes, as above (`X → List S.M`), because "who is alive at a state" is
a feature of the states; a constant function is the case of the first domain, where nobody is
born. The simpler alternative is a constant list.

### 5.4 Its laws

They are relative to a game form G, because the legality of a state policy is about the menus
at the pre-event states of G.

```lean
structure HumanModel.WF (G : EventGameForm S X K) (H : HumanModel S Γ X K) : Prop where
  /-- an AI player is a player -/
  ai_player : ∀ i, H.ai i = true → S.kind i = Kind.player
  /-- no relevant human is listed twice -/
  relevant_nodup : ∀ x, (H.relevant x).Nodup
  /-- a relevant human is a player and not an AI player -/
  relevant_human : ∀ x, ∀ h ∈ H.relevant x, S.kind h = Kind.player ∧ H.ai h = false
  /-- the goal sets of the relevant humans are well-formed -/
  goalSet_wf : ∀ x, ∀ h ∈ H.relevant x, (H.goalSet h).WF
  /-- the part of the non-robot players in `π_H` is legal -/
  joint_legal : H.joint.LegalOn G H.nonRobot
  /-- and so it is in every conditioned joint policy that is read -/
  cond_legal : ∀ x, ∀ h ∈ H.relevant x, ∀ g, (H.goalSet h).carrier g →
    (H.cond h g).LegalOn G H.nonRobot
```

Here `H.nonRobot i` says that i is a player and not an AI player, and `LegalOn G grp` is
legality at the event types of the movers in `grp`.

Named properties, which are not laws:

- *unweighted*: the goal set of every relevant human is unweighted. This is today's `Flat`
  without its clauses on averaging and on state weights;
- *uncorrelated*: `joint` and every `cond h g` are uncorrelated on the non-robot players
  (Section 4.5);
- that `joint` and every `cond h g` read only the group's information and its own record within
  the event (Section 4.3).

### 5.5 Where it lives, and what it does not presuppose

- The type lives in the module common to the libraries (plan Section 7.3: the row `Models/Goals`
  holds "the humans' policy models … shared by the strand libraries"). In the trial it moves from
  `Trial/Power/Data.lean` to the new folder `Trial/Models/`.
- A record is a value. Nothing in the type presupposes one record for a world: two robots have
  two records, each beside its own world model, and the analyst has a third.
- The single-level trial and the first domain have one robot and consider one modeller. That is
  why they have one record beside the game form, and why a domain (decision 16) is a set of
  pairs of a game form and a record.
- Not designed here: how a record is stored in a robot's state in the analyst's finest model
  (model codes with a meaning map, extension point A; Stages 5 and 6), and how the records of
  the levels of one modeller's hierarchy are related.

## 6. What a metric takes

### 6.1 The general statement, and the case covered here

- **In general** a metric is a function of one modeller's model and of the metric's own
  parameters. That model may be a whole hierarchy of world models, with the modeller's goal
  sets, relevant humans and belief about behaviour (ruling 10).
- **A metric that reads one level is the special case.** It is the only case that this
  specification and the present axiomatics cover: plan task 2.1, the first domain, and the 35
  axioms of the paper. So "a metric takes an event game form" is to be read as the single-level
  case, and not as the definition of a metric.
- Nothing in the types below precludes a metric on a hierarchy: such a metric is a function on
  another type, a hierarchy with its records, which does not exist yet. None is designed here.
  Hierarchies are provisional under decision 14 and belong to Stage 6. Section 6.4 checks the
  single-level design against what ruling 11 asks of a hierarchy.
- **Whose metric.** A robot's policy comes from that robot's own decision procedure, which may
  combine several metrics (ruling 10; design principle 8: decision rules are plug-ins). The
  review's reading, to be corrected if wrong: the metrics that a robot uses, and hence their
  parameters, are per robot as well (Section 9.2).

### 6.2 The single-level case: arguments and parameters

*Arguments*, from the modeller's model and from the question that is asked:

1. a world model of one level: its event game form G (and Ψ, which is read only through the
   trajectory goal sets);
2. the modeller's model of the humans over it, H (Section 5);
3. the policy of the AI players under which the metric is evaluated, a profile (decision 13).
   Long-term power takes a second profile, the policy of the AI players that generates the path
   law. The behaviour of the non-robot players is not an argument: it is read from H, `H.cond h g`
   for a capability of h for g, and `H.joint` for the path law;
4. for a metric that aggregates over humans, the list of the humans counted, read from
   `H.relevant` at the state of evaluation and then held fixed (Section 5.3);
5. the human, the goal, the state or the history;
6. the boundary values: the value of each linear quantity at the terminal states of the model,
   the core's argument `cont`. Where the world ends they follow from the metric's rule. At an
   exit of a model of partial scope they come from outside the model (ruling 11; Section 6.4,
   point (b)). Until ruling 11 this note had them among the parameters.

*Parameters* of the metric itself:

7. the weight function δ, or the discount rate ω and the factor γ per time unit from which the
   standard one is made (Section 1.5); long-term power may have its own (ω_r, γ_r);
8. the exponents ζ, ξ, η, ρ.

An abstract object (decision 16) is a metric whose parameters are fixed: it is a function of the
arguments only. This is as today, where the header of `Trial/Power/Objects.lean` says that an
object takes no rate. An axiom that compares values of a parameter is a statement about a family
of objects indexed by that parameter. The twelve objects of Section 6.3 are, in addition, the
objects of models without exits: they take no boundary values, and the axioms fix the values at
terminal states (Section 6.4, point (b)).

### 6.3 The twelve abstract objects

On the models of the first domain as a type. `M` stands for `SyncModel n St Ar Ah Γ K`, which
changes inside (Section 7.1), and `πr` for the robot's policy `St → FinDist K Ar`.

| Object | Today | After |
|---|---|---|
| `SyncGACObject K` | `M → πr → Fin n → Γ → St → K` | the same |
| `SyncIPObject K` | `M → πr → Fin n → St → K` | the same |
| `SyncCountObject K` | `M → πr → Fin n → St → K` | the same |
| `SyncPPObject K` | `M → πr → St → K` | `M → πr → List (Fin n) → St → K` |
| `SyncTPObject K` | `M → πr → St → List St → K` | `M → πr → List (Fin n) → St → List St → K` |
| `SyncLPObject K` | `M → πr → St → K` | `M → πr → List (Fin n) → St → K` |

On event game forms. `G` stands for `EventGameForm S X K` (today `EventGameForm S X Rate K`),
`D` for `PowerData S Γ X K`, `H` for `HumanModel S Γ X K`, and `π`, `ρ` for `Profile S K`.

| Object | Today | After |
|---|---|---|
| `GACObject` | `GACObject Rate K`: `G → D → π → S.M → Γ → X → K` | `GACObject K`: `G → H → π → S.M → Γ → X → K` |
| `IPObject` | `G → D → π → S.M → X → K` | `G → H → π → S.M → X → K` |
| `CountObject` | `G → D → AimPolicy S X K → π → S.M → X → K` | `G → H → π → S.M → X → K` |
| `PPObject` | `G → D → π → X → K` | `G → H → π → List S.M → X → K` |
| `TPObject` | `G → D → π → X → List (Move S X) → K` | `G → H → π → List S.M → X → List (Move S X) → K` |
| `LPObject` | `G → D → π → ρ → X → K` | `G → H → π → ρ → List S.M → X → K` |

- The type parameter `Rate` goes from the six objects of the second table.
- The list of the humans counted is the new argument of the three aggregating levels.
- In `SyncLPObject` the path law is generated by the robot's policy and the model's π_H. The
  header of the file says today that "the humans average over their goals"; that sentence goes.
  In `LPObject` it is generated by `G.closeWith H.ai ρ H.joint`.
- `CountObject` loses the aiming map as an argument. The count of h is read where the goal set
  of h is a trajectory goal set, and the policies that it needs, one for each next target, are
  the joint policies conditioned on the goals with one target, `H.cond h [c]`. With that the
  count has the type of `IPObject`, as `SyncCountObject` has the type of `SyncIPObject` today:
  by the agreement theorem (Section 3.4) the count *is* the integral over that goal set. The two
  stay two objects, because they are characterised by different axioms (decision 15).
- These twelve are the objects of the single-level case. An object on a hierarchy would be a
  structure of the same kind over another model type.

### 6.4 Models of partial scope (ruling 11): what the single-level design must permit

Ruling 11: several models that overlap only in parts of reality must be natively possible. A
robot has an almost global but coarse model and, beside it, finer models of narrower scope,
which are updated frequently. No hierarchy is designed here. This section checks four points
at which the single-level design could stand in the way. Three words: a model of *partial
scope* describes a part of reality; an *exit* is a state of it at which its description ends
although reality goes on; a *boundary value* is the value of a quantity at an exit.

**(a) Exits.**

- *Today.* The game form has one notion, `EventGameForm.isTerminal` (`Core/Fin.lean`): no draw
  is listed at the state. The type gives it no further meaning. The plan's glossary reads it in
  the way that the ruling needs: a continuation value "stands for the value of the part of the
  world that the model leaves out" (plan Section 4.2, "Continuation value").
- The simplest case is proved in the core. `truncation` (`Core/Linear.lean`): when a model is
  cut at a set of states that the kernel never leaves, and the values of the uncut model are
  used as boundary values there, the cut model has the same solution.
- A model cannot leave its scope silently. The law `WF.pre_mass` asks for the mass 1 at every
  state that is not terminal. So "the description ends" is always a draw into a state without
  draws, and never missing mass.
- *Specified types.* Nothing in Sections 1 to 5 reads a terminal state. `hold` and `UnitWeight`
  speak of charged draws; Ψ, the goal sets and the record are functions on the states of their
  own model.
- *Verdict.* The type does not distinguish "the world ends here" from "this model's description
  ends here", and it does not conflate them either: what a terminal state stands for is
  entirely the boundary value that a formula is given there (point (b)). A marker of the exits
  can be added later without changing `EventGameForm`: as the domain of a map that sends exits
  to states of another model (Stage 6), or as a field of the companion record `WorldModel`
  (Section 2.4). None is added now (Section 9.1, item 14).
- Three places do give terminal states the meaning "the end", and each must say so.
  1. The first domain. Its axioms fix the values at terminal states, as the paper does. Its
     models are models without exits.
  2. The sentence on the terminal hazard (Section 1.5). It needs the boundary value 0 at the
     state to which the hazard leads, and nothing about the other terminal states.
     **[one route]**
  3. The named property `WaypointBeforeEnd` ("no event is cut in the middle"). A model of
     partial scope may lack it. It stays a named property and is not a law.

**(b) Boundary values.**

- *Today, in the core,* they are an argument already. `Staged.linear`, `linConst` and
  `linValue` take `cont : X → V`, with values in any module V; the comment of `linValue` says
  that it "is an argument of every linear metric and is read at terminal states only". So do
  `gacBelow`, `gac`, `gacStaged`, `gacTable`, `gacMinOver`, `gacMaxOver`, `gacChoiceTable`,
  `seqConst`, `seqCap` and `capability` (`Metrics/Goals.lean`), with `cont : X → K`. The batch
  keeps this argument in every one of them.
- *Today, in the trial,* the twelve abstract objects take no boundary values. The one formula
  of the trial, `nextWaypointAt`, passes 0: it is a kernel, and mass that reaches a terminal
  state inside an event is lost.
- **The sorting is corrected.** The review note had "the values at terminal states" as a
  parameter of a metric, and Section 6.2 of this note followed it. They are an argument of
  every single-level formula (Section 6.2, item 6, as it stands now). Who supplies them:
  1. where the world ends, the metric's rule (for a capability 0: nothing is attained
     afterwards);
  2. at an exit, a metric on a hierarchy, from another model of the same robot;
  3. where nothing is known beyond an exit, the two ends of the quantity's range (0 and 1 for
     a capability), which give a bracket by `linSolve_mono`. The core's event cut is of this
     kind (`cutSolve`, `cutSolve_abs_error_range`).
- A boundary value belongs to one linear quantity. For the capability of h for g it depends on
  h and g. A formula for IP, PP or the count therefore takes a family, one function on the
  states for each human and goal, and LP takes one more for its own recursion. At an exit this
  presupposes that a goal of this model corresponds to a goal of the other one (point (d)).
- **One argument is too narrow today.** **[one route]** `seqCap` solves on the pairs of a
  state and the number of cells passed, and `seqConst` reads `cont` at the state only. At an
  exit, the value of the rest of a sequence depends on how many cells are passed. Recommended:
  `seqConst` and `seqCap` take `cont : X → ℕ → K`, the boundary value at a terminal state x
  when j cells are passed; `capability` takes the same and reads it at 0 for a reach goal. A
  caller of today passes a function that ignores j. These declarations change in the batch in
  any case (Section 9.1, items 6 and 15).
- **The twelve abstract objects stay as in Section 6.3** (recommended). They are the objects of
  models without exits: the boundary values are fixed by the axioms. An object for models with
  exits takes the family of boundary values as a further argument. It is introduced with the
  hierarchy, with the statement that at the boundary values of the metric's rule it is the
  object of Section 6.3. The alternative, the further argument in the twelve objects now, is
  Section 9.1, item 16.
- Not examined: refinement beneath a single pair of a state and an action replaces the coarse
  transition of that pair, and not a value at a terminal state. Whether the three arguments of
  `Staged.linear` (the contribution `cm` and the weight `κ` of a move, and `cont`) suffice for
  a formula on a hierarchy is a question for Stage 6 (Section 9.3).

**(c) Models as values.**

- Ruling 9 puts a robot's models into the robot's state, and by ruling 11 they are updated
  along a trajectory. Models of different scope have different types of states and may have
  different signatures. So what a state holds cannot be a model of one fixed type.
- The plan has the device, provisionally (decision 14). Each AI player has its own hierarchical
  model, "stored in its state as a model code with a meaning map" (plan Section 5.10, "The AI
  players' own models"). Extension point A (plan Section 5.11) adds: "Codes avoid moving the
  state type into a higher universe in Lean". Task 2.6 tries a code with a meaning map into
  finite models, and the representation of codes freezes at Stage 5.
- *Consequence for the specified types.* `EventGameForm S X K`, `WorldModel S X K`,
  `GoalSet Γ X K` and `HumanModel S Γ X K` have the signature, the labels and the states as
  parameters (L2). A meaning map on codes must then give, for each code, a signature, a type of
  states (with the enumeration and the decidable equality that the checkers ask for), a type of
  labels, and the model over them. This is a dependent function on codes, or a map into a
  bundle `Σ S X Γ, …`, whose type lies one universe up. **[one route]** The codes, and with
  them the states that hold codes, stay in `Type`; the meaning map is not stored in any state.
- *Verdict.* The parameters of L2 do not stand in the way: a bundle is built over them, outside
  the core. A hierarchy that is a value is a finite structure of codes with a meaning, and not
  a family of types that is fixed at the level of types. A map between two models of one
  hierarchy, such as a map of exits, has a type that depends on the two codes. None of this is
  designed here.

**(d) Per model or per robot.**

- *Reading.* A robot holds several world models, each with its own states (rulings 9 and 11).
  The meaning of a goal, the relevant humans and the joint policies are functions on the states
  of one model. So the robot holds, for each of its models, goal sets with their volumes and a
  belief about behaviour over that model: one record of Section 5 for each model, related to
  the others or not. Ψ is per world model as well (Section 2).
- The types say this already: `HumanModel S Γ X K` is over one signature and one type of
  states, "beside one of the modeller's world models" (Section 5.1).
- What the types leave free: the type Γ of labels is fixed before the states (decision 10), so
  two models of one robot may use the same labels, with a meaning in each. Whether they do, how
  the volumes of a goal in two models are related when one covers only a part of the other (the
  merge of Section 3.5 is stated along a total map of states), and how the conditioned policies
  of two models are related, is open (Section 9.3).

**What had to change in the single-level types.** (a) Nothing. (b) Section 6.2: boundary values
are an argument and not a parameter; one argument type in `seqConst`, `seqCap` and `capability`
(recommended); nothing in the core's linear machinery, and nothing in the twelve objects.
(c) Nothing. (d) Nothing.

## 7. The first domain and the operations again

### 7.1 The representation as a type

```lean
structure SyncModel (n : ℕ) (St Ar Ah Γ K : Type) extends SyncForm n St Ar Ah K where
  /-- the labels of the goal set of each human -/
  goals : Fin n → List Γ
  /-- the set of states of each goal label: a reach goal -/
  target : Γ → St → Bool
  /-- the joint policy of the humans, conditioned on the goal `g` of the human `h` -/
  cond : Fin n → Γ → St → FinDist K (List Ah)
  /-- the joint policy of the humans that is not conditioned -/
  joint : St → FinDist K (List Ah)
```

- `SyncForm` is unchanged: it has no time and no discount factor. Time enters with the
  interpretation (one time unit for a round, Section 1.6).
- `humanPol : Fin n → Γ → St → FinDist K Ah` goes. In the product case
  `cond h g = prodJoint …` holds it as one factor.
- There is no field for volumes: the first domain is the paper's setting, in which every goal
  has the volume 1.
- All n humans are non-robot players, and all are relevant at every state. A metric that counts
  fewer takes the list as its argument (Section 6.3).
- `SyncModel.WF`: `form`, `goals_nodup` and `coverage` stay. The clause `pol` is replaced by two:
  every `cond h g` with g in `goals h` is a joint policy of the form (`SyncForm.IsJoint`), and
  so is `joint`.

### 7.2 The interpretation, and the representation as a predicate

- `SyncForm.toGame F` has no further arguments; `hold` as in Section 1.6.
- `SyncModel.toPowerData` becomes `SyncModel.toHumanModel`: the robot is the one AI player;
  `relevant` is the constant list of the n humans; the goal set of the human h is
  `GoalSet.listed (M.goals h)` with reach meanings and the volume 1; `cond` and `joint` are the
  interpretations of `M.cond` and `M.joint` (Section 4.3).
- `IsSync G H r humans stage`. The list of the players of a round becomes an argument beside
  the robot r, because the order of the sub-moves is a fact about the game form and not about
  whom the modeller counts.

| Clause | After |
|---|---|
| `gameWF`, `robot`, `draw_same`, `stage_le`, `owner_robot`, `owner_human`, `owner_chance`, `wp_iff`, `stage_next`, `observed`, `hidden` | unchanged, with `humans` for `D.humans` |
| `dataWF` | `H.WF G` |
| `flat` | unweighted (Section 5.4) |
| `reach`, `coverage` | the same, with `(H.goalSet h).carrier g` for `g ∈ D.goals h` |
| new: the players | the non-robot players are exactly the listed humans, and `H.relevant x = humans` at every state |
| new: finitely many goals | the goal set of every human is listed |
| new: time | `hold_round`, `hold_sub` (Section 1.6) |
| new: simultaneous moves, for the joint policies | `joint` and every `cond h g` read only the group's information and its own record within the event (Section 4.3); in a round this excludes reading the robot's action |

- The remark in the file that no clause speaks of discount weights stays true. It gets a second
  half: two clauses speak of waiting times.

### 7.3 The operations

On models as a type (`SyncModel`):

| Operation | After |
|---|---|
| `addGoal M h t pol` | `addGoal M h t σ`: σ is the joint policy of the humans conditioned on the new goal |
| `addHuman M menu goals' target' pol'` | in place of `pol'` it takes the joint policies of the n + 1 humans, `cond'` and `joint'`. The statements carry the hypothesis that, under each of them, the first n humans act as under the old policy |
| `delay M s₀ ar ah` | at the new state every joint policy is the point mass on the profile in which each human plays `ah` |
| `prod M₁ M₂` | `cond` and `joint` are products: a pair of independent draws of two action profiles, zipped into one profile of pairs |
| `prodPolicy` | stays, for the robot; a companion for joint policies is new |

On event game forms:

| Operation | After |
|---|---|
| `PowerData.addGoal D h m w pol avg'` | `HumanModel.addGoal H h m v σ`: the volume v in place of the weight w; σ a state policy; no `avg'` |
| `GameSig.prod`, `Profile.prod`, `syncProdStage` | unchanged; a product of state policies is new |
| `EventGameForm.syncProd` | `hold` of the first component (Section 1.6); no `disc`, no `occ` |
| `PowerData.prod` | `HumanModel.prod`: `relevant` is the zip of the two lists at the pair of states; a goal is a pair of goals with the meaning that the file has today; **volumes multiply**; `cond` and `joint` are products |

That volumes multiply under the product is in line with the trajectory goal sets, where the
volume of a sequence is the product over its targets. **[one route]**

### 7.4 What survives of the statements

"Proved" and "open" are the state today (open: `sorry`).

| Statement | Today | After |
|---|---|---|
| `SyncForm.okPrefix_iff`, `toProfile_legal` | proved | unchanged |
| `toPowerData_flat` | proved | `toHumanModel_unweighted`; restated, the same proof idea |
| `toGame_inSyncDomain` | proved from `toGame_isSync` | unchanged in form |
| the examples `stepLaw_zero`, `pathLaw_eq_stepLaw`, `game_closed`, `pathLaw_eq_stepLaw2`, `stepLaw2_zero` | proved by computation | restated with `prodJoint`; one example with a correlated joint policy is added (two humans who always choose the same action) |
| `toGame_wf`, `toGame_instantSubmoves`, `toGame_waypointBeforeEnd` | open | restated without `factor` and `mass` |
| `toGame_nextWaypointAt` | open | restated: the factor is `δ (WaitLaw.units 1)`, the policy a joint one |
| `toPowerData_wf`, `toGame_isSync` | open | restated for `toHumanModel` and the new `IsSync` |
| `nextWaypointAt_eq` | proved | the same equation with δ and σ |
| `addGoal_wf` | proved | restated (the clause on policies); the same proof idea |
| `delay_form_wf`, `delay_not_wf` | proved | unchanged: they are about the form and about coverage |
| `prod_jointAction`, `prod_hasHorizon`, `prod_horizon_eq`, `prod_terminal_eq` | proved | unchanged: they are about the forms |
| `addHuman_wf`, `addHuman_stepLaw`, `prod_wf`, `prod_stepLaw` | open | restated for joint policies; `prod_stepLaw` takes two joint policies in place of two families of policies |
| `FinDist.Charges.of_prod`, `syncProd_isMove`, `syncProd_isTerminal` | proved | unchanged (the type loses `Rate`) |
| `IsSync.prod_hasHorizon`, `IsSync.prod_horizon_eq` | proved | unchanged in content; `humans.length` for `D.humans.length` |
| `IsSync.addGoal`, `IsSync.prod` | open | restated |
| `IsSync.prod_nextWaypointAt` | open, at a rate without discounting | restated without discounting and without `hd₁`, `hd₂` (Section 1.6) |
| `Trial/Power/Data.lean`: `Meas.apply_le_one`, `landingBound_one`, `Profile.Legal.legalFor`, `Profile.Legal.update` | proved | unchanged; the last two get companions for state policies |
| `FinDist.uniformOn`, `uniformOn_isProb` | proved | no longer used (they served the averaging measure); kept or removed, to be said in the batch |
| the toy data: `powerData_wf`, `powerData_flat`, `powerData_avgReadsInfo`, `game_landingBound` | proved | restated for the toy `HumanModel`; `powerData_avgReadsInfo` goes |

## 8. What the batch then changes

This section makes exact the checklist of Section 8 of `what-belongs-where.md`. Nothing of it is
started before the user has reviewed this note.

### 8.1 The procedure of plan Section 9.3

Plan Section 9.3 asks for a proposal (what changes and why, the alternatives considered, the
affected files, a migration plan), the user's approval, one batch in which all dependent files
are migrated, the full build, and a record in the decisions register. This note is the proposal.
The table lists every decided text that the batch touches; "frozen" are the choices L, fixed in
Stage 0.

| Decision | What changes | Ruling or answer | Alternatives, here |
|---|---|---|---|
| L2, states and carriers | `Rate` is no longer a parameter of `EventGameForm` | rulings 1, 7 | Section 1.4 |
| L4, rates | replaced: `pre` and `hold`; no `disc`, no `occ`; a weight function of the metric in place of a rate. Of the limits recorded on 3 December 2026, the first two lapse (Section 1.4) | rulings 1, 2, 7; the user on time, 4 December | Sections 1.3, 1.5, 9.1 |
| L6, labels and meaning maps | `GoalSpec` (`weight`) becomes `GoalSet` (`carrier`, `volume`); goal-conditioned policies are joint; the aiming map is read from them. Its risk "joint policies for goal profiles are not represented" is met; its refuting observation has occurred (Section 4.4) | ruling 8; answers 1 to 3 | Sections 3.3, 4.4, 9.1 |
| L7, laws as predicates | the clauses of `WF` on `disc` and `occ` go, one on `hold` comes; the laws of `HumanModel` are relative to a game form | as L4 | Sections 1.4, 5.4 |
| L11, policies and profiles | `Profile` stays, for individuals; `StatePolicy` is added, and the machinery is defined on it. The open point "a chance move that draws the profile of goals into the state" lapses | answer 3; ruling 3 | Section 4.4 |
| Decision 6, human models, with GO-3, EM-2, EM-3 | no goal average and no goal-averaging measure; the two primitives, as joint policies; goal weights become volumes; the aiming map is the conditioned policy at the goals with one target; the product hypothesis of EM-3 lapses | rulings 3, 4, 8, 9; answers 1 to 3 | Sections 3 to 5 |
| Decision 9, groups of agents | the text stays; its scope is added: individual policies, and all behaviour in the analyst's finest model | answer 3 | Section 4.5 |
| Decision 10, goal types | wording: a utility function is one kind of goal; trajectory goals form a goal set with labels `List C` | ruling 8; answer 2 | Sections 3.7, 3.8 |
| Decision 11, horizons | the sentence on the hazard is restated for a weight function | ruling 1 | Section 1.5 |
| Decision 13, policy model of the AI players | no change of substance; the behaviour of the non-robot players is read from the modeller's record | ruling 9 | Sections 4.3, 6.2 |
| Decision 14 (provisional) | rulings 9 to 11 are recorded with it: goal sets, relevant humans, beliefs about behaviour and decision procedures are per robot; a metric may read a hierarchy; models of partial scope must be natively possible | rulings 9, 10, 11 | Sections 0, 6.1, 6.4 |
| Question C22, the working default | "(b) until Stage 6" (flat models with ambiguity moves and a refinement relation) is overtaken: local refinement beneath a part of a coarser model must be native, that is alternative (a) or something more general that also admits two models neither of which contains the other. Items 1 to 3 of plan Section 5.9 (global levels, total state maps) are marked as not meeting the ruling; they are designed anew at Stage 6 (task 6.1) with this requirement and are not rewritten in the batch | ruling 11 | Sections 6.4, 9.4 |
| The glossary entry "Continuation value" and the sentences that terminal states "carry" such values | reworded: the values at terminal states are an argument of a formula; the glossary's meaning ("the part of the world that the model leaves out") is kept | ruling 11 | Section 6.4, point (b) |
| Decision 16, domains | wording: a domain is a set of pairs of an event game form and a modeller's model of the humans; a model of the first domain carries durations | ruling 2; Section 1.6 | Section 5.5 |
| Design principle 1 | "a correlated joint choice needs a chance sub-move" is replaced: a joint policy may be correlated in a coarse model | answer 3 | Section 4.4 |
| Design principle 3 | "of the pre-event kernels only R⁰ and the weights are stored" is replaced: the laws of the waiting times are stored, and discounting enters through the metric's weight function | rulings 1, 7 | Section 1.5 |

### 8.2 The order, and why three steps cannot be split further

The commit gate builds the main library and the trial library (`scripts/gate.sh`), and nothing
that does not compile enters the repository (rule 38). A change of the type `EventGameForm`
breaks every file that mentions it. So each of the steps 2 and 3 below is one commit across all
these files, and it is kept mechanical. Step 7 is of the same kind within the trial:
`Sync.lean` is imported by `Objects.lean` and `Operations.lean`. Drafts that do not compile yet
stay in private storage.
The main library has no `sorry` today and has none afterwards; new statements whose proofs are
not immediate are written in `Trial/` first (rule 37).

| Step | Files | What |
|---|---|---|
| 1. Plan and registers (one commit, rule 40) | `plan.md`: Sections 4.2, 4.4, 4.5, 4.7, 5.1 to 5.6, 5.9, 5.10, the decisions of Section 8.1, tasks 1.2, 2.1, 2.2, 2.4, 3.1, 3.2, 3.5, 7.2, 7.4, requirements R9 and R11, Section 7.3, Appendix A, a new entry "What changed"; `DECISIONS.md` (L2, L4, L6, L7, L11, core-design questions 6 to 8); `NAMES.md`; `notes/questions.md` (C1, C25, E12). For ruling 11, the seven places that refer to question C22 (plan Section 5.8, macro view; Section 5.9, closing paragraph, with a mark at its items 1 to 3; decision 14; tasks 2.15 and 6.1; requirement R2; question 8 of Section 10), and the registers `notes/questions.md` (C22), `notes/discrepancies.md` (HX-1) and `notes/materials.md` | the texts follow Sections 0 to 7 of this note |
| 2. Time (one commit) | new `SafeAgents/Core/Wait.lean`, imported in `SafeAgents.lean`; `Core/Fin.lean`; `Metrics/Goals.lean`; `Bridges/Mathlib.lean`; `Examples/Toy.lean`; `Trial/CoreSketch/Views.lean`; `Trial/GameTheoryBridge.lean`; `Trial/Power/*.lean`, changed only as far as needed to compile | `WaitPiece`, `WaitLaw`, the operations, the laws with their checker, change of scalars, `weightOf`; the field `hold`; δ in place of the rate (Section 1.7); `toGame` and `syncProd` with `hold`; all proofs of the main library kept |
| 3. Policies (one commit) | the same files | `StatePolicy`, `lift`, its laws, `closeWith`; the machinery on state policies (Section 4.3); the trial files changed only as far as needed to compile (`lift` at their profiles); if adopted, the two changes of `seqCap` and `capability` (Section 9.1, items 6 and 15) |
| 4. Weights of the metric | new `Trial/Models/Discount.lean` | `WaitPiece.discount`, `WaitLaw.discount`, `length`, the mean, and the statements of Section 1.5; promoted to `SafeAgents/Metrics/` once proved |
| 5. World model and goal sets | new `Trial/Models/World.lean`, `Trial/Models/Goals.lean` | `WorldModel`; `GoalSet` with its two subtypes, `HasIntegral`, `IsMerge`, `CapBelowVolume`, and the statements of Sections 2.3 and 3.4 to 3.6; nothing existing changes |
| 6. The record | new `Trial/Models/Humans.lean` | `HumanModel`, its laws and named properties; the toy record; nothing existing changes |
| 7. The first domain (one commit) | `Trial/Power/Sync.lean`; `Objects.lean` and `Operations.lean`, changed only as far as needed to compile | Sections 7.1 and 7.2; the correlated example. `Trial/Power/Data.lean` and `GoalSpec` (in `Metrics/Goals.lean`) go here, with their last user; the lemmas of `Data.lean` that are not about the record move to `Trial/Models/` |
| 8. Objects, then operations (two commits) | `Trial/Power/Objects.lean`; `Operations.lean` | Sections 6.3, 7.3 and 7.4 |
| 9. Notes and handover | `notes/power-axiomatics.md` (Sections 6.1 to 6.4, the specifications of parts (a) to (d)), `Trial/README.md`, `HANDOVER.md`, `NAMES.md` | brought in line; this note gets a line that says what was applied |

After step 9, part (e) of task 2.1, the 35 axioms, can be specified on the new types.

What the two mechanical steps touch, by the counts of Sections 1.7 and 4.4: in `Core/Fin.lean`
all 141 declarations lose the parameter `Rate`, 27 of them name a rate and 49 take a profile; in
`Metrics/Goals.lean` 34, 28 and 20.

### 8.3 What the batch does not contain

- No metric on a hierarchy, and no storage of records in a robot's state (Stages 5 and 6).
- No hierarchy of models of partial scope: no exits as a datum, no map of exits, no relation
  between the models of one robot (ruling 11; Stage 6). The batch records the requirement and
  keeps the boundary values an argument (Section 6.4).
- No meanings for prevention goals and no type for goals of the utility-function kind (tasks 2.2
  and 2.4).
- No denotation of a law of a waiting time as a measure on times, and so no statement that the
  standard weight is E[e^(−ωD)] (Stage 7).
- No proof of the agreement theorem (task 3.2); its statement changes form (Section 3.4).
- No change of the 35 axioms; part (e) follows the batch.

## 9. Open technical choices, and what is not settled

### 9.1 Technical choices, each with a recommendation

1. **How the machinery takes the discount.** (a) A weight function δ on laws of waiting times
   (recommended; Section 1.5). (b) A weight for each draw, `X → S.E → X → K`, which the metric
   computes from `hold`: slightly more general (the rate could depend on the state), and the
   lemmas on change of scalars are simpler; but nothing in the type then says that the weight
   comes from time. (c) No weight in the machinery at all: `linValue` already takes a
   contribution and a continuation weight for each move, and a metric could multiply both by the
   weight of the draw. This removes `preAt`, `moveLawAt` and `stepAt` with about ten lemmas, but
   every metric must then multiply twice, by hand, and the proofs of the main library change
   beyond renaming. All three give the same values where the weights are not negative.
2. **Fixed times as whole numbers of a time unit** (recommended), or as scalars. With scalars a
   metric could not compute γ to the power of the time.
3. **Equality of laws in `InstantSubmoves` and `IsSync`**: literal equality of the data,
   `= WaitLaw.none` and `= WaitLaw.units 1` (recommended; the images of `toGame` satisfy it by
   definition), or an equivalence of laws. An equivalence is needed at the latest for summaries;
   it can be defined then, as "the same weight under every multiplicative weight function".
4. **Ψ**: a weighted list (recommended) or a function on the states; a companion record
   (recommended), a field of the game form, or a plain argument (Sections 2.3 and 2.4).
5. **The carrier of a goal set**: a predicate on labels (recommended; it admits the trajectory
   goal sets, and a listed set is a special case), or a list as today (then a trajectory goal
   set is not a goal set but a family of truncations), or a Boolean function.
6. **The aiming map.** `seqCap` takes the list of its stages, each a cell with the policy used
   while that cell is the next target (recommended), so that the count reads `H.cond h [c]`
   directly. Or `AimPolicy`, a function on sets of states, stays, with a map from cells to
   labels as in today's `GoalPolicy.aimVia`. The first changes 9 declarations of
   `Metrics/Goals.lean` more deeply than a renaming.
7. **Joint policies in the event game form**: option (i) of Section 4.4 (recommended), (i′) as a
   fallback, (ii-b) if the core is to stay untouched at the price of a device in every model.
8. **The conditional laws of a joint policy in the first domain**: division with a default at
   prefixes of mass zero (recommended), or legality asked only at states that can be reached.
9. **The relevant humans**: a field and an argument (recommended), and the field a function of
   the state (recommended) or a constant list (Section 5.3).
10. **The name of the record**: `HumanModel` is a working name (Section 5.1).
11. **The place of the new trial files**: a folder `Trial/Models/` beside `Trial/Power/`
    (recommended), so that the trial already shows which types are common to the libraries.
12. **`CountObject`**: kept as an object of its own with the type of `IPObject` (recommended), or
    dropped in favour of `IPObject` on trajectory goal sets (Section 6.3).
13. **`FinDist.uniformOn`**: no longer used once the averaging measure is gone; keep it in the
    trial as a utility, or remove it.
14. **A marker for exits** (Section 6.4, point (a)): none now (recommended), because the map of
    exits of a hierarchy will mark them and nothing in Stage 2 would read a marker; or a field
    `exit : X → Bool` of `WorldModel` now, with the law that an exit is terminal.
15. **The boundary values of a sequence goal** (Section 6.4, point (b)): `cont : X → ℕ → K` in
    `seqConst`, `seqCap` and `capability` (recommended, since these declarations change in the
    batch in any case); or `X → K` as today, until Stage 6.
16. **Boundary values and the abstract objects** (Section 6.4, point (b)): the twelve objects
    stay objects of models without exits (recommended; the first domain is the paper's setting,
    and the type of the family of boundary values depends on how the goals of two models
    correspond, which is open); or each object takes a family of boundary values now, and all
    35 axioms carry it.

### 9.2 Readings, to be corrected if wrong

- **Ruling 10.** Each robot has its own decision procedure, which may combine several metrics.
  The review's reading: the metrics that a robot uses, and hence their parameters (the exponents
  ζ, ξ, η, ρ; ω and γ), are per robot too. The analyst may then
  evaluate a robot's metric with that robot's parameters, or a metric of the analyst's own. In
  the types nothing depends on this reading: parameters are fixed with an object (Section 6.2).
- **Ruling 11.** The review's reading is recorded with the ruling (`what-belongs-where.md`,
  Section 1): no model is assumed to be total; two models neither of which contains the other
  are covered; a robot's hierarchy is a value in its state, not a fixed index of types. And
  from Section 6.4, point (d): "per robot" (ruling 9) means one goal set for each human, one
  list of relevant humans and one belief about behaviour *for each model that the robot
  holds*.
- **The first domain has no volumes** (Section 7.1): it is read as the paper's setting, with the
  volume 1 for every goal. Axioms that vary volumes would need a wider domain.
- **Per-human goal sets with their own meaning maps** (Section 3.9): today one `GoalSpec` gives a
  label the same meaning for all humans. With one `GoalSet` for each human, a label could mean
  different things for different humans. Nothing uses this freedom; a law could exclude it.

### 9.3 Not settled, and what the specification cannot honour as stated

1. **"Uncorrelated on the analyst's finest continuous model."** The analyst's finest model is
   continuous and belongs to the measurable layer (Stage 7). The finite layer can define the
   property (`StatePolicy.Uncorrelated`), and a finite model that the analyst designates as
   finest can be asked to have it. That every coarser joint policy is realisable by uncorrelated
   finer ones cannot be stated before hierarchies exist (Section 4.5).
2. **"Fit the true law sufficiently well."** The family can express the laws that were asked
   for. Over the rational numbers a model with clocks and fixed times together is an
   approximation, and the standard weight is then bounded by 1 only under the condition of
   Section 1.5. No measure of the quality of a fit is specified.
3. **The family is not closed under the race of composite laws** (Section 1.3). This is the
   point at which "specialised later where necessary" will be needed first, should models
   without common steps be combined.
4. **Metrics on a hierarchy** are not designed (Section 6.1), nor is the storage of a robot's
   records in its state (Section 5.5), nor the hierarchy of models of partial scope that ruling
   11 asks for (Section 6.4). Within the last, two points are open that touch this note:
   - how the goal sets of different models of one robot relate: whether a label has a meaning
     in each model, how the volumes of a goal in two models are related when one covers only a
     part of the other, and how the conditioned policies, Ψ and the relevant humans are
     related;
   - whether the arguments of `Staged.linear` suffice for a formula that refines a single pair
     of a state and an action by a finer model (Section 6.4, point (b)).
5. **"Who is alive at a state"** has no datum of its own. It shows only in `relevant`, which is
   the modeller's and not the world's. No model of the trial has births.
6. **The recursion of LP** relates values for one fixed list of counted humans. A metric that
   reads the list afresh at each state has no such recursion between its values at different
   states. This is an observation for the T and L axioms of part (e), not a decision.
7. **Assumption A at sub-moves** (question E12) is as open as before.
8. **Whether each `cond h g` must be defined for humans who are not relevant.** The fields are
   total functions, and the laws speak of the relevant humans only, as today (plan L7).

### 9.4 Hierarchies: the direction is settled by ruling 11

The example of ruling 10 has a long-term level of wide scope and a short-term level "restricted
to what can happen until the next high-level state change": a local refinement beneath one
coarse step. Plan Section 5.9 says of its own hierarchy ("global levels, total state maps, one
option per coarse action") that it does not express local sub-models; this was the open
question C22 (register HX-1), with a working default against local refinement. Ruling 11 settles
the direction: models of partial scope that overlap only in parts of reality must be natively
possible. The default is overtaken (Section 8.1), the hierarchy is designed at Stage 6 with
this requirement, and Section 6.4 checks that the single-level design of this note permits it.

### 9.5 Statements derived but not checked by a second route

All are marked **[one route]** where they stand:

- the family is closed under the elimination of states (Section 1.3);
- the restated sentence on the terminal hazard (Section 1.5);
- the restated statement of independence for products, and the factor of one time unit
  (Section 1.6);
- uniqueness of the integral over a goal set, and its existence for a trajectory goal set in a
  finite model (Section 3.4);
- merging states merges trajectory goals; the direction of the inequality without
  proportionality (Section 3.5);
- the landing bound implies Assumption A for every sequence (Section 3.6);
- the chain rule for the conditional laws of a joint policy (Section 4.3);
- volumes multiply under the product of models (Section 7.3);
- the sentence on the terminal hazard needs the boundary value 0 only at the state to which
  the hazard leads; the boundary value of a sequence goal at an exit depends on the number of
  cells passed; a meaning map into models of different types lies one universe up while the
  codes stay in `Type` (Section 6.4).

No Lean code of this note has been compiled.
