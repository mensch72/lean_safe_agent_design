# Models after the rulings of 3 and 4 December 2026: specification

Status: a specification for the user's review (plan Section 8.7, rule 35: specification before
code). Nothing in it is applied: no Lean file, no decision text of `plan.md` and no entry of
`DECISIONS.md` is changed by this note. It makes exact what `what-belongs-where.md` records: the
user's rulings 1 to 10 of that note, the accepted design for time, and the answers to its four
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

## 0. Whose model: who holds what (rulings 9 and 10)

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

