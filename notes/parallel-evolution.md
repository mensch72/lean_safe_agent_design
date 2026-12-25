# The independent parallel evolution: specification of task 2.19 (b) to (d) (draft)

Draft of 13 December 2026, written before the trial files of the task (plan rule 35). The frame is
plan task 2.19 (Section 7.4, Stage 2), rulings 47 and 48 (`DECISIONS.md`;
`notes/what-belongs-where.md`, entries 47 and 48), the Round domain and its synchronous product
(task 2.1 (b), (d); `Trial/Power/Round.lean`, `Trial/Power/Operations.lean`,
`EventGameForm.syncProd`, ruling 39), and `notes/model-design.md`, Sections 2.2, 2.3, 2.7, 2.11,
2.13, 2.14 and 9. Part (a) of the task, the type `D` of laws as a parameter of the form, is in the
core since 12 December 2026 (`SafeAgents/Core/Wait.lean`, `EventGameForm`, `TimeInState`, `NoWait`,
`WaitWF`). This note is phase 1 of parts (b) to (d). It puts no Lean file into the repository; phase
2 writes the trial files after the main session has reviewed it.

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*Since phase 2 (Section 10): Sections 1 to 9 are the specification of phase 1, written before ruling
55. `parT`, the product with the redraw and the order of the components at ties, was not built, and
no name with `parT` is in Lean. The product is `parA`, with the pending draw in the state and one
joint event at a tie. On `parA` the statements of Sections 4.2, 5.1 and 5.2 on the law at common
times, on (PE1) and on (PE2) need further hypotheses, named there. On `parC` two statements of
Section 1.2 do: `parC_wf` asks `0 ≤ Λ₁`, `parC_gac_and_add_or` asks `0 ≤ ω`. The definitions are in
`SafeAgents/Models/Domains/Parallel/`, the theorems on capabilities in `SafeAgents/Power/Axioms/`
(files `Par*.lean`).*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. This
note states what holds, what fails and what is open on the product, with the counterexample where
something fails. Each reading of a condition is a statement of its own.

**The task in the user's words.** "two models evolving on the same continuous time axis
independently side by side, with a race between their decision points determining who moves next and
in which of the two models" (ruling 47 (c)); "the framework must use a fully general type of
duration law. the current world time can easily be assumed part of the state since models are
acyclic anyway" (ruling 48).

**Words.** The two forms are the *components*, 1 and 2. A component's *event time* is the time at
which its next event happens (its decision point). The component whose last move was not the latest
has a *pending* event; its *age* is the time since its last event. A *tie* is two events at one
time. A *product policy* lets each component's movers read their own component's information state
only. A goal g of a component is *persistent* if every move from a state in g lands in g. A
component is *decided at once* at r if r has one event, of duration 0, a chance move to terminal
states, and every goal that contains r contains all states reached from r.

**Status marks.** [compiled in scratch]: the definition or statement was type-checked against the
library in a private scratch file on 13 December 2026, with the lock and `scripts/check.sh`;
[evaluated in scratch]: the number was computed there by `decide +kernel`; [by hand]: a proof on
paper in this note, not checked; [checked, 11 December]: proved by hand and checked by computation
and independently on 11 December 2026 (plan task 2.19 (d)), in continuous time, not on event game
forms; [proposed]: a definition proposed here. In the tables of Section 1: P, to be proved in phase
2; S, stated, may stay `sorry` (rule 37) and is attempted; E, evaluated by the kernel; V, an
optional variant.

**Labels.** (PE1) to (PE4) are this note's names for four results on (I7) for the parallel evolution
in continuous time, each [checked, 11 December]: (PE1) for persistent goals, the capability of the
pair is at least the product of the capabilities; (PE2) if one component is decided at once, the
capabilities multiply, provided no event of duration 0 is pending at the other; (PE3) a consequence
for the level I on (G1) models; (PE4) with goals read as "each part attained while it is relevant",
the capabilities multiply. Sections 5.1 to 5.3 state them.

Contents: 1, what phase 2 delivers; 2, the product; 3, what the product needs of `D`; 4, statements
of (c); 5, statements of (d); 6, examples over ℚ; 7, open points; 8, what is not in this step; 9,
findings.

---

## 1. What phase 2 delivers

Four trial files in a new folder `Trial/Parallel/`. None changes the core, `Models/Goals.lean`,
`Power/Metrics.lean` or another trial file. General declarations are in the namespace `SafeAgents`,
so that they can move to `Models/Domains` (the operations on models, plan Section 7.3) unchanged;
the examples are in `SafeAgents.ParallelExample`. The names are proposals, fixed in phase 2 and
entered in `NAMES.md` by the main session.

- `Trial/Parallel/Product.lean`: the signature, the phase, the product with the world time in the
  state (`parT`), its laws, and the record. Imports `Trial.Power.Operations` (`GameSig.IsMatching`,
  `FinDist.prod`, `Meaning`, `GoalSet`, `InfoPolicy.prod` as the pattern).
- `Trial/Parallel/Clocks.lean`: the product of forms whose waits are clocks or instants (`parC`),
  and (d) on it. Imports `Trial.Parallel.Product` and `SafeAgents.Power.Metrics`.
- `Trial/Parallel/Relations.lean`: (c), and (d) on `parT`. Imports `Trial.Parallel.Product`,
  `Trial.Power.Operations` (`IsRound`, `syncProd`, `HasHorizon`, `nextWaypointAt`) and
  `Trial.Models.Discount` (`expFactor`, `WaitLaw.fixed_wf`).
- `Trial/Parallel/Examples.lean`: the examples of Section 6. Imports the three files.

**When a test passes** (as in `notes/steerability.md`): if its statements can be written and proved
against the core as it is. A statement that cannot be written or proved without a change of the core
is a finding for the note of Checkpoint 2, with the change it would need. The definitions marked
[compiled in scratch] below elaborate against the library as it is, and the numbers of Section 6
were evaluated by the kernel there.

### 1.1 Declarations of `Trial/Parallel/Product.lean`

K is a linearly ordered field where the race is used (it compares event times and divides by a
survival mass), a semiring elsewhere.

| Proposed name | Type, in words | Mark |
|---|---|---|
| `Side` | the two components, `fst` and `snd` | P* |
| `ParPhase` | the phase of a product state: `start`; `ended c` (the last move was component c's and ended its event); `inEvent c` (it did not) | P* |
| `GameSig.par S₁ S₂ κ` | the signature of the product along a matching: movers and kinds of S₁; event types `S₁.E ⊕ S₂.E`; information states `S₁.B × S₂.B`; actions `S₁.A ⊕ S₂.A`; the owner of `inr e` is `κ (S₂.owner e)`; the menu of `inl e` (of `inr e`) is the menu of e at the first (second) part of the information state, injected | P* |
| `FinDist.condOn d ok` | the entries of a weighted list that pass the test `ok`, renormalised to the mass 1; the empty list if their mass is 0 | P* |
| `FinDist.race d₁ d₂ τ₁ τ₂ f₁ f₂` | the race of two weighted lists of draws with event times: each pair of draws goes to the earlier one, to the first at a tie; an empty list is an event that never comes | P* |
| `parTime t₁ t₂` | the time of a product state: `max (t₁ x¹) (t₂ x²)` | P* |
| `EventGameForm.EventTimes G t τ` | named predicate, three clauses: a move that ends an event lands at the time `τ y` of its pre-event state y; along the sub-moves of an event `τ` is kept; no draw has an event time before the time of its source | P* |
| `EventGameForm.ParMatched G₂ μ κ` | named predicate: every owner j of a draw of `G₂` has `μ (κ j) = j` | P* |
| `EventGameForm.parT G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂` | **the product with the world time in the state**, an `EventGameForm (GameSig.par S₁ S₂ κ) (X₁ × X₂ × ParPhase) K D` (Section 2) | P* |
| `condOn_isProb`, `race_isProb` | the conditioned list of a probability with non-zero passing mass is a probability; the race of two probabilities is one; of a probability and the empty list, that probability | P |
| `parT_isMove` | a move of the product is a move of one component, the other component and its state unchanged, with the phase set by the waypoint flag | P |
| `parT_rankLaw` | the rank laws of the components give that of the product (rank: the sum) | P |
| `parT_wf` | `WF` of the product from `WF` of both components, `IsMatching`, `ParMatched`, the first clause of `EventTimes` for both, and `∀ d, 0 ≤ d → WaitWF.WF (fixed d)`, `WaitWF.WF NoWait.noWait` | P |
| `parT_timeInState` | `TimeInState fixed parTime` of the product, from the sub-move clause of `TimeInState` of both components | P |
| `parT_instantSubmoves` | `InstantSubmoves` of the product from that of both components | P |
| `parT_waypointBeforeEnd` | `WaypointBeforeEnd` of the product from that of both components | P |
| `parT_pre_race` | the law of the next draw at a phase other than `inEvent`: the probability that component 1's draw p comes first is its conditioned weight times the conditioned mass of component 2's draws whose event time is not earlier (later, for the tie) | P |
| `Profile.par`, `InfoPolicy.par` | product policies: each component's law reads its part of the information state (for `InfoPolicy`, the parts of the matched believed players, as `InfoPolicy.prod`) | P* (`Profile.par`) |
| `liftInfo_par` | the lift of `InfoPolicy.par` is the product of the lifts, at event types whose owners are believed players | P |
| `Meaning.par`, `GoalSet.par` | a pair of reach goals is attained where both hold, read at the pair of component states (the phase ignored); a pair of goals of other kinds is never attained; volumes multiply, aims pair | P |
| `HumanModel.par`, `WorldModel.par` | the record of the product: own and relevant movers, goals, goal-wise product policies as in `HumanModel.prod`; the world model with the product of the weights at the phase `start` | P |
| `parA` | the variant with the pending draw in the state (Section 2.10) | V |
| `parA_law` | under the lift of a profile the path law of `parA`, with the pending draw forgotten, is that of `parT` | V, S |

P*: compiled in scratch as the definition below; phase 2 restates it and adds the docstrings.

### 1.2 Declarations of `Trial/Parallel/Clocks.lean`

| Proposed name | Type, in words | Mark |
|---|---|---|
| `clockLaw Λ` | the clock of rate Λ in the finite family, `FinDist.pure [WaitPiece.clock Λ]` | P* |
| `rateAt G Λ x` | the rate of a component at x, 0 at a terminal state | P* |
| `EventGameForm.ClockLaws G clock Λ inst` | named predicate: every move from an instant state has no wait, every other move the clock of the rate of its source | P* |
| `EventGameForm.OneMoveEvents G` | named predicate: every charged draw ends an event | P |
| `EventGameForm.Persistent G g` | named predicate: every move from a state in g lands in g | P |
| `EventGameForm.DecidedAtOnce G inst g r` | named predicate: r is instant, every move from r lands at a terminal state, and if r is in g so is every landing of r | P |
| `EventGameForm.parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂` | **the product of forms whose waits are clocks or instants**, on `X₁ × X₂` (Section 2.7) | P* |
| `parC_rankLaw`, `parC_wf` | the laws of the product, with `ClockLaws`, `OneMoveEvents`, positive rates at timed states that are not terminal | P |
| `discount_clockLaw` | `WaitLaw.discount ω χ (clockLaw Λ) = Λ / (Λ + ω)` | P |
| `parC_rates` | at a state where neither component is instant, the product's draw law times `r₁ + r₂` is component 1's draw law times `r₁` plus component 2's times `r₂` (the jump intensities add: Q = Q¹ ⊗ I + I ⊗ Q²) | P |
| `parC_gac_terminal_right` | at `(x¹, t²)` with t² terminal, the capability of a pair goal is that of g¹ at x¹ if t² ∈ g², else 0 | P |
| `parC_gac_pair_ge` | **(PE1)** with persistent goals, product policies and ω ≥ 0: `gac g¹ x¹ * gac g² x² ≤ gac (g¹ × g²) (x¹, x²)` | P |
| `parC_gac_pair_eq_rate_zero` | at ω = 0 the two sides are equal | P |
| `parC_gac_and_add_or` | with persistent goals, `gac (g¹ × g²) + gac (g¹ ∨ g²) = gac g¹ + gac g²` at every pair | P |
| `parC_gac_decided` | **(PE2)** if component 2 is decided at once at r and x¹ is not instant: `gac (g¹ × g²) (x¹, r) = gac g¹ x¹ * gac g² r`, for every goal g¹ and every ω | P |

### 1.3 Declarations of `Trial/Parallel/Relations.lean`

| Proposed name | Type, in words | Mark |
|---|---|---|
| `EventGameForm.stateAt G t T σ x₀` | the law of the state at the time T: the landing state of the last waypoint move with landing time at most T on the play from x₀ under σ (x₀ if there is none); events at T are read | P |
| `roundTime T`, `roundEventTime T` | for a horizon `T : X → ℕ`: the time `-(T x)` and the event time `1 - T y` | P |
| `IsRound.timeInState`, `IsRound.eventTimes` | a member of the Round domain with a horizon has the time in the state and event times with these two functions | P |
| `parT_sync_two_events` | **(c1)** on the Round domain, equal horizons, product policies: two events of the product from `(x₁, x₂, φ)`, φ `start` or `ended snd`, have the law of one round of `syncProd`, mapped to `(z₁, z₂, ended snd)`, for every weight with `δ (fixed 0) = 1` and `δ NoWait.noWait = 1` | S |
| `parT_sync_gac_persistent` | **(c1′)** under the same hypotheses, the capabilities of a pair of persistent goals agree at round states | S |
| `parT_stateAt_prod` | **(c2)** under product policies, from a start pair with equal times: the law of the pair of component states at the time T is the product of the components' laws at T | S |
| `parT_stateAt_prod_list` | **(c2′)** the same for the joint law at finitely many times T₁ ≤ … ≤ Tₙ | S |
| `parT_gac_pair_ge` | **(PE1)** on `parT` over ℝ with `WaitLaw.discount ω (expFactor ω)`, ω ≥ 0 | S |
| `parT_gac_decided` | **(PE2)** on `parT`: component 2 decided at once at r with event time `t₂ r = t₁ x¹`, and no draw of x¹ with event time `t₁ x¹` | S |

### 1.4 Declarations of `Trial/Parallel/Examples.lean`

| Proposed name | Content | Mark |
|---|---|---|
| `ClockExample` | Section 6.1: the race kernel, the weighted kernel to the next state, (PE1) strict, the disjunction identity, ω = 0, (PE2) | E, all [evaluated in scratch] |
| `FixedExample` | Section 6.2: the wait given its age | E, [evaluated in scratch] |
| `TieExample` | Section 6.3: the order of the components at a tie changes a capability | E, [evaluated in scratch] |
| `ObserveExample` | Section 6.4: a mover who sees the other component's landing at a tie | E, [evaluated in scratch] |
| `RoundTieExample` | Section 4.1: on two members of the Round domain a non-persistent pair goal has the capability χ(1) in the product and 0 in `syncProd` | E |

---

## 2. The product

### 2.1 Two constructions, and why there are two

The product is a form of the finite layer only for two classes of components [by hand]:

- **With the world time in the state** (ruling 48 (b); `TimeInState`). The wait of every move is a
  fixed duration given its source and landing states, and the randomness of a wait is in the draws.
  In the finite layer this is possible exactly when every law is a finite mixture of fixed durations
  (`notes/model-design.md`, Section 2.14). The race compares event times, which are numbers read
  from the states; the product needs of `D` only a law of a fixed duration (Section 3). This is
  `parT`, the definition of the task.
- **With memoryless waits**: clocks whose rate is a function of the source state, and instants
  (events of duration 0). The age of a pending clock does not matter, so the time need not be in the
  state; the race of two clocks is a clock (Section 2.2 of that note). This is `parC`. Clocks are
  not finite mixtures of fixed durations, so `parC` is not a case of `parT`; the two agree where
  both apply (only instants and no waits).
- **Not a finite form**: a component with a pending fixed duration against one with a clock. The
  clock's event time is continuously distributed, and the remaining part of the fixed wait depends
  on it, so the states reached form a continuum. The product of general laws belongs to the
  measurable layer (Section 2.11).

### 2.2 Signature: movers, event types, information, actions, menus

Along a matching of the movers, as the synchronous product (ruling 39; `GameSig.IsMatching`):

```lean
def GameSig.par (S₁ S₂ : GameSig) (κ : S₂.M → S₁.M) : GameSig where
  M := S₁.M
  E := S₁.E ⊕ S₂.E
  B := S₁.B × S₂.B
  A := S₁.A ⊕ S₂.A
  kind := S₁.kind
  owner := fun e => match e with
    | .inl e => S₁.owner e
    | .inr e => κ (S₂.owner e)
  menu := fun e b => match e with
    | .inl e => (S₁.menu e b.1).map Sum.inl
    | .inr e => (S₂.menu e b.2).map Sum.inr
```

[compiled in scratch]. An event of the product is an event of one component, so event types and
actions are disjoint unions, unlike the pairs of `GameSig.prod`. The information of a mover i of the
product at `(x¹, x², φ)` is `(G₁.info i x¹, G₂.info (μ i) x²)`, as in `syncProd`: the matched mover
sees both its component information states, each at the component's state at its last event. The
menu of `inr e` reads the second part of the information state of the owner `κ j`, which is j's
information exactly where `μ (κ j) = j` (`ParMatched`); for players `GameSig.IsMatching` gives it,
for chance and ambiguity movers it is a hypothesis. With it, `kind (κ j) = S₂.kind j` follows from
`IsMatching.kind_eq`, so chance stays chance.

### 2.3 States: what must be in the state

The state of `parT` is `X₁ × X₂ × ParPhase`: the two component states at their last moves, and the
phase. What each part is for [by hand]:

- **The times and the ages are in the component states.** With `TimeInState`, `t₁ x¹` is the time of
  component 1's last event, which is when its pending wait began; the current time is
  `parTime x = max (t₁ x¹) (t₂ x²)` (the time of the product's last event); the age of the pending
  wait is `parTime x - t₁ x¹`. No separate record of times or ages is needed (ruling 48 (b)).
- **The pending draw need not be in the state.** What remains of the pending wait is redrawn after
  every event: component j's draw law at `x^j`, conditioned on its event time not being before the
  current time (`FinDist.condOn`). This is the law of the pending draw given the history: the
  history after j's last event reveals of it only that its event has not come yet, since nothing of
  the product reads it (the other component's movers see `x^j`, not j's pre-event state), and j's
  draws depend on `x^j` only, also when j's movers observe the other component. Conditioning twice
  is conditioning on the later time, so the redraws are consistent. The construction with the
  pending draw in the state gives the same law under policies that do not read it (Section 2.10;
  `notes/model-design.md`, Section 2.14, where this was checked by exact computation).
- **The phase is needed.** (i) *Sub-moves*: after a move of component c that does not end its event,
  c moves again (no event of the other comes between the sub-moves of one event); `inEvent c`
  records this. (ii) *Ties*: whether component 1's pending event may still fall at the current time
  depends on whether component 2's last event, at that time, came after it. With the order of the
  components (Section 2.8) it may at the phase `start` and may not at `ended snd`; the pair
  `(x¹, x²)` and the times do not tell the two apart when `t₁ x¹ = t₂ x²` and a draw of x¹ has the
  event time `t₁ x¹`.

So the state is `(x¹, x², phase)`; the current time and the start times of the pending waits are
functions of it; nothing else is needed for a form whose laws are attached to moves.

### 2.4 The race: the pre-event kernel

The race reads the event time of a component's next event at its first draw. Under condition 1 of
`notes/model-design.md`, Section 2.5, with `TimeInState`, every move that ends the event lands at
one time, a function of the event's start state and first draw. `EventTimes G t τ` names it as a
function `τ` on pre-event states:

```lean
structure EventTimes [Zero K] [LE K] (G : EventGameForm S X K D) (t τ : X → K) : Prop where
  land_time : ∀ m, G.IsMove m → G.wp m.e m.y = true → t m.dst = τ m.y
  keep : ∀ m, G.IsMove m → G.wp m.e m.y = false → ∀ p, (G.pre m.dst).Charges p → τ p.2 = τ m.y
  not_past : ∀ x p, (G.pre x).Charges p → t x ≤ τ p.2
```

[compiled in scratch]. `τ` is separate from `t` because in the Round domain a draw does not change
the state (`IsRound.draw_same`): the pre-event state of a round's first draw is the round state, at
the time k, and its event time is k + 1. Forms whose every event is one move and whose pre-event
states record the time of the event have `τ = t`.

The product's draw law, with `t := parTime x` and `emb₁`, `emb₂` the injections of a component draw
into a product draw (the other component and the phase unchanged):

```lean
  pre := fun x => match x.2.2 with
    | .inEvent .fst => (condOn (G₁.pre x.1) fun p => decide (t ≤ τ₁ p.2)).map emb₁
    | .inEvent .snd => (condOn (G₂.pre x.2.1) fun p => decide (t ≤ τ₂ p.2)).map emb₂
    | φ => race
        (condOn (G₁.pre x.1) fun p =>
          if φ = .ended .snd then decide (t < τ₁ p.2) else decide (t ≤ τ₁ p.2))
        (condOn (G₂.pre x.2.1) fun p => decide (t ≤ τ₂ p.2))
        (fun p => τ₁ p.2) (fun p => τ₂ p.2) emb₁ emb₂
```

[compiled in scratch]. For the component that moved last the condition is vacuous (`not_past`), so
its draw is fresh; for the other it is the survival to the current time, strict for component 1
after a move of component 2 (the order at ties). Inside an event the condition is vacuous on every
state that the product reaches; it is kept so that the product is well-formed at every state, also
at pairs that no play reaches (where it may leave no draw, and the state is terminal).

### 2.5 Landing, duration laws, waypoint flags, rank

- **Landing.** `land (inl e) y (inl a)` is component 1's landing law at `y¹`, with the landing state
  `(x¹′, y², ended fst)` if the move ends the event and `(x¹′, y², inEvent fst)` otherwise;
  symmetrically for `inr`; an action of the other component gets the empty law (it is on no menu).
- **Duration laws.** `hold m = fixed (parTime m.dst - parTime m.src)` if m ends an event, and
  `NoWait.noWait` otherwise. Under `EventTimes` the landing time is the winner's event time, so this
  is the winner's remaining wait: its own fixed duration minus its age. The product does not read
  `G₁.hold` or `G₂.hold`; their relation to the product's laws is through `TimeInState` and
  `EventTimes` of the components.
- **Waypoint flags.** That of the component that moves (`parWp`). At a tie the product passes
  through a waypoint at which one component has made its event of that time and the other not yet
  (Section 2.8).
- **Rank.** `rank x = G₁.rank x¹ + G₂.rank x²`. Every product move is a move of one component, so
  the rank laws carry over.

### 2.6 Well-formedness and the named predicates, with hypotheses

| Statement | Hypotheses | Reason |
|---|---|---|
| `parT_wf` | `G₁.WF`, `G₂.WF`; `IsMatching μ κ`, `ParMatched G₂ μ κ`; `EventTimes.land_time` of both; `fixed d` well-formed for `0 ≤ d`; `NoWait.noWait` well-formed; K a linearly ordered field | `pre_nonneg`, `pre_mass`: conditioning keeps non-negative weights and gives the mass 1 or the empty list, and the race of probabilities is one; `menu_ok`, `chance_forced`: the menus are injected component menus (`ParMatched`, `kind_eq`); `land_prob`, `rank_lt` from the components; `hold_wf`: the landing time `τ y` passed the condition, so the duration is not negative |
| `parT_rankLaw` | the rank laws of both | as above |
| `parT_timeInState` | the sub-move clause of `TimeInState` of both | the product's laws are defined from `parTime`; a sub-move keeps the component's time and so `parTime` |
| `parT_instantSubmoves` | `InstantSubmoves` of both | at `inEvent c` only c draws, from its state, which is its own pre-event state |
| `parT_waypointBeforeEnd` | `WaypointBeforeEnd` and `EventTimes` of both | a play of the product ends where both components have ended, after a move that ends an event |

`AmbiguityObservesState` is not claimed for the product: two product states that differ only in the
phase give every mover the same information. A variant whose ambiguity movers also observe the phase
satisfies it where both components do [by hand]; it is not built in this step.

### 2.7 The product of forms with clocks and instants

For components whose every event is one move (`OneMoveEvents`) and whose laws are clocks of the rate
of the source or no wait at instant states (`ClockLaws`):

```lean
  pre := fun x =>
    let r₁ := rateAt G₁ Λ₁ x.1
    let r₂ := rateAt G₂ Λ₂ x.2
    if inst₁ x.1 && !G₁.isTerminal x.1 then (G₁.pre x.1).map emb₁
    else if inst₂ x.2 && !G₂.isTerminal x.2 then (G₂.pre x.2).map emb₂
    else if r₁ + r₂ = 0 then FinDist.zero
    else (((G₁.pre x.1).reweight fun _ => r₁ / (r₁ + r₂)).map emb₁).add
      (((G₂.pre x.2).reweight fun _ => r₂ / (r₁ + r₂)).map emb₂)
  hold := fun m => if (the moving component is instant at m.src) then NoWait.noWait
    else clock (rateAt G₁ Λ₁ m.src.1 + rateAt G₂ Λ₂ m.src.2)
```

[compiled in scratch; the `hold` field is printed in words here]. The state is `X₁ × X₂`: no time
and no phase, since an instant component moves first (component 1 first if both are instant) and two
clocks tie with probability 0. The minimum of two independent exponential times of rates Λ¹ and Λ²
is exponential of rate Λ¹ + Λ², independent of which rings first, and the clock that has not rung is
again exponential of its rate [standard]; so the law `clock (Λ¹ + Λ²)` on every move of a race, with
the winner drawn with the probabilities Λ^i/(Λ¹ + Λ²), is the law of the parallel evolution. The
condition that the rate depends on the source state only is needed (`notes/model-design.md`, Section
2.14: rates 1 and 3 on two moves of one state against a clock of rate 2 give the slow move with the
probability 5/8 after the other's event, not 1/2). Sub-moves are not covered in this step.

### 2.8 Simultaneous events (ties)

The working rule of the trial is **the order of the components**: at one time, all events of
component 1 come before any event of component 2 (lexicographic in time and component), and a
component inside an event finishes it first. It is the rule that Section 2.13 of
`notes/model-design.md` gives for ties between guards within one model, and it is defined on all
forms without further state. The plan names one joint sub-move as the other option; it is not
specified here (question QP1, Section 7.2). What depends on the rule [by hand, and the examples]:

- **Under product policies, the law of the pair of states after all events of one time does not
  depend on the order**: the two components' events of that time are independent given the states
  before it.
- **A capability of a pair goal can depend on it**: at the waypoint between two simultaneous events
  one component has moved and the other not, and a pair goal can hold there for an instant. In
  `TieExample` (Section 6.3) the pair has the capability 0 with one order and 1/2 with the other;
  `C¹ C² = 1/2`. For persistent goals the instant changes nothing: the pair then also holds after
  the second event of that time.
- **With policies that read the other component, the law depends on it**: the movers of component 2
  see component 1's landing of the same time before they act (`ObserveExample`, Section 6.4).

### 2.9 Information, goals g¹ × g², goal-wise product policies

- **Information**: as Section 2.2. The finite layer represents a component between its events by its
  state at its last event; a mover who observes it sees that state (`notes/model-design.md`, Section
  2.14).
- **Product policies**: `Profile.par π₁ π₂` reads `b.1` at events of component 1 and `b.2` at those
  of component 2; `InfoPolicy.par` does the same for joint policies, reading the matched believed
  players' parts as `InfoPolicy.prod` does. Policies that read both parts are policies of the
  product too; (c) and (d) speak of product policies, where they say so.
- **Goals**: `Meaning.par` of two reach goals is the reach goal "both hold" at the pair of component
  states, with the phase ignored, as printed in (I7); with first-hit semantics at waypoints it is
  attained at the first waypoint of the product where both hold. A pair of sequence goals is not a
  sequence goal of the product (the two components' waypoints interleave); it is not defined.
- **Goal-wise product policies**: the believed behaviour of the record while h aims at the pair
  `(a¹, a²)` is `InfoPolicy.par` of the behaviours for a¹ in component 1 and for a² at the match of
  h in component 2 (`HumanModel.par`, as `HumanModel.prod`).

### 2.10 The variant with the pending draw in the state

`parA` keeps the loser's draw in the state,
`X₁ × X₂ × ParPhase × Option ((S₁.E × X₁) ⊕ (S₂.E × X₂))`: the component that moved last draws
afresh and races against the stored draw (this is the proposal of `notes/model-design.md`, Section
2.14). It needs no division (a semiring with a decidable order suffices) and no conditioning. Its
state holds the future: state policies, the staged choices (`withChoice`, `gacMinOver`,
`gacMaxOver`) and ambiguity movers read the whole state, so on `parA` they can react to an event
before it happens, and the values of the staged choices then bound policies that read the future.
Under lifts of profiles and joint policies, whose information does not contain the stored draw, the
law of the path with the stored draw forgotten is that of `parT` (`parA_law`, S). `parA` is marked
V: it is built only if a use appears.

### 2.11 The measurable layer: the product's pre-event kernel, M_s, and the class that is built

In the measurable layer a component's state moves between events, and its law at a time s after x,
on the event that no event has come before s, is M_s(x; ·) (`notes/model-design.md`, Section 2.13,
property 3). The product's pre-event kernel at `(x¹, x²)`, with the order of components at ties, is
[proposed; by hand]

- `κ₁(x¹; dτ, e, dy¹) · M²_τ(x²; dz²)` for an event e of component 1 with the pre-event state
  `(y¹, z²)`;
- `κ₂(x²; dτ, e, dy²) · M¹⁺_τ(x¹; dz¹)` for an event of component 2, where
  `M¹⁺_τ(x¹; B) = M¹_τ(x¹; B) - κ₁(x¹; {τ} × E × B)` is the law on the event that component 1 has
  had no event at or before τ.

So the product reads M of each component **at every time that is an atom of the other component's
waiting time**: forced events (guards) and fixed durations put atoms there. This bears on the open
question of Section 2.13 (M_s as a third kernel, or time consistency for almost every s) [by hand]:

- *The "almost every s" reading does not determine the product.* Component 2: a deterministic motion
  z′ = 1 without events, so M_s(z; ·) = δ_(z+s); component 1: a fixed duration 1, then an event
  whose mover observes component 2. The family M′ equal to M except M′_1(z; ·) = δ_z has the same
  occupation kernel and satisfies time consistency for all pairs (s, t) outside a null set of pairs;
  the product's pre-event state at the time 1 is `(y¹, z + 1)` under M and `(y¹, z)` under M′.
- *With M_s given at every s* (a third kernel, or property 3 at every s and t for the family M), M′
  is excluded (M′_1 ≠ M_(1/2) M_(1/2)) and the kernel above is defined. Whether property 3 at every
  s and t determines M from the occupation kernel in general is not examined.
- *The class that is built is closed under the product.* The product of two piecewise-deterministic
  processes with players is one: modes Q¹ × Q², the open set U¹ × U², the field (f¹, f²), the
  intensities of each component's events read its own part, the guards G¹_e × U² and U¹ × G²_e,
  leaving U where either leaves, the landing of a component's event changes only its part, and the
  fixed order of guards, with all guards of component 1 first, is the order of the components. Then
  M_s of the product is M¹_s ⊗ M²_s. Property 4 (no accumulation of events) carries over, but the
  sufficient condition proposed for it in Section 2.13 (no forced event within a fixed δ > 0 after
  any event) does not: forced events of the two components can be arbitrarily close. The same
  condition stated per component (after any event of the same component) carries over and still
  gives property 4.
- In the finite layer a component does not move between events, so M_s(x; ·) is the survival
  probability times δ_x, and the formula is the conditioning of Section 2.4.

---

## 3. What the product needs of `D`

| Construction | What it reads of `D` | Laws asked (as hypotheses) | Class above the core |
|---|---|---|---|
| `parT` (time in the state) | `fixed : K → D`, an argument as in `TimeInState`; `NoWait.noWait` | `WaitWF.WF (fixed d)` for `0 ≤ d`; `WaitWF.WF NoWait.noWait` | none; a class `FixedWait K D` with the field `fixed` is a choice to revisit |
| `parC` (clocks, instants) | `clock : K → D`, an argument; `NoWait.noWait` | for the statements of (d): the standard weight of the finite family, `discount ω χ (clockLaw Λ) = Λ/(Λ + ω)` and `discount ω χ none = 1` | none |
| a product of general laws without the time in the state | the remaining wait given the age (a law conditioned on survival), and the race of two laws with the law of the winner | — | would be a class above the core; not a finite form (Section 2.1), so not built |

**Finding.** Neither finite-layer product races two laws of `D` or conditions one on survival. In
`parT` the race is between the event times of finitely many draws, and the conditioning is of the
weighted list of draws (a division in K, not an operation on `D`); the remaining wait is the fixed
duration `t′ − t`. In the measurable layer the race reads κ and M_s, in which the law of the wait is
contained (Section 2.13), not `D`. The plan's "the race of two laws is not asked of `D`" holds; the
general type of laws of ruling 48 (a) is not used by the product of the finite layer, which reads of
`D` only fixed durations. The remaining wait given its age, which the finite family does not contain
for its composite laws, is not needed with the time in the state: it is again a fixed duration.

**Instances.**

- *The finite family* `WaitLaw K`: `fixed := WaitLaw.fixed`, well-formed for `0 ≤ d`
  (`WaitLaw.fixed_wf`, in `Trial/Models/Discount.lean`); `noWait = WaitLaw.none`;
  `clock := clockLaw`, well-formed for `0 < Λ`. Its closure results (plan task 2.19 (a)) are not
  used.
- *Probability measures on [0, ∞)* over ℝ (`SafeAgents/Bridges/Mathlib.lean`):
  `fixed d := ProbabilityMeasure.fixedWait d.toNNReal`, every measure well-formed; `parT` over ℝ is
  noncomputable (decidable equality of ℝ). `clock` would be Mathlib's exponential law
  (`ProbabilityTheory.expMeasure`, a measure on ℝ) carried to [0, ∞); it is not needed in this step.

---

## 4. Statements of (c)

### 4.1 The Round domain and the synchronous product

Members of the Round domain have no time in the state, but with a horizon `T`
(`EventGameForm.HasHorizon stage T`; the waypoint move lowers T by 1, sub-moves keep it) the
functions `t x = -(T x)` and `τ y = 1 - T y` give `TimeInState` (with `IsRound.time`, every round
has `fixed 1`) and `EventTimes` (with `IsRound.draw_same`) [by hand; `IsRound.timeInState`,
`IsRound.eventTimes`, P]. Two members with equal horizons at the start have equal times.

**(c1) `parT_sync_two_events`** [proposed; by hand]. Hypotheses: `IsRound W₁ H₁ r₁ humans₁ stage₁`,
`IsRound W₂ H₂ r₂ humans₂ stage₂`, equal numbers of humans, `OwnersMatch`, `IsMatching μ κ`,
`ParMatched`, horizons `T₁`, `T₂`, round states x₁, x₂ (stage 0) with `T₁ x₁ = T₂ x₂`, legal
profiles π₁, π₂, φ ∈ {`start`, `ended snd`}, and a weight function δ with `δ (fixed 0) = 1` and
`δ NoWait.noWait = 1` (for `WaitLaw.discount ω χ`: `χ 0 = 1`). Then

```text
Meas.bind (P.nextWaypointAt w σ (x₁, x₂, φ)) (P.nextWaypointAt w σ)
  = Meas.map (fun z => (z.1, z.2, .ended .snd)) (Sy.nextWaypointAt w' σ' (x₁, x₂))
```

with `P` the product `parT`, `Sy` the product `syncProd`, `σ = P.lift (Profile.par π₁ π₂)`,
`σ' = Sy.lift (π₁.prod π₂)`, `w = P.weight δ`, `w' = Sy.weight δ`. In words: both rounds end at one
time; by the order, component 1 makes its whole round (laws `none` on the sub-moves, `fixed 1` on
the landing), then component 2 (`none`, then `fixed 0`), and the weight `δ (fixed 1) · δ (fixed 0)`
is the factor `δ (fixed 1)` of a round of `syncProd`; under product policies the two rounds are
independent, as in `syncProd` (whose own statement, `IsRound.prod_nextWaypointAt`, is false as
stated over a semiring that is not commutative and proved over a commutative one,
`IsRound.prod_nextWaypointAt_comm`, 18 December 2026). From `(z₁, z₂, ended snd)` the next two
events are again a round of each, so the statement iterates.

**(c1′) `parT_sync_gac_persistent`** [by hand]: under the same hypotheses, for persistent g¹, g²,
the capability of g¹ × g² at `(x₁, x₂, start)` in `P` equals that at `(x₁, x₂)` in `Sy`. Where the
pair holds at the waypoint between the two rounds of one time, it holds after the second as well,
with the same weight.

**In which sense, and what fails** (against the plan's "on models of the Round domain with equal
horizons it is the synchronous product"):

- The two are different forms: other event types (`S₁.E ⊕ S₂.E` against pairs), other states (the
  product passes through `(z₁, x₂, ended fst)`, component 1 at round k + 1 and component 2 at round
  k), twice the number of events per round, and other information at the sub-moves.
- *Non-persistent pair goals*: `RoundTieExample`, two members of the Round domain with one round
  each, g¹ the round-1 states of component 1, g² the round-0 state of component 2: the product
  attains the pair at `(z₁, x₂, ended fst)` with the weight χ(1), `syncProd` never (0) [by hand; the
  mechanism is `TieExample`, evaluated in scratch].
- *Policies that read the other component*: in the product the movers of component 2 see component
  1's landing of the same round before their sub-moves; in `syncProd` the two rounds are
  simultaneous and inside a round a mover learns nothing from another's sub-move (clause `hidden` of
  `IsRound`), so they see component 1 at the start of the round. `ObserveExample` (Section 6.4)
  gives 171/200 against 9/20 for the best policy that does not read it [evaluated in scratch, on
  forms with one move per event].

So the statement that holds is (c1), with (c1′); with the joint rule of question QP1 the comparison
is open. *Since*: with that rule (ruling 55) one event of `parA` has the law of one round of
`syncProd`, from round states with equal horizons and under product policies, and the capabilities
of a pair of reach goals agree there, persistent or not (`parA_sync_round`, `parA_sync_gac`,
proved).

### 4.2 Sampling at common ticks

**(c2) `parT_stateAt_prod`** [proposed; by hand]. Hypotheses: `WF`, `TimeInState`, `EventTimes` and
`InstantSubmoves` of both components; the matching hypotheses; legal profiles π₁, π₂; a start pair
with `t₁ x₁ = t₂ x₂`. For every T,

```text
((P.stateAt parTime T σ (x₁, x₂, .start)).map fun x => (x.1, x.2.1)).toFinsupp
  = ((G₁.stateAt t₁ T σ₁ x₁).prod (G₂.stateAt t₂ T σ₂ x₂)).toFinsupp
```

with `σ = P.lift (Profile.par π₁ π₂)`, `σᵢ = Gᵢ.lift πᵢ`. **(c2′)**: the same for the joint law at
finitely many times. Reason: under product policies the product's path is the merge by time of two
independent plays (the redraw of Section 2.3), and the state at T, read after the events at T, does
not depend on the order of ties. The law at the ticks k·Δ is then the product of the laws of the
sampled components (ruling 47 (d), claim 1: [checked, 11 December], for clocks and for fixed
durations). With the time in the state the tick state of a component is Markov: the remaining part
of a pending fixed wait is read from `t (x)` and the tick time, which claim 1 of ruling 47 (d) asks
for ("the tick state must record what remains of a pending wait"). *Since*: on `parA` the statements
hold where every play of both components ends with a waypoint move (`WaypointBeforeEnd`;
`parA_stateAt_prod_of_waypointEnd`, `parA_statesAt_prod_of_waypointEnd`, proved, without
`InstantSubmoves`); without that hypothesis they are false (`not_parAStateAtProd`,
`not_parAStatesAtProd`).

**(c3), in words.** The synchronous product of the sampled components is the sampled product
restricted to product policies; a policy that reacts within an interval to the other component is
not in it ([checked, 11 December]). The sampled model as an event game form is not built: its
actions are policies for an interval, an infinite set in general (claim 3 of ruling 47 (d)).

### 4.3 Clocks: the generator

**`parC_rates`** [proved]: at a state where neither component is instant and `r₁ + r₂ ≠ 0`, the
product's draw law
times `r₁ + r₂` is `(r₁ · G₁.pre x¹).map emb₁ + (r₂ · G₂.pre x²).map emb₂`: the jump intensities of
the product are those of the components, Q = Q¹ ⊗ I + I ⊗ Q² at the level of the next draw. That
e^(QΔ) = e^(Q¹Δ) ⊗ e^(Q²Δ) is a statement over ℝ ([checked, 11 December]) for task 7.2, not here.

---

## 5. Statements of (d)

### 5.1 (I7) on the product: persistent goals (PE1)

**`parC_gac_pair_ge`** [by hand]. Hypotheses: `WF`, `OneMoveEvents`, `ClockLaws` with positive rates
at timed states that are not terminal, for both components; the matching hypotheses; legal profiles;
g¹, g² persistent; the weight `WaitLaw.discount ω χ` with ω ≥ 0 in a linearly ordered field. Then

```text
G₁.gac w₁ σ₁ g¹ 0 x¹ * G₂.gac w₂ σ₂ g² 0 x² ≤ P.gac w σ (fun x => g¹ x.1 && g² x.2) 0 (x¹, x²)
```

Proof by induction on the rank of the product [by hand]: write C₁₂ for the right side and D = C₁₂ −
C₁C₂. Where x¹ ∈ g¹, C₁ = 1 and C₁₂ = C₂ (g¹ holds from then on; the product's recursion for the
constant C₂ is component 2's recursion), so D = 0; symmetrically for x² ∈ g². At an instant state of
one component D is the average of D over that component's landings. At a pair of timed states, with
Λ = r₁ + r₂, the one-step equations of the three capabilities (`gac_eq_paper`, every move a
waypoint) give (Λ + ω) D = Λ¹ E₁ D + Λ² E₂ D + ω C₁ C₂, where Eᵢ is the average over component i's
next state; so D ≥ 0 by induction. **`parC_gac_pair_eq_rate_zero`**: at ω = 0 the source term
vanishes and D = 0. **`parC_gac_and_add_or`**: C₁ and C₂, read as functions on product states,
satisfy the product's recursion (a move of component 2 leaves C₁ unchanged, and (Λ¹ + ω) C₁ = Λ¹ E₁
C₁), so C₁₂ + C_∨ − C₁ − C₂ satisfies the homogeneous recursion with the value 0 at goal states,
hence is 0.

The result is (PE1) ([checked, 11 December]: C^(g¹×g²) = E[e^(−ω max(τ₁, τ₂))] ≥ C^(g¹) C^(g²), with
equality iff ω = 0 or, on the event that both are reached, one goal holds at time 0 almost surely;
C^∧ + C^∨ = C^(g¹) + C^(g²)), now as a statement on event game forms with a proof inside the finite
layer. Strictness in `ClockExample`: 5/16 against 1/4 [evaluated in scratch]. Without persistence
the inequality fails: in `TieExample` the pair has 0 against C¹C² = 1/2 [evaluated in scratch]. So
equation (2) violates (I7) read on the parallel evolution, for every ω > 0 [by hand, from the strict
inequality in examples like `ClockExample`]; the statement on the metric is task 3.8's, since no
metric of level I is defined in the trial. **`parT_gac_pair_ge`** (S): the same on `parT` over ℝ,
with `WaitLaw.discount ω (expFactor ω)`; the proof needs the factorisation (c2), since the event
times are not memoryless. *Since*: on `parA` this is false as stated (`not_parAGacPairGe`), and also
where every play of both components ends with a waypoint move (`not_ParAGacPairGeOfWaypointEnd`),
since `WF` admits a wait whose discount is above 1. With that hypothesis on the plays it holds on
the unit-discount domain, where the discount of the wait of every move of both components is at most
1 (`parAGacPairGeOfWaypointEndOfUnitDiscount`, `Trial/Parallel/UnitDiscount.lean`); the sub-moves
are enough (`parA_gac_pair_ge_of_waypointEnd_of_subUnit`).

### 5.2 A component decided at once (PE2)

**`parC_gac_decided`** [by hand]: if component 2 is decided at once at r (`DecidedAtOnce`) and x¹ is
not instant, then for every goal g¹, persistent or not, and the weight `WaitLaw.discount ω χ`, every
ω,

```text
P.gac w σ (fun x => g¹ x.1 && g² x.2) 0 (x¹, r) = G₁.gac w₁ σ₁ g¹ 0 x¹ * G₂.gac w₂ σ₂ g² 0 r
```

Proof: component 2 moves first, with the weight 1; at a landing t, terminal, the product runs as
component 1 alone, so its capability is C₁(x¹) if t ∈ g² and 0 otherwise
(`parC_gac_terminal_right`); summing over t gives C₁(x¹) · C₂(r), also where r ∈ g² (then every
landing is in g², and C₂(r) = 1) and where x¹ ∈ g¹ (then C₁ = 1). The hypothesis that x¹ is not
instant is needed: with an event of duration 0 pending at x¹, component 1 moves first and the
product depends on the order (`TieExample`: 0 against 1/2). This is (PE2) ([checked, 11 December]).
**`parT_gac_decided`** (S): the same on `parT`, with "no draw of x¹ has the event time `t₁ x¹`" for
"x¹ is not instant". *Since*: on `parA` it is false as stated (`not_parAGacDecided`), and also where
every play of both components ends with a waypoint move (`not_parAGacDecidedOfWaypointEnd`); it is
proved where in addition the moves of component 1 inside an event have no wait
(`parA_gac_decided_of_subNoWait`).

### 5.3 What is proved where, and what is new

| Result | Status before this note | Here |
|---|---|---|
| (PE1) (inequality, equality case, disjunction identity) | [checked, 11 December], in continuous time | statements on `parC` with a proof by rank induction (P); on `parT` (S) |
| (PE2) | [checked, 11 December] | statements on `parC` (P) and `parT` (S) |
| (PE3): with (A-I) and (I7) for a component decided at once, the level I is λ ld Σ C^ζ on (G1) models, no delay axiom | [checked, 11 December] | not in this step: it needs the axioms as predicates (task 3.8 (c), (d)); its operation is `parC` or `parT` with `DecidedAtOnce` |
| (PE4): with "each part attained while it is relevant", capabilities multiply | [checked, 11 December] | not in this step: the pair is not a set of states of the product; it needs goals given by sets of history prefixes (task 2.2) |
| the six claims on sampling (ruling 47 (d)) | [checked, 11 December] | claim 1 as (c2), (c2′); claims 2 to 6 not restated |
| the product as an event game form; its laws; the phase; what it needs of `D` | 2.14 of `notes/model-design.md`: a proposal (pending draw), its law checked by exact computation | new: `parT` with the redraw as the definition, the phase, `EventTimes`, `parC` as a form, Sections 2 and 3 |
| the relation to `syncProd` | the plan: "it is the synchronous product" | new: (c1), (c1′), and the two ways in which it is not (Section 4.1) |
| the dependence on the tie rule | [checked, 11 December]: an example with events of duration 0 | new: as statements on the forms (Section 2.8, examples) |
| M_s and the class of Section 2.13 | open in Section 2.13 | new: Section 2.11 [by hand] |

---

## 6. Examples over ℚ

All numbers in this section were evaluated by the kernel on the definitions of Section 2 in a
private scratch file [evaluated in scratch]. Phase 2 repeats them in `Trial/Parallel/Examples.lean`.

### 6.1 Clocks (`ClockExample`)

Component 1: the state a with a clock of rate 1; its event is a human's, with the menu {up, down},
up landing at G, down at B; G and B terminal. Component 2: the state c with a clock of rate 2; its
event is chance's, landing at H with 3/4 and at L with 1/4; H and L terminal. Every event is one
move. The product has 9 states; the human plays up. The weight is `WaitLaw.discount ω χ` (clocks do
not read χ).

- Draw law at `(a, c)`: the human's draw with 1/3, chance's with 2/3; every move from `(a, c)` has
  the law `clockLaw 3`, whose weight at ω = 1 is 3/4.
- Weighted law of the next state at `(a, c)`, ω = 1: `(G, c)` 1/4, `(a, H)` 3/8, `(a, L)` 1/8 (total
  3/4 = 3/(3 + 1)).
- Capabilities at ω = 1: `C¹(a) = 1/2` for {G}; `C²(c) = 1/2` for {H}; the pair {G} × {H} at
  `(a, c)`: **5/16 > 1/4 = C¹ C²** (PE1, strict); the disjunction: 11/16, and 5/16 + 11/16 = 1 =
  C¹ + C² (the identity).
- At ω = 0: the pair 3/4 = 1 · 3/4 (equality).
- Component 2 decided at once instead (c instant, no clock): the pair at `(a, c)` is **3/8 = 1/2 ·
  3/4** (PE2).
- By hand, as a check of the race: `C¹² = (3/4)(1/3 · 1/2 + 1/2 · 1/2 + 1/6 · 0)`, with
  `C¹²(G, c) = (3/4)(2/3) = 1/2` and `C¹²(a, H) = 1/2`.

### 6.2 Fixed durations: the wait given its age (`FixedExample`)

Component 1: x at the time 0, one chance draw with 1/2 to the pre-event state p1 (event time 1) and
with 1/2 to p2 (event time 2), landing at y1 (time 1) and y2 (time 2). Component 2: z at the time 0,
one draw to q (event time 3/2), landing at w (time 3/2). Laws `fixed (t′ − t)`; the factor function
χ is given at the occurring durations by χ(1/2) = 9/10, χ(1) = 81/100, χ(3/2) = 729/1000, χ(2) =
6561/10000.

- At `(x, z, start)`: component 1's draw to p1 with 1/2 (it beats 3/2), component 2's draw with 1/2
  (when component 1 drew p2); the moves have the laws `fixed 1` and `fixed (3/2)`.
- At `(x, w, ended snd)`, the time 3/2: component 1's draw law conditioned on an event time after
  3/2 is p2 with **1**, not 1/2; the move has the law **`fixed (1/2)`**, the remaining wait of a
  mixture of `fixed 1` and `fixed 2` at the age 3/2.
- The pair {y2} × {w}: 6561/20000 = (1/2) χ(3/2) χ(1/2), equal to `C¹ = (1/2) χ(2)` (the pair is
  attained at max(τ₁, τ₂) = τ₁ = 2), and `C² = 729/1000`, so the pair exceeds `C¹ C²`.

### 6.3 Ties (`TieExample`)

Component 1: s with an event of duration 0 that leaves s; g¹ = {s}. Component 2: r decided at once,
landing at ta and tb with 1/2 each; g² = {ta}. The pair at the start: **0** when component 1 comes
first at the tie (it leaves s before component 2's event), **1/2** with the components swapped;
`C¹(s) = 1`, `C²(r) = 1/2`.

### 6.4 Observation at a tie (`ObserveExample`)

Both components start at the time 0. Component 1: at the time 1 chance lands at G or N with 1/2
each; G is left at the time 3/2, N leads to G2 at the time 2; g¹ = {G, G2}. Component 2: at the time
1 a human chooses now (P, left at 3/2) or later (Q′, leading to P2 at 2); g² = {P, P2}. χ(0) = 1,
χ(1) = 9/10. The pair needs the human's choice to match chance's outcome. Policies of the product:
**171/200** = (1/2)(9/10) + (1/2)(9/10)² for the human who reads component 1's state (chance's
landing comes first at the tie at the time 1); **9/20** for "now", **81/200** for "later". A first
version with the second events at the common time 2 gave 171/200 also for "now": at that tie the
order made the state `(G2, P)`, which holds the pair for an instant (Section 2.8).

---

## 7. Open points

### 7.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| Movers of the product | those of the first component along a matching, with `ParMatched` | ruling 39 (the synchronous product) |
| Information of the movers | the pair of the matched movers' component information states, each at the component's state at its last event | ruling 39; `notes/model-design.md`, Section 2.14 |
| The loser's remaining wait | redrawn given its age (`parT`); the pending draw in the state is the variant `parA` | ruling 48 (b): "the law of that wait given its age" |
| Goals of the product | pairs of reach goals, attained where both hold at a waypoint of the product | plan task 2.19 (b); (I7) as printed |
| Goal-wise product policies | `InfoPolicy.par` of the behaviours for the two aims | `InfoPolicy.prod`; (I7) as printed |
| Waypoint flags at a tie | the moving component's flag, so the state between two simultaneous events is a waypoint | the core's first-hit semantics at waypoints |
| A start pair with different times | allowed; both pending events are conditioned on not coming before the later time | Section 2.4 |
| The state at a time T (sampling) | read after the events at T | this note; ruling 47 (d), claim 4 (goals that hold only at an instant) |
| Weights on the states of the product | the product of the components' weights, at the phase `start` | `notes/model-design.md`, Section 8.4 (`WorldModel.syncProd`) |
| Clocks with sub-moves | not covered (`OneMoveEvents`) | — |

### 7.2 Questions without a working default (rule 36)

- **QP1 (question C37 of `notes/questions.md`). The rule at ties.** Plan task 2.19 (b) names two options, "an order of the components or
  one joint sub-move", and no default. Proposal: the order of the components. It is defined on all
  forms without further state, it is the rule of Section 2.13 for ties between guards, and under
  product policies the law after each instant does not depend on it (Section 2.8). What depends on
  it: the capability of non-persistent pair goals (`TieExample`), the law under policies that read
  the other component (`ObserveExample`), and the comparison with `syncProd` (Section 4.1). A joint
  sub-move would let neither component's movers see the other's result of the same instant; with the
  redraw of `parT` a tie is not known when the first of the two events is drawn, so it needs the
  pending draws and the states before the instant in the product state (`parA` and more); it is not
  specified. Not blocking: phase 2 builds the order as the simplest choice that is easy to reverse
  (Section 7.3), and every statement that depends on it says so.

### 7.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The folder `Trial/Parallel/`, general declarations in `SafeAgents`, examples in
   `SafeAgents.ParallelExample`.
2. The order of the components at ties (question QP1), component 1 first.
3. `fixed` and `clock` as arguments of the products, as `fixed` of `TimeInState`, not classes.
4. The event times as a function `τ` on pre-event states (`EventTimes`), not the time of the
   pre-event state.
5. `condOn` returns the empty list where the passing mass is 0, so that the product is well-formed
   at pairs that no play reaches.
6. The phase as three constructors (`start`, `ended c`, `inEvent c`), observed by nobody.
7. `parC` on `X₁ × X₂` for one-move events, instants first and component 1 first among instants.
8. Movers of the first component; a second component's chance mover must be matched with a chance
   mover of the first. The disjoint union of the movers, with the matching only in the record, would
   lift this.

---

## 8. What is not in this step

- The metrics of levels I, P, T, L on the product and the axioms (I7), (P8), (T8), (L5) read on it
  as predicates (task 3.8 (c), (d)); (PE3) and (PE4) in Lean; goals given by sets of history
  prefixes (task 2.2), which the conjunction of (PE4) needs.
- The sampled (coarse) model as an event game form, and claims 2 to 6 of ruling 47 (d); the
  factorisation of e^(QΔ) over ℝ (task 7.2).
- The measurable layer: the product's pre-event kernel and occupation kernel, the decision on M_s
  (Stage 7), and the closure of the piecewise-deterministic class in Lean (task 7.3).
- The joint rule at ties (question QP1); clocks with sub-moves; pairs of sequence goals; more than
  two components; the variant `parA` unless a use appears.
- Any change of the core, of `Models/Goals.lean` and `Power/Metrics.lean` or of other trial files;
  the entries in `Trial/README.md`, `NAMES.md`, the plan and the audit, which the main session
  makes.

**Size of phase 2 (estimate).** `Product.lean`: about 30 declarations, 600 to 800 lines, most of it
the laws of `condOn` and `race` and the case analysis of `parT_wf`. `Clocks.lean`: about 18
declarations, 450 to 650 lines; the rank induction of (PE1) is the longest proof, about 150 to 200
lines. `Relations.lean`: about 14 declarations, 300 to 450 lines, mostly statements with `sorry`
(c1, c1′, c2, c2′ need the merge of two independent plays, which no file has yet). `Examples.lean`:
about 30 declarations, 450 to 600 lines of data and kernel evaluations (each evaluated in a few
seconds in scratch). Together 1,800 to 2,500 lines; two to three working runs of an agent.

---

## 9. Findings

1. **(c) holds in a narrower sense than the plan states.** On the Round domain with equal horizons
   the product agrees with `syncProd` in the law of the round states under product policies (c1) and
   on persistent pair goals (c1′). With the order at ties it differs for non-persistent pair goals
   (χ(1) against 0) and for policies that read the other component (171/200 against 9/20,
   evaluated).
2. **The product never races two laws of `D`.** With the time in the state it reads of `D` only
   `fixed` and `noWait`; the race is between event times of finitely many draws, and the remaining
   wait is a fixed duration. The general type of ruling 48 (a) is not used by the finite-layer
   product, which covers only finite mixtures of fixed durations; clocks need the memoryless product
   `parC`; a pending fixed wait against a clock gives no finite form.
3. **The product needs a division** (the redraw given the age conditions the draw law), so it is
   defined over a field, unlike `syncProd`; the variant with the pending draw avoids it but puts the
   future into the state.
4. **The state needs a phase** besides the two component states: which component is inside an event,
   and, at ties, which moved last. The times and ages are in the component states.
5. **Section 2.13.** The product reads M_s at the atoms of the other component's waiting time, so
   the reading "time consistency for almost every s" does not determine it (an example with a fixed
   duration against a deterministic motion). The piecewise-deterministic class is closed under the
   product, with the order of guards as the order of components; the proposed sufficient condition
   for property 4 is not inherited, its per-component form is.
6. **(I7) on the product** is (PE1) on forms, with a proof by rank induction inside the finite layer
   for clocks (strict in the example: 5/16 against 1/4), and (PE2) needs that no event of duration 0
   is pending at the other component (0 against 1/2 otherwise, evaluated).

---

## 10. Result (phase 2, 13 December 2026)

Ruling 55 answered question QP1 (C37): simultaneous events of the two components form **one joint
event**, in which neither component sees the other's result of that instant, and goals are
evaluated after both. Phase 2 built the product with the pending draw in its state, as the ruling
asks, and kept the clock product with joint instants. Four trial files in `Trial/Parallel/`, about
1,560 lines; every file compiles against the library as it is, the core unchanged. Marks: [proved]
in Lean; [stated] with `sorry` (rule 37); [evaluated] by the kernel over ℚ.

### 10.1 What was built

- `Trial/Parallel/Product.lean`: `GameSig.par`; `FinDist.race`, now with a third outcome at a tie
  (`race_isProb` [proved]); `ParPhase` with eight phases (`fresh`; `pend₁ p`, `pend₂ p`, a
  component's pending draw; `in₁ q`, `in₂ q`, inside an event with the other's pending draw;
  `joint₁ old p`, `jointMid new p`, `joint₂ new`, the three stages of a joint event); `ParState`;
  `parTime`; `EventTimes`; `ParMatched`; **`EventGameForm.parA`**; `Profile.par`,
  `InfoPolicy.par`, `Meaning.par`, `GoalSet.par`, `HumanModel.par`, `WorldModel.par`. [Proved]:
  inside component 1's part of a joint event no move is a waypoint (`parA_wp_joint₁`); during
  and before component 2's part every mover sees component 1 at its state before the instant
  (`parA_info_joint₂`, `parA_info_jointMid`). [Stated]: `parA_rankLaw`, `parA_timeInState`,
  `parA_waypointBeforeEnd`, `parA_wf` (wave 11: see the status paragraph at the end).
- `Trial/Parallel/Clocks.lean`: `clockLaw`, `ClockPhase` (`idle`, `joint₁ old`, `joint₂ new`),
  `EventGameForm.parC` with joint instants; `rateAt`, `ClockLaws`, `OneMoveEvents`, `ClockForm`,
  `Persistent`, `DecidedAtOnce`. [Proved]: `discount_clockLaw`, `discount_none`,
  `parC_wp_joint₁`. [Stated]: `parC_rankLaw`, `parC_rates`, `parC_wf`, `parC_gac_terminal_right`,
  `parC_gac_pair_ge` (PE1), `parC_gac_pair_eq_rate_zero`, `parC_gac_and_add_or`,
  `parC_gac_decided` (PE2) (wave 11: see the status paragraph at the end).
- `Trial/Parallel/Relations.lean`: `lastWaypointBy`, `stateAt`, `statesAt`, `roundTime`,
  `roundEventTime`. [Proved]: `IsRound.timeInState`, `IsRound.eventTimes` (a member of the Round
  domain with a horizon has the time in the state, with `t = -T` and event times `1 - T`).
  [Stated]: `parA_sync_round` (c1), `parA_sync_gac` (c1′), `parA_stateAt_prod` (c2),
  `parA_statesAt_prod` (c2′), `parA_gac_pair_ge` (PE1 on `parA`, over ℝ), `parA_gac_decided` (PE2 on
  `parA`) (the first two are proved since; the other four are false as stated: see the status
  paragraphs at the end).
- `Trial/Parallel/Examples.lean`: Section 10.3 [evaluated], one evaluation at a time; the peak
  memory of the check was about 6.7 GB.

### 10.2 How the joint event works

At a phase `fresh`, `pend₁` or `pend₂` the race draws both components' next events at once (the
stored draw, or a fresh draw for the component that moved last). The earlier one moves and the
loser's draw is stored; at equal event times the pair starts a joint event. Component 1's part
runs first, with no move a waypoint. At its end the product shows component 1 at its state before
the instant and stores its landing (`jointMid`). Then component 2's stored draw runs (`joint₂`),
and its last move lands both components and is the only waypoint of the joint event. The product
needs no division: `parA` is defined over an ordered ring. Stored data that does not fit the
component states makes a state terminal: a pending draw that is not a draw of the component state,
or a joint event whose stored times are out of order. With these guards three of the four laws of
Section 10.1 hold at every state, not only at the states a play reaches (`parA_rankLaw`,
`parA_timeInState`, `parA_wf`, proved); the fourth, `parA_waypointBeforeEnd`, needs `TimeInState` of
component 1 (`not_parAWaypointBeforeEnd`, `parA_waypointBeforeEnd_of_timeInState`).

### 10.3 What depends on the rule at ties, restated for the joint event

| Item | Under the order of the components (Sections 2.8, 4.1, 6) | Under the joint event (ruling 55) |
|---|---|---|
| Law of the pair of states after an instant, product policies | does not depend on the order | the same law [by hand] |
| `TieExample`, the pair `{s} × {ta}` | 0 (component 1 first) or 1/2 (component 2 first) | **0 in both orders** [evaluated], also as a product of instants in `parC` [evaluated] |
| `ObserveExample`, a human who reads the other component at the tie | 171/200, above the best blind profile (9/20) | **81/200**: the human sees component 1 before the instant and plays as the blind "later"; the best profile is blind "now", 9/20 [evaluated] |
| (c1) on the Round domain with equal horizons | two events of the product per round; agreement in law and for persistent pair goals only | **one joint event per round**: the next waypoint law of `parA` is that of `syncProd` under product policies [proved since] |
| (c1′) pair goals that hold only at an instant | χ(1) in the product against 0 in `syncProd` | **agreement for all pairs of reach goals** under product policies [proved since]; `RoundTieExample` was not built, the discrepancy it was to show is gone |
| (PE2), the proviso | needed: 0 against 1/2 | **still needed**: in `TieExample` the pair is 0 while `C¹(s) C²(r) = 1/2` [evaluated] |

The other numbers of Section 6 are unchanged [evaluated]: the race 1/3 and 2/3; the weighted
kernel 1/4, 3/8 and 1/8; the pair 5/16 against 1/4; the disjunction 11/16; 3/4 at the rate 0;
(PE2) 3/8. In `FixedExample` the race at the start gives 1/2 each, with `p2` stored. At the time
3/2 the stored `p2` runs with the weight 1 and the law `fixed (1/2)`, and the pair is 6561/20000,
equal to `C¹`.

### 10.4 Which findings of Section 9 change

1. Finding 1 changes. With the joint event, (c) holds under product policies: from round states with
   equal horizons one event of the product has the law of one round of the synchronous product, and
   pair goals of every reach kind agree. Both are proved since (`parA_sync_round`, `parA_sync_gac`).
2. Finding 2 stands: the product reads of `D` only `fixed` and `noWait`.
3. Finding 3 changes. `parA` needs no division; the redraw product of Section 2.4 needed one.
   `parC` still divides, by the sum of the rates.
4. Finding 4 changes. The state needs eight phases: the pending draw, the component inside an
   event, and the three stages of a joint event.
5. Finding 5 stands (Section 2.11).
6. Finding 6 stands. The proviso of (PE2) is still needed under the joint event.

New findings:

- **A correction to Section 7.2.** The sentence "with the redraw of `parT` a tie is not known when
  the first of the two events is drawn" is wrong. The race of Section 2.4 draws both components'
  next events at once, so a tie is known at the race. The joint rule therefore needs no pending
  draw across time: the redraw product with joint phases would do, holding component 1's state
  before the instant and component 2's draw, or a redraw conditioned on the event time, during the
  joint event only. It would keep the future out of the state between events. `parA` was built as
  ruling 55 asks; the variant is a choice to revisit.
- **`InstantSubmoves` fails for `parA`.** Between the two parts of a joint event the next draw,
  component 2's first draw, changes the state. `parT_instantSubmoves` of Section 1.1 was therefore
  not stated.
- **The rank law and `TimeInState` of the product need `ParMatched`.** Off the components' menus a
  product action of component 2 could land anywhere. The statement `parT_rankLaw` compiled in
  scratch in phase 1 lacked this hypothesis.
- **The future is in the state of `parA`.** A pending draw is stored from the race until it runs.
  State policies, the staged choices and ambiguity movers can read it; the lifts of profiles and
  of joint policies cannot.

### 10.5 Choices to revisit (phase 2)

1. A joint event pairs the first pending event of each component at the instant. A second event of
   the same component at the same instant comes after it and sees its result, or forms the next
   joint event with the other's second event.
2. Component 1's part comes first inside a joint event. No mover can observe the order.
3. The pending draw is stored (`parA`) rather than redrawn with joint phases (10.4).
4. Inconsistent stored data makes a state terminal (10.2).
5. In `parC` an instant component moves before a clock, and two instants form a joint event.
6. Not built: `Side`, `parT`, `parA_law`, `liftInfo_par`, `RoundTieExample`. Each is either no
   longer needed or would test a construction that is not the default.

The status paragraphs below stand in the order in which they were written: where a later one settles
a claim that an earlier one calls open, the later one holds. None of the claims named in them is
open today.

**Status (18 December 2026, wave 11, S3SG).** Product: `parA_rankLaw`, `parA_timeInState` and
`parA_wf` are proved and moved verbatim to `SafeAgents/Models/Domains/Parallel/ProductProof.lean`.
`parA_waypointBeforeEnd` is false as stated: a sub-move of component 1 that goes back in time inside
a joint event lands at a terminal state, which is no waypoint, since `EventTimes` does not bound
`t₁` along sub-moves; the statement is the proposition `ParAWaypointBeforeEnd`, disproved by
`not_parAWaypointBeforeEnd` (`Trial/Parallel/Product.lean`), and the repair with `TimeInState` of
component 1, `parA_waypointBeforeEnd_of_timeInState`, is proved (library).
`Trial/Parallel/Product.lean` has no `sorry` left and is in the audit. Clocks: `parC_rankLaw`,
`parC_rates` are proved and moved verbatim to `ClocksProof.lean`. `parC_wf` is false (`ParCWF`,
`not_parCWF`): at a `joint₂` state that no idle state reaches the clock gets `Λ₁ + Λ₂`, and
`ClockForm` leaves `Λ₁` free at instant states; the repair with `0 ≤ Λ₁`, `parC_wf_of_rate_nonneg`,
is proved (library). `parC_gac_and_add_or` is false for `ω = −1` (`ParCGacAndAddOr`,
`not_parCGacAndAddOr`; the weight `1/(1 − 1)` is 0 in a field); its repair with `0 ≤ ω`,
`parC_gac_and_add_or_of_nonneg`, is open, as are `parC_gac_pair_ge` (PE1) and
`parC_gac_pair_eq_rate_zero` [by hand above; a race induction is missing]. `parC_gac_terminal_right`
and `parC_gac_decided` (PE2) are proved in `Trial/Parallel/Clocks.lean`; they read `gac`, so their
place in the library is a module under `SafeAgents/Power/Axioms/`, not under `Models/`.
`Trial/Parallel/Relations.lean`, `TickProduct.lean` and `SemiMarkovProduct.lean` were not attempted.

**Status (18 December 2026, wave 11, S3SG follow-up).** `parC_gac_terminal_right` and
`parC_gac_decided` (PE2) are moved verbatim to `SafeAgents/Power/Axioms/ParClockGac.lean`, with
their helpers. `parC_gac_pair_ge` (PE1), `parC_gac_pair_eq_rate_zero` and the repaired identity
`parC_gac_and_add_or_of_nonneg` (`0 ≤ ω`) are proved there too, with the statements unchanged, so
`Trial/Parallel/Clocks.lean` has no `sorry` left (only `ParCWF` and `ParCGacAndAddOr` with their
disproofs). The proof is the race induction of Section 5. `parC_gacBelow_idle` gives one step of
the capability of a pair goal at an idle pair in its four cases (a joint instant, an instant of one
component, the race). In every case the step reads `a E₁ + b E₂ + c E₁₂` (component 1 moves,
component 2 moves, both move), and the components' steps read `kᵢ Eᵢ`. The coefficients satisfy
`a + b k₁ m₂ + c m₂ = k₁`, `b + a k₂ m₁ + c m₁ = k₂` (`mᵢ` the mass of the move law, 1 or 0), and
`k₁ k₂ ≤ a k₂ + b k₁ + c`, with equality at `ω = 0`. In the race,
`a k₂ + b k₁ − k₁ k₂ = r₁ r₂ ω / ((r₁+r₂+ω)(r₁+ω)(r₂+ω))`. One strong induction on the sum of the
ranks then gives five facts together:

- (i) and (ii): if one goal holds, the pair has the capability of the other component (persistence);
- (iii): the identity `A + O = C₁ + C₂`;
- (iv): `C₁ C₂ ≤ A`;
- (v): equality when `ω = 0`.

`Trial/Parallel/Relations.lean`, `TickProduct.lean` and `SemiMarkovProduct.lean` are still not
attempted. The cheapest candidate is `parA_eventPersistent`. It needs an invariant over the phases
of `parA` that keeps the stored component-1 states (`old`, `new`) in `g₁`. The others are laws of
`parA` at common times and its capabilities, each a separate development.

**Status (18 December 2026, wave 11, S3SG Relations/Tick/SemiMarkov).** Six of the twenty open
statements are settled. Proved and moved verbatim (only the status in the documentation changed):

- `parA_eventPersistent`, to `SafeAgents/Models/Domains/Parallel/TickProductProof.lean`. The
  invariant over the phases of `parA` keeps both component states in their goals, and the stored
  state `old` (phase `joint₁`) or `new` (phases `jointMid`, `joint₂`) in `g₁`; every move of
  `parA` keeps it.
- `parA_timed`, to `SafeAgents/Models/Domains/Parallel/SemiMarkovProductProof.lean`, from
  `parA_timeInState` and the new `EventGameForm.parA_eventTimes` (event times of `parA`).
- `syncProd_isTick` and `syncProd_isSemiMarkov`, to
  `SafeAgents/Models/Domains/Parallel/SyncProductProof.lean`. The laws of the form and of the
  record are those of `IsRound.prod`, whose proofs read only clauses that `IsSemiMarkov` has. The
  rounds make a move of the product end an event exactly where the first component's move does.

False as stated (ruling 112), each kept as a closed proposition with its disproof and a proved
repair:

- `parA_isTick` (`ParAIsTick`, `not_parAIsTick`). The clause `unit` of `IsTick` asks for waits of
  0 or 1 units at every move. At a state of phase `joint₂` that no start state reaches, the stored
  landing of component 1 can lie further ahead, and the move that ends the event lasts longer.
  The new `EventGameForm.parA_unit_of_history` shows the clause along every history from a start
  state. The repair `parA_isTick_reach` states all clauses of `IsTick` but `unit`, and `unit` along
  those histories.
- `parA_isSemiMarkov` (`ParAIsSemiMarkov`, `not_parAIsSemiMarkov`). `HumanModel.WF` asks the joint
  policy to keep to the menus at every event type owned by a believed player, also at event types
  without draws. `IsMatching` and `ParMatched` ask `μ (κ j) = j` only for players and for owners of
  draws. So a chance mover of component 2 can be sent back to a believed human of the product, and
  the product's joint policy then charges an action off the empty menu. The repair
  `parA_isSemiMarkov_of_inverse` adds `μ (κ j) = j` for every mover `j`. It rests on
  `HumanModel.par_wf`, `EventGameForm.parA_isPolicyOn` and `GoalSet.par_wf`, all new and in the
  library.

Still open: the six statements of `Trial/Parallel/Relations.lean` (`parA_sync_round`,
`parA_sync_gac`, `parA_stateAt_prod`, `parA_statesAt_prod`, `parA_gac_pair_ge`,
`parA_gac_decided`), and four statements in each of `TickProduct.lean` and
`SemiMarkovProduct.lean` (`parA_weak_of_persistent`, `parA_static_cap`, `parA_decided_cap`,
`parA_pair_ge`, and their primed versions). All of them are laws of `parA` at common times or
capabilities of pair goals, each a separate induction over the histories of the race.

**Status (18 December 2026, wave 11, S3SG round 4).** Ten of the fourteen open statements are
false as stated (ruling 112). Each is now a closed proposition with its disproof, and the repair is
stated beside it, without proof:

- `Trial/Parallel/Relations.lean`: `parA_stateAt_prod` (`ParAStateAtProd`, `not_parAStateAtProd`),
  `parA_statesAt_prod` (`ParAStatesAtProd`, `not_parAStatesAtProd`), `parA_gac_pair_ge`
  (`ParAGacPairGe`, `not_parAGacPairGe`), `parA_gac_decided` (`ParAGacDecided`,
  `not_parAGacDecided`).
- `TickProduct.lean`: `parA_weak_of_persistent`, `parA_decided_cap`, `parA_pair_ge`
  (`ParAWeakOfPersistent`, `ParADecidedCap`, `ParAPairGe`, with `not_…`); `SemiMarkovProduct.lean`:
  their primed versions.

One counter-model serves all ten: `parSGStuckCounter` in the new trial file
`Trial/Parallel/StuckEvent.lean`. It has two copies of a one-move world from `s₀` to `s₁`, which
are members of the Tick domain (hence timed members of the SemiMarkov domain) with persistent goals
and weak coverage. In component 2 the move is a sub-move (`wp = false`) of duration 0 that lands at
the terminal `s₁`. Component 2 wins the race at `(s₀, s₀, fresh)`, and the product reaches phase
`in₂` at `(s₀, s₁)`. There the pre-draw of component 2 is empty, so the product is terminal, and
component 1 never moves. The components' capabilities at `s₀` are 1 and 1, while the pair's is 0.
At the common time 1 the law of the product sits at `(s₀, s₀)`, whereas the product of the
components' laws sits at `(s₁, s₀)`. None of `IsTick`, `IsSemiMarkov`, `TimeInState` or
`EventTimes` rules out a sub-move that ends at a terminal state. `WaypointBeforeEnd` does, and each
repair (`…_of_waypointEnd`) adds it for both components. The statements do not need `μ (κ j) = j`.

Still open:

- The ten repairs.
- `parA_static_cap` and `parA_static_cap'`. These are likely true: a simulation by induction on the
  rank, in which the product's move law is component 1's mapped by the lift, and the weights agree
  because `parTime` is component 1's time once component 2's time is behind. A caveat is that the
  statement may hinge on goal labels outside the carrier, whose conditional policies need not be on
  the menu, and on the fuel of `linSolve`, which is larger in the product.
- `parA_sync_round` and `parA_sync_gac`, which were not attempted.

**Status (18 December 2026, wave 11, S3SG round 5).** Verdicts on the statements left open in
round 4 (ruling 112):

- `parA_static_cap` and `parA_static_cap'` are false as stated (`ParAStaticCap`,
  `ParAStaticCap'`; disproofs `not_parAStaticCap`, `not_parAStaticCap'` in the new trial file
  `Trial/Parallel/OffMenu.lean`). For a goal label of component 1 outside the human's goal set,
  the believed policy may charge actions off the menu. A move with such an action may have any
  wait in the component, while the race product gives it the wait that the times give. The
  repairs `parA_static_cap_of_carrier` and `parA_static_cap_of_carrier'` add that the goal is in
  the goal set. They are proved in `SafeAgents/Power/Axioms/ParStaticCap.lean` by a
  simulation of the two linear systems along the fuel of their recursion (`parSG_rankRec_sim`,
  `parSG_gacBelow_static_phase`).
- On the Tick and SemiMarkov domains the repairs `parA_decided_cap_of_waypointEnd(')` and
  `parA_pair_ge_of_waypointEnd(')` are false for the same reason. They are closed as
  `ParADecidedCapOfWaypointEnd(')` and `ParAPairGeOfWaypointEnd(')`, with their disproofs in
  `OffMenu.lean`. The further repairs add that both goals are in the goal sets.
  `parA_decided_cap_of_carrier` and `parA_decided_cap_of_carrier'` are proved in the new library
  file `SafeAgents/Power/Axioms/ParDecidedCap.lean`. `parA_pair_ge_of_carrier(')` are stated
  without proof.
- In `Trial/Parallel/Relations.lean` the repair `parA_gac_decided_of_waypointEnd` is false
  (`ParAGacDecidedOfWaypointEnd`; disproof `not_parAGacDecidedOfWaypointEnd` in the new trial file
  `Trial/Parallel/SubMoveWait.lean`). `TimeInState` lets a move inside an event keep the time
  while it has a wait, and the race product gives such a move no wait. The further repair
  `parA_gac_decided_of_subNoWait` asks the moves of component 1 inside an event to have no wait.
  It is proved in the new library file `SafeAgents/Power/Axioms/ParDecidedGac.lean`.

The proof of (PE2) at `(x₁, r, fresh)` follows the race. Component 2 is decided at once at `r` and
its draw there has duration 0, so it wins the race against component 1's later draw, which is
stored. Component 2 then lands at a terminal state at no cost of time. The product next starts the
stored draw and runs the plays of component 1 with component 2 standing still. The core is
`parSG_gac_decided`, which holds for every state policy of the product on the menu that is the
component's state policy at the component's events. For the closed policy of a pair goal,
`parSG_gac_decided_closeWith` does two things. At the draws of the product, whose owners of
component 2 are matched back to themselves (`ParMatched`), the policy is the image of the
components' closed policies (`parSG_closeWith_inl`, `parSG_closeWith_inr`). Elsewhere it may leave
the menu, so it is replaced by its part on the menu (`parSGMenuPart`), which has the same
capabilities because capabilities read a state policy only at the draws (`parSG_gac_congr`).

Still open:

- `parA_pair_ge_of_carrier` and `parA_pair_ge_of_carrier'`.
- `parA_weak_of_persistent_of_waypointEnd(')`.
- In `Relations.lean`: `parA_stateAt_prod_of_waypointEnd`, `parA_statesAt_prod_of_waypointEnd`
  and `parA_gac_pair_ge_of_waypointEnd`.
- `parA_sync_round` and `parA_sync_gac`, which were not attempted. They need a simulation of the
  joint events of the race through all the sub-moves of a round.

**Status (18 December 2026, wave 11, S3SG round 6).** Verdicts on the statements left open in
round 5 (ruling 112):

- `parA_weak_of_persistent_of_waypointEnd` and `parA_weak_of_persistent_of_waypointEnd'` are
  proved, with the statements unchanged, in three new library files:
  `SafeAgents/Power/Axioms/ParWeakReach.lean` (positive reach probabilities along moves),
  `ParWeakSteps.lean` (one move of the product) and `ParWeakCover.lean` (the closed policies and
  the two theorems). A component state in its persistent goal that is not terminal has a positive
  reach probability below it: every move keeps the goal, and by `WaypointBeforeEnd` the play does
  not end before a waypoint move, which hits (`parSG_gacBelow_pos_of_target`). The invariant
  `parSGPosInv` asks, phase by phase, that each component is in its goal or has a positive reach
  probability, that a stored draw starts a move along which that stays so, and, in a joint event,
  that component 1's time has not gone back. From each of its states some charged move of the
  product hits the pair goal or stays in it (`parSG_par_step`): the race is run with good draws of
  both components, the winner moves, and a component in its goal with no draw waits. Induction on
  the rank of the product gives a positive reach probability (`parSG_gacBelow_pos_of_step`). The
  closed policy is replaced by its part on the menu, as in round 5; that part is a policy at the
  draws of the product, because those draws are draws of the components
  (`parSG_gac_pos_closeWith`).
- `parA_pair_ge_of_carrier` and `parA_pair_ge_of_carrier'` stay open, and are likely true (proved
  since, see the last paragraph): the
  goal in the goal set rules out the off-menu counter-model, and `IsSemiMarkov` (moves inside an
  event have no wait) rules out the sub-move-wait counter-model. A proof needs a sub-solution of
  the product's discounted linear system by induction on the rank. Where a draw is stored, the
  value must carry the factor of the time from `parTime` to the stored event time. The factor
  cannot be divided out (the factor `χ` may be 0), so the values need a form free of division.
  That is not in the library.
- In `Trial/Parallel/Relations.lean`, `parA_stateAt_prod_of_waypointEnd`,
  `parA_statesAt_prod_of_waypointEnd` and `parA_gac_pair_ge_of_waypointEnd` are not refuted by
  either counter-model. They read the lifted profile `lift π`, which charges only actions of the
  menu, so the off-menu mechanism does not arise. In the sub-move-wait counter-model a component
  weighs a move inside an event by its wait and the product does not. That makes the component
  capabilities smaller, so it cannot break the bound (PE1) `≥`, and the laws `stateAt` and
  `statesAt` read the times `t`, not the waits. They stay open. Each needs a coupling of the race
  product with the pair of independent plays of the components, which is not in the library.
- `parA_sync_round` and `parA_sync_gac` were not attempted. They need a simulation of the joint
  events of the race through all the sub-moves of a round (the law of the next waypoint of `parA`
  against that of `syncProd`).

**Status (21 December 2026, wave 11, S3SG round 7 (a)).** The pair bound now has a division-free
proof with an explicit additional hypothesis. `parA_pair_ge_of_carrier_of_goalAtWaypoint` and
`parA_pair_ge_of_carrier_of_goalAtWaypoint'` are proved in
`SafeAgents/Power/Axioms/ParPairCap.lean`; the original `parA_pair_ge_of_carrier(')` stay open
(proved since, without the hypothesis; see the last paragraph).
The extra hypothesis `parSGGoalAtWaypoint G₂ g₂` says that component 2's goal is entered from
outside only by a waypoint move. It is needed at `jointMid` and `joint₂`: if component 1 is
already in its goal, persistence alone permits component 2 to enter its goal by a sub-move, but
the candidate value then changes from `1 * O₂` to `χΔ * Γ₁`. This is a failure of the candidate
sub-solution, not a counter-model to the original capability bounds.

The proof is split into `ParPairComp.lean` (relative values and the sub-solution principle),
`ParPairMoves.lean` (product moves), `ParPairV.lean` (stored values, the phase invariant and the
first draw), `ParPairDraws.lean` (the other draws), `ParPairSteps.lean` (non-race phases),
`ParPairRace.lean` (races and nonnegativity) and `ParPairCap.lean` (assembly). No value is
divided: a discount factor from the product time to an event time is carried as a multiplier.
The function `parSGPrV` is nonnegative on the invariant and satisfies the one-step inequality at
every phase, so `parSG_le_gacBelow` applies. At a fresh state with equal component times it is
exactly the product of the component capabilities. The closed product policy is replaced by its
part on the menu, as in rounds 5 and 6.

Multiplicativity of the duration factor is needed only at differences of component times, so
`parSGPrHyps` carries an implicit additive `timeDom`. SemiMarkov uses the full domain. Tick uses
integer casts and `parSGTickFactor γ`, defined as `γ^n` at a natural cast and 0 elsewhere; its
`[0,1]` bounds are global, while multiplicativity is proved on the integer domain. The abstract
product weight cannot be identified with `weight δ` at unreachable states, where `parA_isTick`
is false. Instead `parSG_gac_congr_reachable` proves capability congruence by rank induction on
the reachable closure, and `parA_unit_of_history` shows that every waypoint duration from the
fresh start is 0 or 1. Thus the Tick theorem keeps the original hypotheses on `δ`, with no
multiplicativity assumption added.

**Status (21 December 2026, wave 11, S3SG round 7 (b), strengthened capability repair).**
`parA_gac_pair_ge_of_waypointEnd_of_subNoWait_of_goalAtWaypoint` is proved in
`SafeAgents/Power/Axioms/ParRelationsCap.lean`. Beside `WaypointBeforeEnd`, it assumes no wait on
sub-moves of both components and `parSGGoalAtWaypoint` of component 2. The first extra hypothesis
is necessary for this proof route because `TimeInState` alone permits a component wait that the
race product discards; the second is the joint-second obstruction of round 7 (a). The proof uses
lifted profiles directly and the generic division-free pair theorem with the standard exponential
factor, whose multiplicativity holds on the full scalar domain. The original capability repair
stays open. The two path-law repairs also stay open: the terminal sub-move of `StuckEvent` is
excluded by `WaypointBeforeEnd`, and no new counter-model was found, so they need a coupling of
product and component paths.

**Status (21 December 2026, wave 11, S3SG round 7 (b), history projections).**
`ParPathProj.lean` proves that the existing `parHist₁` and `parHist₂` projections of a product
history are histories of the component forms. Component 1's current state is its displayed state
outside `jointMid` and `joint₂`; in those phases it is the landing stored in the phase
(`parHistSrc₁`). Pre-event charges determine both cases (`parHistSrc₁_eq_self`,
`parHistSrc₁_eq_new_of_pre_joint₂`). The two projection theorems are the first reusable step of
the path coupling for `parA_stateAt_prod_of_waypointEnd`; the path-law recurrence and the two
sampling claims remain open.

**Status (21 December 2026, wave 11, S3SG round 7 (b), path-law helpers).**
`ParPathLaw.lean` proves the fuel-stabilization lemma
`parSG_pathLaw_toFinsupp_of_rank_le`: above the start state's rank, extra path-law fuel has no
effect on the finite measure. The component ranks are bounded by the product rank
(`parSG_rank_histSrc₁_le`, `parSG_rank_right_le`). It also proves that a race has no entries
exactly when both input laws do (`parSG_race_isEmpty`) and introduces the phase-guard invariant
`parPathInv` with its fresh witness. These are the bookkeeping lemmas for the marginal path-law
induction. A first terminal-characterization attempt was removed after repeated dependent-type
normalization failures; terminal handling and the sampling claims remain open.

**Status (21 December 2026, wave 11, S3SG round 7 (b), invariant preservation).**
`parPathInv` now also requires stored draws in pending and in-event phases to be charged.
`parPathInv_pre_isEmpty` characterizes an empty product pre-event law by terminality of both
tracked components, and `parPathInv_move` preserves the invariant along every product move. The
latter uses `G₁.TimeInState fixed t₁`: without it, a component-1 sub-move need not keep the state
time required by the joint-phase guards. Stored-charge projections handle the losing draw in a
race, and `parSG_pre_joint₂_phase` identifies the possible sources of a `joint₂` draw. This
completes the phase bookkeeping needed before the marginal projected path-law induction; the
single-time and finite-list sampling claims remain open.

**Status (21 December 2026, wave 11, S3SG round 7 (b), projected path recursion).**
`parPathInv_endState_of_isHistory` and `parPathInv_endState_of_pathLaw_charges` extend the phase
invariant to the endpoints of all product histories and all charged paths. `parMove₁` isolates the
optional component-1 move in a product move, and `parHist₁_cons` decomposes the projected history
at its head. With these, `parSG_pathLaw_map_proj₁_succ` proves the exact one-step recursion of the
projected product path law. The remaining issue is the stuttering/marginal argument that sums
component-2-only prefixes; no over-strong full path equality is asserted yet, and both sampling
claims remain open.

**Status (21 December 2026, wave 11, S3SG round 7 (b), joint path-law independence).**
The optional-draw frontier `parSGPathOptionFrom` generalizes component path laws to pending race
phases. `parSGFrontier_step` proves its one-step recurrence in every phase. The race proof uses
`parSGPrOpt`, expectation exchange, and rank-fuel stabilization for left, right, and joint ties;
the other phases use the existing component move-law decompositions. The finite-fuel induction
`parSG_pathLaw_expect_projPair` then yields `parSG_pathLawFrom_map_projPair`, and its fresh-start
specialization proves that the paired component-history projection of the product path law is
exactly the product of the two component path laws. The original `stateAt` and `statesAt` repairs
remain open: mapping this independence through `lastWaypointBy` requires a separate invariant
relating component and product times.


**Status (21 December 2026, wave 11, S3SG round 7 (b), sampling repairs proved).**
`ParPathTime*.lean` completes the product-time argument. `parTimeGuard` and `parSampleInv` are
preserved by every product move. A completed joint block has exactly one component-1 waypoint,
whose landing is stored in `jointMid` or `joint₂`; incomplete trailing joint blocks are trimmed
until completion. Resting-state lemmas identify each displayed component state with its last
waypoint at every time at or after its state time. These facts yield
`parHistPair_lastWaypoint_terminal` and, by expectation congruence over charged terminal paths,
`parSG_stateAt_prod_of_waypointEnd` and `parSG_statesAt_prod_of_waypointEnd`. The original Trial
claims are now proved wrappers, so only the original capability repair and round 7 (c) remain
open here. The path-law API assumes only product `RankLaw` and `parSGMoveExistence`, not product
`WF`; the latter is proved from component `WF` by `parSG_exists_move`.


**Status (22 December 2026, wave 11, S3SG round 7 (c), synchronous round and GAC).**
`ParSyncRound*.lean` proves `parA_nextWaypointAt_fresh_of_round`: from a fresh equal-horizon round
start, the weighted first-waypoint kernel of `parA` is the product of the component waypoint
kernels, mapped to the fresh phase. Its fresh, `joint₁`, `jointMid`, and `joint₂` recurrences run
the two parts of a joint event separately. `parA_sync_round_of_round` identifies this with the
synchronous product using the unit-weight independence theorem and waypoint weight scaling.
`ParRoundGac.lean` supplies the generic next-waypoint and terminal GAC recurrences, proves that
every charged synchronous next-waypoint landing starts both rounds with equal horizons and lower
rank, and derives `parA_sync_gac_of_round` by induction on the sum of component ranks. The two
original Trial theorems are thin wrappers; round 7 (c) is complete. Only the original capability
repair of round 7 (b) remains open in `Relations.lean`.


**Status (22 December 2026, wave 11, S3SG round 7 (b), original capability repair disproved).**
`Trial/Parallel/OriginalCap.lean` proves `not_ParAGacPairGeOfWaypointEnd` with exactly the
original assumptions. A sub-move with well-formed `WaitPiece.cut 2 1 (1/2)` is followed by a
zero-duration waypoint; component 2 is terminal and already in its goal. Its discount at rate 1
is `4/3 − (2/3)e⁻¹ > 1`, but product GAC is at most 1. Thus waypoint-ending alone cannot repair
the pair-capability bound. The strengthened theorem with no sub-move waits and waypoint goal
entry remains valid. This settles the last open item of round 7 **under the current `WF`
definitions**. The counterexample essentially uses the fact that `WF` does not bound wait
discounts by 1: a unit-discount domain excludes `badWait`, and the disproof says nothing about
the claim restricted to that stronger domain. Whether `WF` itself should impose that bound is a
separate model-design question.

**Status (25 December 2026, wave 12, pair capability).** `parA_pair_ge_of_carrier` and
`parA_pair_ge_of_carrier'` are proved, with the statements unchanged
(`SafeAgents/Power/Axioms/ParPrimeTick.lean`, `ParPrimeSemiMarkov.lean`): (PE1) on the Tick domain
and on the timed part of the SemiMarkov domain, for persistent goals in the goal sets, where every
play of both components ends with a waypoint move. The hypothesis `parSGGoalAtWaypoint` of round 7
(a) is not needed. The claim of round 7 (b) holds on the unit-discount domain, where the discount of
the wait of every move of both components is at most 1 (`parAGacPairGeOfWaypointEndOfUnitDiscount`,
`Trial/Parallel/UnitDiscount.lean`); its counter-model is outside that domain at rate 1
(`not_unitDiscount_parOriginalCapCounter`). In the library,
`parA_gac_pair_ge_of_waypointEnd_of_subUnit` (`ParUnitCap.lean`) asks the bound only of the
sub-moves.
