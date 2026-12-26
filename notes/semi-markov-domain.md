# The SemiMarkov domain: specification (draft)

Draft of 14 December 2026, written before the trial files (plan rule 35). The frame is rulings 82
and 83 (`DECISIONS.md`): the framework's results are stated on the **SemiMarkov domain**, event
game forms whose durations are real numbers with laws of any type, duration 0 included, with
their goal and policy data. The **Tick domain** (`IsTick`, [the Tick note](tick-domain.md)) is its
part with integer times and durations 0 or 1; the **Round domain** (`IsRound`,
`Trial/Power/Round.lean`) is the EMPO paper's synchronous rounds of duration 1. Ruling 83 (a): the
predicate of the Tick domain "keeps the goal and policy data and weak coverage, drops the integer
times and the rule of durations 0 or 1"; "a statement that needs durations 0 or 1 keeps it as a
hypothesis". Further sources: rulings 38, 46 to 48, 55, 56, 58, 59, 62, 75 and 81; plan tasks
2.1 (b), 2.11, 2.19 and 2.20; `notes/parallel-evolution.md`; `notes/model-design.md`, Sections 2,
2.14, 3.3 and 8; the core (`SafeAgents/Core/Wait.lean`, `SafeAgents/Core/Fin.lean`,
`SafeAgents/Bridges/Mathlib.lean`); the Tick files (`Trial/Power/TickDomain.lean`,
`TickModel.lean`, `TickReadings.lean`, `TickExamples.lean`, `Trial/Parallel/TickProduct.lean`).
This note is phase 1. It puts no Lean file into the repository. *14 December 2026*: the user's
answers to its questions (rulings 84 and 85) are in Section 11, which prevails where it differs.
*25 December 2026*: what Lean has proved or refuted since, and where the files are now, is in
Section 11.6. The status marks of Sections 1 to 11.5 are those of 14 December, except where a
sentence names a later result.

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. The
note states what holds, what fails and what is open, with the example where something fails.
Each of the seven points of the task gives options, a recommendation and the reason.

**Status marks.** [read off]: read off the cited declaration of the repository on 14 December
2026, not compiled for this note; [proved in Lean]: a declaration of the repository without
`sorry`; [stated in Lean]: one with `sorry`; [evaluated in Lean]: a number the repository's
examples check by `decide +kernel`; [by hand]: a proof on paper in this note, not checked;
[a sketch]: an argument whose steps are named but not all written; [computed in scratch]: a
computation in a private scratch script, exact (fractions) or floating point as said, not Lean;
[cited]: a published theorem, not checked against its source; [open]; [proposed]. In Section 8:
P, to be proved in phase 2; S, stated, may stay `sorry` (rule 37); E, evaluated by the kernel;
V, an optional variant.

**Words.** A *start state* is a state at which an event starts (`StartStates`: every waypoint
move lands at one, no sub-move does). The *duration* of an event is the wait on its waypoint
move; sub-moves take no time (ruling 38). A member is *timed* if it carries a time
`t τ : X → K` with `Timed` (Section 2.2): the time in the state and the event times. The *timed
part* of the domain is the set of its timed members. An *instant state* of an event at age a is
the state of the event a units of time after it started, the time waited being part of the state
(ruling 62). WC is weak coverage (ruling 59 (a)), GP goal persistence (ruling 59 (b)).

**Labels.** Reading codes ((C1c), (I6a), (T0-w), (R0), …) and the results (M1) to (M19) are those
of the Tick note; (PE1) to (PE3) those of `notes/parallel-evolution.md`. (S1) to (S9) are this
note's results.

Contents: 1, summary; 2 to 8, points 1 to 7 of the task; 9, open points; 10, findings; 11, the
answers of 14 December 2026 (rulings 84 and 85), what they change for phase 2, and (11.6) the state
in Lean on 25 December 2026.

---

## 1. Summary of the recommendations

1. **`IsSemiMarkov`** keeps every clause of `IsTick` but `time`, `unit` and `events`; `sub`
   reads `hold m = NoWait.noWait`. No time replaces `t τ : X → ℤ`: the time is a named predicate
   `EventGameForm.Timed fixed t τ` with `t τ : X → K`, a hypothesis of the statements that read
   times (option 1b). Ruling 81 forces this: some members of the Round domain have no time
   function (S1).
2. **Time and laws.** The claim of the brief holds, with the qualifications of Section 3.1. The
   domain covers laws of any type by leaving the time out of the predicate. In phase 2 the
   predicate and the readings are on the finite family `WaitLaw K` (real fixed durations,
   exponential and cut clocks, their sequences and mixtures), and the form clauses are generic in
   the type of laws (option 2c). `parA` needs both components timed; a race of a fixed wait with
   a clock has no finite product (S2); timed products need a multiplicative factor (S3).
3. **Closure.** Adding a goal and adding a human keep the clauses and WC as on the Tick domain;
   the delay by any law, the insertion of a copy and the split of a fixed wait at any age are
   operations of the domain; `parA` is an operation on the timed part only, for a matching with
   `μ (κ j) = j`, and keeps WC under GP at the fresh start states only, if every play of both
   components ends with a waypoint move (11.6).
4. **Inclusions.** `IsTick.toSemiMarkov` drops clauses. `IsRound.toSemiMarkov` and
   `isRound_iff_semiMarkov` hold for every member, with no horizon and no time. Round ⊂ Tick holds
   only for members with a time function (S1), against the wording of ruling 83 (b).
5. **Ruling 56 with real durations.** "One step later" becomes "a time d later" for every d ≥ 0;
   (C3-t), (M2), (M3) carry over and (M4) holds with real exponents (S4); sure delays of every
   duration turn the log-periodic family of (I6d) into powers (S5), for an increasing inner
   function; the state-wise gap of (M6) is gone for clocks (S6). T: on the Round domain the instant
   reading of ruling 62 is not the paper's (4), and (4) is not invariant under splitting a round
   (S7); Q2 asks which reading T takes.
6. **Table** (Section 7): the record, start-state, WC, GP, goal and operation statements carry
   over; the readings that read times carry over on the timed part with times in K; the tick
   sequences, `unit`, `hold_mem`, `delay` with `d : Bool`, `OneUnitAt` and `DecidedPair` need
   durations 0 or 1; the statements on the product `parA` (rows 19 to 22) fail as stated already on
   the Tick domain and are corrected (11.6); `IsRound.toTick` has no extension to all members, and
   `parA_pair_ge` needs a multiplicative factor once durations are real.
7. **Phase 2**: five files (Section 8), with P for the predicate, the inclusions and the
   operations' definitions, S for closure under `parA`, the capability identities and the
   theorem-like claims, E for the examples (S1), a clock member and the split of a round.

---

## 2. The predicate `IsSemiMarkov` (point 1)

### 2.1 The clauses

| Clause of `IsTick` | In `IsSemiMarkov` | Reason |
|---|---|---|
| `gameWF` | kept | the laws of the form |
| `dataWF`, `flat`, `listed`, `reach` | kept | the goal data |
| `robot`, `relevant_eq` | kept | the policy data: one robot, the same counted humans |
| `unitWeights` | kept; `posWeights` in its place since ruling 85 (b) (11.1) | record data; ruling 83 (a) drops only times and durations; Q3 |
| `starts` | kept | WC and the readings are asked at start states |
| `sub` | kept, as `hold m = NoWait.noWait` | sub-moves take no time (ruling 38) |
| `time`, `events` | dropped, into `Timed` | Section 2.2 |
| `unit` | dropped | the hypothesis "durations 0 or 1" of ruling 83 (a) |

WC stays outside the predicate, in the admissible pairs (`SemiMarkovAdm`), as on the Tick domain:
ruling 59 (a) makes the domain one of admissible pairs of a model and a robot policy.

- `sub` and not `InstantSubmoves`: the core's `InstantSubmoves` asks in addition that draws keep
  the state, which fails for `parA` [read off: `SafeAgents/Core/Fin.lean`; the Tick note, Section
  2.6]. Without the time in the state `sub` and `gameWF` are the only clauses on the laws; without
  `sub` the duration of an event would not be the law on its waypoint move.
- `WaitLaw.none = NoWait.noWait` holds by `rfl` (`WaitLaw.noWait_eq`) [read off], so Tick's
  `sub` is the new `sub` at `D = WaitLaw K`.
- Scalars: `[Semiring K] [PartialOrder K]` (those of `HumanModel.WF` and `WeakCoverage`); `Timed`
  needs `[Ring K] [PartialOrder K]` (`TimeInState` subtracts, `EventTimes` compares); `parA`
  needs `[LinearOrder K]` [read off].

### 2.2 What replaces the time

- **(1a)** A time in the scalars as a clause: `t τ : X → K` with
  `TimeInState WaitLaw.fixed t` and `EventTimes t τ`.
- **(1b)** No time in the predicate. The time is the named predicate [proposed]

  ```lean
  structure EventGameForm.Timed [Ring K] [PartialOrder K] (G : EventGameForm S X K D)
      (fixed : K → D) (t τ : X → K) : Prop where
    time : G.TimeInState fixed t
    events : G.EventTimes t τ
  ```

  asked as a hypothesis by every statement that reads times; at `D = WaitLaw K`,
  `fixed = WaitLaw.fixed`; for the measure instance, `fixed d = fixedWait d.toNNReal`.
- **(1c)** Times in a type of their own (the open item of ruling 38). `TimeInState` takes
  `t : X → K` with `fixed : K → D` [read off], so this changes the core; it is not needed here.

**Recommendation: (1b).** Reasons:

1. **Ruling 81.** The inclusion of the Round domain is asked for all members. Under (1a) it holds
   only for members with a time function, and some members have none:

   **(S1)** [by hand; to be checked in phase 2 as E/P]. A member of the Round domain without a
   time function. `RoundForm` with the robot and one human, singleton menus, states a, b, c, c
   terminal; from a chance lands at b or c with 1/2 each, from b at c; one goal, the reach goal of
   all states (coverage holds). In `toGame` the waypoint move of each round has the law
   `WaitLaw.fixed 1` and sub-moves keep the time. With `TimeInState WaitLaw.fixed t`, the rounds
   from a give `WaitLaw.fixed 1 = WaitLaw.fixed (t c − t a)` and `= WaitLaw.fixed (t b − t a)`,
   and the round from b gives `t c − t b = 1` (`WaitLaw.fixed_inj` [proved in Lean]); so
   `t c − t a` is 1 and 2, and 1 = 0 in K. No `t : X → K` exists for nontrivial K, so the member
   satisfies no time clause of type (1a), and no `IsTick` with any `t τ : X → ℤ`. It has no
   `HasHorizon` either (the rounds that remain at a are 1 or 2).

2. **Ruling 82 (a): laws of any type.** With the point law as `fixed`, `TimeInState` gives every
   waypoint move a point law; exponential clocks occur only without the time (Section 3.1). Under
   (1a) the domain would contain no member with a clock.
3. **Ruling 48 (b)** says the time "may be taken" into the state: a permission, used where a
   statement needs it (hitting times in time, durations of events, products by `parA`).
4. **Precedent.** The general-layer readings (I7p), (I7-S), (I7-Z) and (P8-Z)
   (`AxiomI7p`, `AxiomI7SGen`, `AxiomI7ZGen`, `AxiomP8ZGen` in `Trial/Power/Axioms/Parallel.lean`)
   already take `TimeInState WaitLaw.fixed t` and `EventTimes t τ` as hypotheses [read off].
5. **The name.** A semi-Markov decision process has a law of the sojourn time per transition and
   no clock in the state; with the clock in the state it is a Markov process on (state, time).

What it costs: the readings that read times (Section 7) range over the timed part. For (C1c) an
untimed reading by discounted weights is a variant (Section 6.1).

### 2.3 The weights

- **(w1)** Keep `unitWeights` (ruling 83 (a) word for word; the readings carried over from the
  Tick files are unweighted, as the paper).
- **(w2)** `PosWeights` in its place (ruling 58: weights serve "what we ultimately want"; ruling
  82: all results are stated on this domain); the unweighted readings then take `UnitWeights` as
  a hypothesis.
- **(w3)** No weight clause.

**Recommendation: (w1)** for phase 2, with Q3 to the user. The weighted axioms live on the general
layer (`Trial/Power/Axioms/Weighted.lean`), where `semiMarkovDomain` (Section 8.1) can be used with
`PosWeights` as a hypothesis whichever answer Q3 gets.

---

## 3. The time in the state and general laws (point 2)

### 3.1 The claim of the brief, checked against the core

The claim: in the core's finite form a move lands on one of finitely many states, so with the
time in the state every event ending has a fixed duration; random durations are then chance moves
between states; continuous laws are possible only without the time in the state or on the
measurable layer.

1. *Finitely many moves* [read off]. `pre x : FinDist K (S.E × X)`, `land` and the profiles are
   weighted lists, so every state has finitely many moves. The type `X` may be infinite.
2. *A fixed duration per waypoint move*: holds with two qualifications [read off].
   `TimeInState fixed t` puts `hold m = fixed (t m.dst − t m.src)` on every waypoint move and
   keeps `t` along sub-moves. It is parametric in `fixed : K → D`; it puts the time in the state
   only when `fixed` is the point law (`WaitLaw.fixed`, or `fixedWait` for the measure instance).
   And it says nothing about the laws of sub-moves; that they are no wait is `sub`.
3. *Random durations* [by hand]. The duration of an event is a random variable over its moves.
   Under `TimeInState` alone it is a finite mixture of point laws over the draw, the actions and
   the landing, so it may depend on the players' actions. Under `EventTimes` (`keep` makes the
   event time constant along the event, `land_time` puts the landing at it) it is `τ y₀ − t x`,
   fixed by the first draw `(e₀, y₀)` of the pre-event kernel at the start state `x`: a mixture
   over that kernel, not over chance's moves in general. In the Round domain the first draw is the
   robot's event and keeps the state, and every duration is 1.
4. *Continuous laws*: holds [read off]. Under `TimeInState` with the point law every waypoint law
   is a point law. Without it the finite family has exponential clocks and cut clocks
   (`WaitPiece.clock`, `WaitPiece.cut`), and the measure instance every law on [0, ∞)
   (`ProbabilityMeasure ℝ≥0`, `WaitWF` true, `laplaceWeight`). On the measurable layer (task 2.11)
   the time can be a continuous coordinate of the state and coexist with continuous laws.
5. *The direction of time*, which the claim leaves out [by hand]. At `D = WaitLaw K`, `gameWF`
   asks `0 ≤ d` of every fixed piece, so durations are not negative. For the measure instance
   `WaitWF` is true and `fixedWait ∘ toNNReal` cuts negatives off, so `gameWF` does not stop `t`
   from falling. `EventTimes` does: `not_past` at the draw of a waypoint move `m` and `land_time`
   give `t m.src ≤ τ m.y = t m.dst`. This is why `Timed` holds both parts.
6. `EventTimes` is in `Trial/Parallel/Product.lean`, not in the core [read off]; `Timed` would
   move with it if the core takes it.

### 3.2 How the domain covers laws of any type (ruling 48 (a))

The core is generic in the type of laws `D` (`EventGameForm S X K D`, default `WaitLaw K`; the
classes `NoWait` and `WaitWF`; `weight δ m = δ (G.hold m)`), and so are `StartStates`,
`Persistent`, `EventPersistent`, `TimeInState`, `parA`, `parC` and the metrics [read off]. The
record layer is not: `WorldModel S X K` extends `EventGameForm S X K` (`Trial/Models/World.lean`);
`HumanModel.WF`, `aimed` and `cap` take `EventGameForm S X K` (`SafeAgents/Models/Humans.lean`); the
objects of part (e) and `GenDomain` read `WorldModel S X K`, and `RuleFamily` gives weights through
`WaitLaw.discount` [read off].

- **(2a)** Make the record generic now: `WorldModel S X K D` with the default `WaitLaw K`, the
  functions of `HumanModel` over `EventGameForm S X K D`; `IsSemiMarkov` for every `D` with
  `NoWait` and `WaitWF`. The record's functions do not read `hold`, so this is mechanical
  [by hand, not checked]; it edits two existing trial files. The objects stay at `WaitLaw K`
  until a class of discount weights on `D` exists (a weight `D → K` per rate with no wait at 1
  and `fixed d` at e^(−ωd); `laplaceWeight` for measures).
- **(2b)** `D = WaitLaw K` throughout phase 2; general `D` with the measurable layer (task 2.11).
- **(2c)** As (2b) for the predicate and the readings, and the form clauses generic now:
  `EventGameForm.SemiMarkovForm G start := G.WF ∧ G.StartStates start ∧ sub`, for every `D`.

**Recommendation: (2c).** It needs no change to existing files. At `WaitLaw K` the domain already
has real fixed durations, exponential and cut clocks and their sequences and mixtures. The form
clauses can be checked on the measure instance, and (2a) follows when the objects get a weight
class. Q4 asks whether this scope is enough for phase 2.

### 3.3 What the products need (ruling 48 (b))

- **`parA`** [read off]: `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂` with `[NoWait D]`, `[Ring K]`,
  `[LinearOrder K]`; it reads of `D` only `fixed` and `noWait`, stores a pending draw and races
  the event times `τ`. It needs both components timed. With `EventTimes` the rest of a pending
  wait is the fixed `τ − (current time)`, read from the state, as ruling 48 (b) asks [by hand].
- **`parC`** (`Trial/Parallel/Clocks.lean`) [read off]: components whose waits are exponential
  clocks or instants (`clock : K → D`, rates `Λ`, flags `inst`), with no time: a clock does not
  age.
- **(S2)** [by hand]. *A pending fixed wait raced against a clock has no finite product.* If the
  clock rings at time u before the fixed wait d ends, the rest d − u takes a continuum of values,
  which the product's state would have to hold; `pre` is a weighted list. On the measurable layer
  the product is a kernel on (state, age) and needs the law of a wait given its age, an operation
  `D → K → D` [proposed]: the conditional law of T − a given T > a for measures.
- **(S3)** [by hand]. *Timed products need a multiplicative factor.* In `parA` an event of
  component 1 of duration d₁ + d₂ is cut by an event of component 2 at d₁ into two waypoint
  moves of the product with `fixed d₁` and `fixed d₂`. Under `WaitLaw.discount ω χ` the product's
  path gets χ(d₁)·χ(d₂) where the component alone gets χ(d₁ + d₂). Over ℝ with the exponential
  they agree; over ℚ, with a table of factors, only where the table is multiplicative. On the
  Tick domain no event is cut (event times are integers and durations at most 1), which is why
  `parA_pair_ge` asks only `δ (fixed 0) = 1` and `δ (fixed 1) ∈ [0, 1]` [read off].

---

## 4. Closure (point 3)

| Operation | Clauses | WC | Needs | Status |
|---|---|---|---|---|
| adding a reach goal | kept | kept | the believed law a policy; volume 1 | proved |
| adding a human | kept | kept if the human has it | joint laws, marginals kept | proved, on `SemiMarkovModel` |
| delay by a law `l` | kept | kept | none | proved, on `SemiMarkovModel` |
| inserting a copy, duration 0 | kept | kept | the copy rule | proved, on `SemiMarkovModel` |
| splitting a fixed wait at age a | kept | kept (S9) | timed member, 0 < a < d | [by hand]; not in Lean |
| `parA` | kept, timed part | at fresh states, GP | both timed; matching with `μ (κ j) = j`; for WC, plays end with a waypoint move | proved; false without the last two |
| `parC` | kept | as `parA` | clocks and instants only | the laws of the form proved if `0 ≤ Λ₁`, false without; the rest [open] |
| synchronous product | kept | as `parA` | `RoundClauses`, `OwnersMatch` | clauses proved; WC [by hand] |

- **Adding a goal.** `IsTick.addGoal`, `WeakCoverage.addGoal` and `GoalsPersistent.addGoal` are
  proved for the Tick domain [proved in Lean]; adding a goal changes neither the form nor a time,
  and the last two read no clause of a domain, so the same proofs serve [by hand]. GP is kept if
  the new goal is persistent.
- **Adding a human** (on `SemiMarkovModel`, Section 8.2). As `TickModel.addHuman`
  (`addHuman_weak` [stated in Lean]): the new laws are joint laws whose marginals on the old
  humans are the old laws; the new human has the weight 1 (w1); the wait of a round does not
  depend on the new human's action. WC is kept if the new human has a goal of positive reach
  probability at every start state (a goal of all states suffices).
- **Delay** by any law `l` before a state s, to a new state s₀ in no goal: clauses kept; WC kept,
  since WC reads the weight 1, under which the delay does not change reach probabilities; under
  (1) the capability is δ_h(l)·C(s) [by hand]. On the Tick domain `l` is `fixed 0` or `fixed 1`
  (`TickModel.delay` with `d : Bool`).
- **Splitting** a fixed wait d at age a, 0 < a < d, on a timed member: a new start state at time
  t + a, the instant state of age a (Section 6.4). On the Tick domain it led out (a wait of 1
  splits only into 0 + 1, the insertion) [read off: the Tick note, Section 2.6]. A clock can be
  split by the cut piece: with probability 1 − e^(−λa) `cut λ a` to the landing, else `fixed a`
  to the new state and the clock again; this needs e^(−λa) in K [by hand]. A general law is
  split with its law given the age (Section 3.3).
- **`parA`** on the timed part. The hypotheses of `parA_isTick`: the matching
  (`GameSig.IsMatching`), `ParMatched`, the robots and the counted humans matched. They do not
  suffice (`not_parAIsSemiMarkov`: the believed joint policy can leave a menu); with `μ (κ j) = j`
  for every mover `j` of component 2 the clauses are proved (`parA_isSemiMarkov_of_inverse`). The
  product is timed by `parTime` and `parEventTime` (`parA_timed`); `parA` puts no wait on sub-moves
  [read off], so `sub` holds; `gameWF` needs the product's durations not negative, which holds at
  every product state (`EventGameForm.parA_wf`); the start states are `parStart`
  (`parA_startStates`). WC: not kept without GP (the example of the Tick note, Section 2.6); under
  GP kept at `parFreshStart` if every play of both components ends with a waypoint move
  (`parA_weak_of_persistent_of_waypointEnd'`; false without this condition,
  `not_parAWeakOfPersistent'`); it can fail at pending start states (`TickExample.PendingExample`
  [evaluated in Lean]). Untimed members have no `parA` product.
- **`parC`**: the members whose waits are clocks or instants, untimed. The laws of the product form
  are proved if the rates of component 1 are not negative, at its instant states too
  (`parC_wf_of_rate_nonneg`; false without, `not_parCWF`), and so is the rank law (`parC_rankLaw`).
  `IsSemiMarkov` and WC of the product are not stated in Lean [open].

---

## 5. Inclusions (point 4)

### 5.1 Tick ⊂ SemiMarkov

```lean
theorem IsTick.toSemiMarkov (h : IsTick W H r humans start t τ) :
    IsSemiMarkov W H r humans start
theorem IsTick.timed (h : IsTick W H r humans start t τ) :
    W.toEventGameForm.Timed WaitLaw.fixed (fun x => (t x : K)) fun y => (τ y : K)
theorem isTick_iff_semiMarkov :
    IsTick W H r humans start t τ ↔ IsSemiMarkov W H r humans start ∧
      W.toEventGameForm.Timed WaitLaw.fixed (fun x => (t x : K)) (fun y => (τ y : K)) ∧
      ∀ m, W.IsMove m → W.wp m.e m.y = true → t m.dst = t m.src ∨ t m.dst = t m.src + 1
```

Immediate [by hand]: the clauses of `IsSemiMarkov` are clauses of `IsTick` (`sub` by
`WaitLaw.noWait_eq`), and `Timed` is `time` with `events`. With `TickAdm` this gives
`TickAdm.toSemiMarkov`. The hypothesis "durations 0 or 1" of ruling 83 (a) is the third conjunct
with integer times; a statement that needs it takes `IsTick` itself.

### 5.2 Round ⊂ SemiMarkov, for every member

```lean
theorem IsRound.toSemiMarkov (h : IsRound W H r humans stage) :
    IsSemiMarkov W H r humans fun x => stage x == 0
theorem IsRound.semiMarkovAdm [ZeroLEOneClass K] [NeZero (1 : K)]
    (h : IsRound W H r humans stage) (π : Profile S K) : SemiMarkovAdm W H π
theorem isRound_iff_semiMarkov :
    IsRound W H r humans stage ↔ IsSemiMarkov W H r humans (fun x => stage x == 0) ∧
      Coverage H humans (fun x => stage x == 0) ∧ RoundClauses W r humans stage ∧
      ∀ m, W.IsMove m → W.wp m.e m.y = true → W.hold m = WaitLaw.fixed 1
```

Route [by hand]: the proof of `IsRound.toTick` without its time clauses. `starts` is
`IsRound.startStates` and WC is `Coverage.weak` with `IsRound.coverage'`, neither of which needs a
horizon [proved in Lean]; `sub` is `IsRound.time` at `wp = false`. The equivalence is that of
`isRound_iff_tick` [proved in Lean] with the clause "every waypoint move has `fixed 1`" in place
of the time: `IsRound.time` is exactly `sub` together with that clause. Nothing asks a horizon or
a time, so this is the inclusion of ruling 81 for every member.

The route the brief suggests, "the time as the stage counted upwards", is not needed under (1b),
and under (1a) it fails: counting rounds from a root gives a time only if every history from the
root to a state has the same number of rounds, which (S1) violates.

### 5.3 Round ⊂ Tick: only with a time function

A member of the Round domain is in the Tick domain exactly when it has a time function
`t : X → ℤ` that rises by 1 on waypoint moves and stays the same on sub-moves [by hand: `Timed`
with τ = t + 1 then holds, since every draw keeps the state (`draw_same`); conversely `fixed 1`
forces the rise, as in `isRound_iff_tick`]. A horizon gives one (t = −T, `IsRound.toTick`
[proved in Lean]); counting rounds upwards from a root gives one where the rounds are graded;
(S1) has none. Proposed: `IsRound.toTick'` with a time function in place of `HasHorizon` (P).

**Finding.** Ruling 83 (b) reads "Round ⊂ Tick ⊂ SemiMarkov (the first inclusion is ruling 62, to
be proved in general under ruling 81)". Round ⊂ Tick is false for some members, by (S1). What
holds for every member is Round ⊂ SemiMarkov, the target that ruling 81 names through ruling 82.
Q1 asks how the chain is to be read.

---

## 6. What ruling 56 ruled, with real durations (point 5)

### 6.1 "One step later" read in time

- **(C3-t)** (the capability is 1 exactly where the goal is attained surely now) carries over
  word for word on the timed part, with hitting times in K [by hand]. On an untimed member
  "attained now" asks every wait before the hit to be no wait; this needs a predicate "the point
  law at 0" on `D` [proposed].
- **(M2)** ((C1c) and the strict part of (C3) read at states conflict) carries over: the domain
  has events of duration 0 [by hand].
- **(M3)** ((C4a), one dependence for all durations, conflicts with (C3-t)) carries over with
  the durations 0 and any d > 0 [by hand].
- **(S4)** [a sketch]. *(M4) holds with real exponents.* On the timed part, (C1c), (C2a),
  (C3-t), (C4-t) for every duration d ∈ K, d ≥ 0, and (C5a) give f(C(x)) = E a^(τ_g − t(x)), with
  f continuous and strictly increasing on [0, 1], f(0) = 0, f(1) = 1, a ∈ (0, 1). The argument of
  (M4) gives, for each d, f(C(x)) = a_d·E f(C(x′)) at a start state with a sure event of duration
  d (x′ the next start state). Two events of durations d₁ and d₂ in a row and one event of
  d₁ + d₂ to the same states have the same law of the hitting time, so (C1c) gives
  a_(d₁+d₂) = a_(d₁)·a_(d₂); a_0 = 1, and a_d < 1 for d > 0 by the strict part of (C3-t). So
  d ↦ a_d is multiplicative and decreasing, hence a_d = a^d with a = a_1 (Cauchy's equation with
  monotonicity [cited]). It needs events of every duration in the domain (`fixed d`). In Lean
  `a ^ k.toNat` becomes `Real.rpow a k`. Proved in Lean with the steps of (C4-t) and (C5a) read at
  the end of the event (`smFirstTheoremGACEnd`). With the steps read at the start state no object
  meets (C1c), (C2a) and (C5a) (`not_axiomsC1cC2aC5aSM`), so `SMFirstTheoremGAC` holds emptily.
- **(C1c) on untimed members.** The law of the hitting time is then not a weighted list (clocks).
  A reading without the time: equal discounted weights E e^(−ωτ_g) for every rate ω ≥ 0, which
  over ℝ determines the law of a time that is not negative (uniqueness of the Laplace transform
  [cited]). Variant V; phase 2 states (C1c) on the timed part.
- **Delays.** "One step later" in the delay axioms becomes "a time d later" for every d ≥ 0; on
  the general layer this is (I6-D) (`AxiomI6D` with `WaitsThen x₁ x₂ d`, any real d ≥ 0)
  [read off].
- **(S5)** [by hand; the scaling theorem cited as in (M8)]. *Sure delays of every duration make
  (I6d) and (P5d) give powers, for an increasing f.* On the Tick domain the sure delays have the
  factors γ_h and its powers only, and with (A-I) (I6d) leaves the log-periodic family
  f(x) = x^ζ·Θ(log_γ x) ((M8)). On the timed part the factors e^(−ω_h d) fill (0, 1], so
  f(cx) = κ(c)·f(x) for every c ∈ (0, 1]; with f strictly increasing, f(0) = 0 and continuity,
  f = αx^ζ. The random-wait gadget of (M8) is not needed for (I6a) there: a sure wait d with
  e^(−ω_h d) = c does it. At level P one delay scales human h by e^(−ω_h d); "every capability of
  every counted human γ times" needs one rate for all counted humans, as the paper's rule family
  has. In Lean, for the level I: the sum form does not ask f increasing, and as stated there the
  claim is false (`not_findingI6dPowerSM`, with an f that is continuous, 0 at 0 and no power); it is
  proved for f strictly increasing on [0, 1] (`findingI6dPowerSMMono`; from (I6a),
  `findingI6aPowerSMMono`).

### 6.2 Values filling [0, 1]

- Over the domain the capabilities fill [0, 1], as on the Tick domain (an event of duration 0 that
  reaches the goal with probability p) and also by `fixed d` (γ^d under (1)) [by hand].
- **(S6)** [by hand]. *State by state the gap depends on the laws.* At a start state whose next
  event lasts at least d_min > 0 surely, every goal that does not contain it has a capability of at
  most e^(−ω_h d_min) under (1). With a clock (a law with mass near 0) there is no gap. Ruling 56
  point 3 ("the gap between γ_h and 1 is gone") holds on this domain state by state for members
  with such laws, and over the domain for all.
- **(PE3)** runs in its continuous-time form [by hand]: at the states of the proviso of (PE2)
  (component 1's next event of positive duration d), every y ∈ (0, 1) is a capability
  (y = e^(−ω_h d)), so the change of step 2 in (M13) (multiplicative first on (0, γ_h]) is not
  needed.

### 6.3 T and L weighted by time

For a play from s_0 with start states s_0, …, s_n (s_n terminal) at times t_0 ≤ … ≤ t_n, and
γ_r = e^(−ω_r):

- **Per-event reading** [proposed; the Tick note's (4) in time-weighted form, with real d]:
  T_ev = −ld Σ_k γ_r^(t_k − t_0)·[d_k]·2^(−ηP(s_k)), with d_k = t_(k+1) − t_k,
  [d] = (1 − γ_r^d)/(1 − γ_r), and [1] for the terminal state. [d] is ∫_0^d e^(−ω_r u) du divided
  by its value at d = 1, so T_ev is decision 2's integral with P held at its start-state value
  during each event, up to the constant −ld((1 − γ_r)/ω_r). On the Round domain T_ev is the
  paper's (4) [by hand, the Tick note, Section 3.4].
- **Instant reading** (ruling 62) [proposed]: T_inst = −ld (ω_r/(1 − γ_r))·∫ e^(−ω_r(u − t_0))·
  2^(−ηP(x_u)) du over [t_0, t_n + 1), with x_u the instant state at time u and the terminal state
  on [t_n, t_n + 1). States of duration 0 weigh nothing.
- **(S7)** [computed in scratch]. *On the Round domain the instant reading is not (4), and (4)
  is not invariant under splitting a round.* One human, goals G₀ (all states) and G₁ = {y},
  γ_h = γ_r = 1/4, ζ = 2, the other parameters 1, so 2^(−P) = 1/(1 + C²) with C = C^{G₁}; play 1:
  s to y surely in one round; play 2: s to y or n with 1/2 each, the play to n. Inner sums:

  | | (4) = T_ev | the round split at age 1/2 (T_ev) | instant reading, ratio to (4) |
  |---|---|---|---|
  | play 1 | 145/136 | 693/680 | 0.886 |
  | play 2 | 321/260 | 5393/4420 | 0.967 |

  The split columns are exact (γ^(1/2) = 1/2, [1/2] = 2/3); the instant column is floating point.
  The ratios differ between the plays, so T_inst − T_(4) is not a constant. During a round of
  fixed duration the capability rises (C at age u is γ^(−u)·C(s) in play 1), which (4) does not
  see.
- **(S8)** [by hand]. *The two readings differ for two reasons, and for memoryless waits only
  the second remains.* (i) Under a fixed wait the values at an instant state depend on its age.
  (ii) The instant states sit after the event's actions (Section 6.4), the start state before
  them. Under an exponential clock the law of the rest of a wait does not depend on its age, so
  T_inst is T_ev read with P at the state after the actions; where the actions do not change P
  (events of chance only, say) T_inst = T_ev. Decision 2's integral was written for clock
  models, where (i) does not show. The example of (S7) shows (i) alone.
- **Pairs and paths.** T_ev is a function of the event pairs (P(s_k), d_k) with d_k ∈ K: (T1-w)
  and (T0-w) carry over; with real durations add the merge
  Φ(a ++ (x, d + d′) :: b) = Φ(a ++ (x, d) :: (x, d′) :: b), which on the Tick domain was needed
  only for waits in ℕ. The tick sequence does not exist with real durations, so (T2-w) to (T7-w)
  are read on the path u ↦ P(x_u): monotone and continuous in the path, a common value on a
  common time interval replaced, a stretch prepended, power moved earlier, the path shifted
  [proposed; open]. (T8-w) and (L5-w) read "one-shot" as "every play from the state has one
  event" [proposed].
- **L** = −ld E(inner)^ρ, with the inner sum or integral of the reading T takes; duration enters L
  only through T (ruling 75 (f)).
- The terminal state counts one unit of time, as in the Tick files (the Tick note, Section 8.4,
  item 7); with the rest of time, T_ev on the Round domain would not be (4) up to a constant.
  Choice to revisit.

### 6.4 The candidate axiom of time refinement

- **Insertion** of a copy of duration 0: (M9) and (M10) carry over [by hand].
- **Splitting** a fixed wait at any age is an operation of the domain (Section 4). Under T_ev,
  (M11) now holds inside the domain: with the strict part of (C3-t) the split raises C at the new
  state and changes T, as (S7) shows on the Round domain. Under T_inst the split is invariant by
  construction: the new start state is the instant state of the same age, and the path of P is
  unchanged [by hand; the Tick note, Section 8.3, item 5, evaluates one case].
- **Where the instant state sits.** The core puts the wait on the waypoint move, after the
  event's sub-moves (`TimeInState`, `sub`) [read off], so in a single member the instant state is
  the pre-event state of the waypoint move, after the actions, with the age a; on the timed part
  C there is χ_h(d − a)·E C(landing). `parA` instead keeps a pending component's draw without its
  actions, which are taken when its draw wins the race [read off: `ParPhase`], so in a product the
  instant states of a pending component are "drawn, not acted".
- **(S9)** [by hand]. *WC at the landings gives WC at the instant states of a single member*:
  after the actions the law of the landing is fixed, and the goal of any landing of positive
  probability has positive capability there. At the pending states of `parA` WC can fail
  (`TickExample.PendingExample` [evaluated in Lean]); under the paper's formulas P = −∞ there,
  on an interval of positive length, and T_inst = −∞ on the plays through it. T_ev of a product
  reads P at its pending start states too. So T on products needs WC at the pending states, or
  `parA` taking a pending component's actions at its draw [open].
- On untimed members the instant reading needs the law of a wait given its age (Section 3.3), or
  the measurable layer; for clocks it is the per-event reading (S8).

### 6.5 Weak coverage and goal persistence (ruling 59)

- WC carries over word for word: `WeakCoverage` reads the weight 1 and the continuation 0 and no
  law of waiting [read off]. So does GP: `Persistent` and `EventPersistent` are on
  `EventGameForm S X K D` [read off].
- (M5) (WC keeps the paper's metrics finite) and (M16) carry over [by hand]. (M14) as corrected in
  the Tick note (WC at `parFreshStart` under GP) carries over if every play of both components ends
  with a waypoint move (`parA_weak_of_persistent_of_waypointEnd'`). (M15), (PE1): under the same
  condition, for persistent goals in the humans' goal sets, C^{g¹×g²} = E e^(−ω max(τ₁, τ₂)) ≥
  E e^(−ω(τ₁ + τ₂)) = C^{g¹}·C^{g²} on the timed part, with real hitting times and a multiplicative
  factor (S3) (`parA_pair_ge_of_carrier'`; false without the condition, `not_parAPairGe'`).

---

## 7. Which statements of the Tick files carry over (point 6)

Classes: **U**, unchanged; **U-t**, unchanged on the timed part, with times and durations in K in
place of ℤ; **D01**, needs durations 0 or 1 (or integer times) and keeps it as a hypothesis, or
is replaced by the named generalisation; **F**, fails. Rows refer to the notes below the table.

| # | Statements | File | Class |
|---|---|---|---|
| 1 | `StartStates`, `EventPersistent`, `Persistent.mem_of_history`, `.eventPersistent` | Dom | U |
| 2 | `IsTick` clauses but `time`, `unit`, `events` | Dom | U |
| 3 | `IsTick` clauses `time`, `events`; `IsTick.timeInState` | Dom | U-t |
| 4 | `IsTick` clause `unit`; `IsTick.hold_mem` | Dom | D01 |
| 5 | `Coverage`, `WeakCoverage`, `GoalsPersistent`, `RoundClauses` | Dom | U |
| 6 | `TickAdm`, `InTickDomain` | Dom | U |
| 7 | `WaitLaw.fixed_inj`, `IsRound.startStates`, `.coverage'`, `.roundClauses` | Dom | U |
| 7a | `Coverage.weak` | Dom | U |
| 8 | `IsRound.toTick`, `IsRound.tickAdm` | Dom | D01 |
| 9 | `isRound_iff_tick` | Dom | D01 |
| 10 | `IsTick.addGoal`, `HumanModel.cap_addGoal_some` | Dom | U |
| 10a | `WeakCoverage.addGoal`, `GoalsPersistent.addGoal` | Dom | U |
| 11 | `gacBelow_*`, `gac_*`, `cap_listed`, `IsTick.cap_nonneg`, `.paper_pos` | Dom | U |
| 12 | `TickModel`, `durZ`, `time`, `eventTime`, `WF`, `toGame`, `toWorld` | Mod | D01 |
| 12a | `toWorld_isTick`, `toGame_hold_waypoint`, `toGame_hold_sub` | Mod | D01 |
| 13 | `ofRound`, `ofRound_toGame`, `ofRound_wf` | Mod | D01 |
| 14 | `addHuman`, `addHuman_weak` | Mod | U |
| 15 | `delay`, `delayPolicy`, `delay_wf`, `delay_weak`, `delay_cap` | Mod | D01 |
| 16 | `refined`, `insertCopy`, `insertPolicy`, `insertCopy_target`, `_wf`, `_weak` | Mod | U |
| 16a | `insertCopy_cap` | Mod | U |
| 17 | `isStart`, `isFresh`, `parStart`, `parFreshStart`, `parA_startStates` | Prod | U |
| 17a | `FinDist.not_charges_zero`, `FinDist.race_charges`, `parPre_charges` | Prod | U |
| 18 | `parTime_cast`, `parEventTime_cast`, `WorldModel.parZ`; `parEventTime` | Prod | D01; U-t |
| 19 | `parA_eventPersistent`, `parA_static_cap` | Prod | U-t |
| 20 | `parA_isTick`, `parA_weak_of_persistent` | Prod | U-t |
| 21 | `parA_decided_cap` | Prod | D01 |
| 22 | `parA_pair_ge` | Prod | D01 |
| 23 | `syncProd_isTick` | Prod | U |
| 24 | `TickSit`, `hitTime`, `hitTimeLaw`, `EventDuration`, `AttainedNow` | Read | U-t |
| 24a | `TickSit.Adm`, `TickSit.par` | Read | U-t |
| 25 | `AxiomC2aTick`, `AxiomC3Tick` | Read | U |
| 26 | `AxiomC1cTick`, `AxiomC3t`, `TickGACStep`, `AxiomC4aTick`, `AxiomC4t` | Read | U-t |
| 26a | `AxiomC5aTick` | Read | U-t |
| 27 | `FindingC3StatesC1c` (M2), `FindingC4aC3t` (M3) | Read | U-t |
| 28 | `TickGACForm`, `TickFirstTheoremGAC` (M4) | Read | D01 |
| 29 | level I and P readings, `ScaledRealised`, the sum forms, (M7), (M8) | Read | U |
| 30 | `DecidedPair`, `AxiomI7Z`, `AxiomP8Z`, `TickZ2`, `TickP8Z` | Read | D01 |
| 31 | `tickPairs`, `ticks`, `tickSeq`, `TickTPAtW`, `TickTPAt` | Read | D01 |
| 31a | `AxiomT1w`, `AxiomT0w` | Read | D01 |
| 32 | `AxiomT2w` to `AxiomT7w` | Read | D01 |
| 33 | `OneUnitAt`, `AxiomT8w`, `AxiomL5w`; `parHist₁`, `parHist₂` | Read | D01; U |
| 34 | `TickModel.insertHumanPolicy`, `AxiomR0` | Read | U |
| 35 | `FindingSplitConflict` (M11) | Read | U |
| 36 | `Commute`, `WCPair`, `PendingExample`, `PersistExample` | Ex | U |
| 37 | `Levels` | Ex | D01 |

Files: Dom, `Trial/Power/TickDomain.lean`; Mod, `TickModel.lean`; Prod,
`Trial/Parallel/TickProduct.lean`; Read, `TickReadings.lean`; Ex, `TickExamples.lean`.
Every row is [by hand] unless a mark says otherwise.

Notes.

- **1, 5, 17, 17a.** On `EventGameForm S X K D` or on the record, with no time; generic in `D` where
  stated so [read off]. `parA_startStates` holds for every pair of forms [proved in Lean].
- **2–4.** Row 2 is `IsSemiMarkov`; row 3 is `Timed` (`IsTick.timeInState` becomes
  `Timed.time`); row 4 is "durations 0 or 1": `hold_mem` (every waypoint law is `fixed 0` or
  `fixed 1`) fails on the SemiMarkov domain (a member with `fixed (1/2)`), and is a lemma of
  `IsTick`.
- **6.** As `SemiMarkovAdm`, `InSemiMarkovDomain`, with no time witnesses.
- **7a.** Coverage gives WC for every robot policy, on every domain.
- **8, 9.** True under their hypotheses. `IsRound.toTick` needs a horizon and does not extend to
  all members (S1): F for the extension, U for the statement. The SemiMarkov forms are
  `IsRound.toSemiMarkov`, `IsRound.semiMarkovAdm` and `isRound_iff_semiMarkov` (Section 5.2).
- **10, 10a, 11.** The proofs read `gameWF`, `dataWF`, `relevant_eq` and the goal lists only
  [read off for `IsTick.cap_nonneg` and `WeakCoverage.paper_pos`]; restated with `IsSemiMarkov`.
- **12, 12a, 13.** The type with `dur : St → Bool`, `clock : St → ℤ`; `ofRound` takes a horizon. The
  SemiMarkov type has a law per round (Section 8.2); its `ofRound` needs no horizon.
- **14, 16, 16a.** Carry over on `SemiMarkovModel`; the insertion has duration 0, which is in the
  domain.
- **15.** `d : Bool` becomes a law `l`; `delay_cap` becomes C(s₀) = δ(l)·C(s).
- **18.** Casts of integer times; `WorldModel.par` with times in K is already the product of
  `Trial/Parallel/Product.lean`, and `parEventTime` takes times in K [read off].
- **19, 20.** `parA_isTick`'s conclusion becomes `IsSemiMarkov` with `Timed` of the product; its
  `unit` part is D01. `parA_static_cap` holds for every weight, since a static component cuts no
  event, for goals of component 1 in the human's goal set (`parA_static_cap_of_carrier'`).
- **21.** Asks component 1's next event to have duration 1; with any duration d > 0 the
  statement holds, since component 2's event of duration 0 cuts nothing, for goals in the goal sets
  and if every play of both components ends with a waypoint move (`parA_decided_cap_of_carrier'`).
- **22.** With real durations events are cut (S3): the weight needs χ multiplicative on the
  durations that are not negative and χ(d) ∈ [0, 1]; with it the statement holds under the two
  conditions of 21 (`parA_pair_ge_of_carrier'`).
- **23.** Without a time clause the first component's clock is not needed [by hand].
- **24, 24a.** `TickSit` splits into `SemiMarkovSit` (no time) and `TimedSit` (`t τ : X → K`).
  `Adm` carries over; `par` keeps the gap of Section 10, item 1.
- **25, 29.** Read no time.
- **26, 26a, 27.** With `d : K`; (M2) uses an event of duration 0 into the goal, (M3) the
  durations 0 and 1, which the timed part has.
- **28.** `a ^ k.toNat` needs integer times; the SemiMarkov form has `Real.rpow` (S4).
- **30.** `DecidedPair` asks duration 1 of component 1: with d > 0 instead (row 21) the readings
  carry over; `TickZ2`'s proof gets the continuous-time step 2 (Section 6.2).
- **31, 31a, 32.** Integer durations (`toNat`) and the tick sequence. Replaced by event pairs in
  K with the merge (Section 6.3); (T2-w) to (T7-w) on paths of P [open].
- **33.** "One unit of time" is integer time; read as "one event" (Section 6.3). `parHist₁`,
  `parHist₂` are U.
- **34.** On `SemiMarkovModel.insertCopy`; extended by the split (Section 6.4).
- **35.** An algebraic lemma, U; its reading (a split raises C inside a wait) now applies inside
  the domain, to the per-event reading (Section 6.4).
- **36.** Members of the SemiMarkov domain (Tick ⊂ SemiMarkov); the evaluated numbers stand.
- **37.** Evaluates the tick reading; under the instant reading the values change (S7).

The rows marked D01 are stated with integer times and durations, and are re-read or replaced on the
SemiMarkov domain. False as stated already on the Tick domain are the statements of rows 19 to 22
but `parA_eventPersistent` (`not_parAIsTick`, `not_parAWeakOfPersistent`, `not_parAStaticCap`,
`not_parADecidedCap`, `not_parAPairGe`) and, of row 29, the claims `FindingI6nI2aTick` and
`FindingI6aPowerWC` (`not_FindingI6nI2aTick`, `not_findingI6aPowerWC`); Section 11.6 and the Tick
note, Section 8.5, have the corrections.

What fails once the hypothesis is dropped, with the example [by hand]:

- `IsTick.hold_mem` (row 4): a timed member with one event of duration 1/2 (`fixed (1/2)`).
- The extension of `IsRound.toTick` and `TickModel.ofRound` (rows 8, 13) to all members: (S1).
- The Tick note's (M19) (waits in ℕ and in {0, 1} agree up to intermediate states) does not
  extend to real durations: a wait of
  1/2 is no sum of waits 0 and 1.
- The Tick note's remark that (T1-w) and (T0-w) make T a function of the tick sequence: with real
  durations there is none, and the merge of Section 6.3 is needed.
- (M6), the state-wise gap γ_h: a start state whose next event is an exponential clock (S6).
- (M8), the log-periodic family left by (I6d): sure delays of every duration leave powers (S5).

---

## 8. The trial files of phase 2 (point 7)

The binders `{S : GameSig} {Γ X K : Type}` are implicit throughout; `D = WaitLaw K` unless said
otherwise (option 2c). Status: P, S, E, V as in the status marks.

### 8.1 `Trial/Power/SemiMarkovDomain.lean`

| Declaration | Signature (abridged) | |
|---|---|---|
| `IsSemiMarkov` | `[Semiring K] [PartialOrder K] (W : WorldModel S X K) H r humans start` | def |
| `EventGameForm.SemiMarkovForm` | `[NoWait D] [WaitWF D] (G : EventGameForm S X K D) start` | def |
| `IsSemiMarkov.form` | `IsSemiMarkov … start → W.toEventGameForm.SemiMarkovForm start` | P |
| `EventGameForm.Timed` | `[Ring K] [PartialOrder K] (G) (fixed : K → D) (t τ : X → K)` | def |
| `Timed.time_le` | `G.Timed fixed t τ → G.IsMove m → G.wp m.e m.y = true → t m.src ≤ t m.dst` | P |
| `SemiMarkovAdm` | `W H π : Prop := ∃ r humans start, IsSemiMarkov … ∧ WeakCoverage …` | def |
| `InSemiMarkovDomain` | `W : Prop` | def |
| `semiMarkovDomain` | `GenDomain K`: `π.IsPolicy ∧ SemiMarkovAdm W H π` | def |
| `IsTick.toSemiMarkov`, `IsTick.timed`, `TickAdm.toSemiMarkov` | Section 5.1 | P |
| `isTick_iff_semiMarkov` | Section 5.1 | P |
| `IsRound.toSemiMarkov`, `IsRound.semiMarkovAdm` | Section 5.2 | P |
| `isRound_iff_semiMarkov` | Section 5.2 | P |
| `EventGameForm.UnitTime` | `(G) (t : X → ℤ)`: +1 on waypoint moves, kept on sub-moves | def |
| `HasHorizon.unitTime` | `G.HasHorizon stage T → G.UnitTime fun x => -(T x : ℤ)` | P |
| `IsRound.toTick'` | `IsRound W H r humans stage → G.UnitTime t → IsTick … t (t + 1)` | P |
| `IsSemiMarkov.addGoal` | as `IsTick.addGoal` | P |
| `IsSemiMarkov.cap_nonneg` | as `IsTick.cap_nonneg` | P |
| `WeakCoverage.paper_pos'` | as `WeakCoverage.paper_pos`, with `IsSemiMarkov` | P |

`WeakCoverage.addGoal` and `GoalsPersistent.addGoal` are reused as they are.

### 8.2 `Trial/Power/SemiMarkovModel.lean`

`SemiMarkovModel n St Ar Ah Γ K extends RoundModel n St Ar Ah Γ K` with
`wait : St → Ar → List Ah → St → WaitLaw K`, the law of the wait of the round from a state under
a joint action to a landing [proposed]; `toGame` puts `wait` on the chance landing and no wait on
sub-moves. The timed variant asks `dur clock : St → K` with `0 ≤ dur s`,
`clock s′ = clock s + dur s` for every landing s′ and `wait = fixed (dur s)`: the duration is
fixed at the start, as `EventTimes` asks.

| Declaration | Signature (abridged) | |
|---|---|---|
| `SemiMarkovModel`, `WF`, `toGame`, `toWorld`, `toHumanModel` | as `TickModel`'s | def |
| `toGame_hold_waypoint`, `toGame_hold_sub` | the laws of the moves | P |
| `toWorld_isSemiMarkov` | `M.WF → IsSemiMarkov M.toWorld M.toHumanModel .robot _ _` | S |
| `HasClock` | `(M) (dur clock : St → K) : Prop` | def |
| `toWorld_timed` | `M.HasClock dur clock → M.toWorld.Timed WaitLaw.fixed _ _` | S |
| `ofRound`, `ofRound_toGame` | `wait = fixed 1`; the same `toGame` as `RoundModel`'s | P |
| `ofTick`, `ofTick_toGame` | `TickModel → SemiMarkovModel`, `wait = fixed (durZ s)` | P |
| `addHuman`, `addHuman_weak` | as `TickModel`'s | def, S |
| `delay` | `(M) (s₀ : St) (ar : Ar) (ah : Ah) (l : WaitLaw K)` | def |
| `delay_wf`, `delay_weak` | as `TickModel`'s | P, S |
| `delay_cap` | `(δ : WaitLaw K → K) …: cap at s₀ = δ l * cap at s` | S |
| `insertCopy`, `insertCopy_wf`, `_weak`, `_cap` | as `TickModel`'s | def, P, S, S |
| `splitWait` | `(M) (A : St → Bool) (a : K)`, on a timed model, 0 < a < dur | def |
| `splitWait_wf`, `splitWait_weak` | the split stays in the domain; (S9) | P, S |

### 8.3 `Trial/Parallel/SemiMarkovProduct.lean`

Hypotheses as `parA_isTick` (matching, `ParMatched`, robots and counted humans matched), with
`IsSemiMarkov` and `Timed` of both components in place of `IsTick`; `[LinearOrder K]`. The rows
`parA_isSemiMarkov`, `parA_weak_of_persistent'`, `parA_static_cap'`, `parA_decided_cap'` and
`parA_pair_ge'` are false as stated (Section 11.6).

| Declaration | Conclusion | |
|---|---|---|
| `parA_isSemiMarkov` | `IsSemiMarkov (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) _ r₁ humans₁ parStart` | S |
| `parA_timed` | `(W₁.par …).Timed WaitLaw.fixed (parTime t₁ t₂) (parEventTime t₁ τ₁ t₂ τ₂)` | S |
| `parA_weak_of_persistent'` | WC at `parFreshStart`, under GP | S |
| `parA_static_cap'` | as `parA_static_cap`, every weight | S |
| `parA_decided_cap'` | as `parA_decided_cap`, component 1's duration `d > 0` | S |
| `parA_pair_ge'` | as `parA_pair_ge`, `δ = WaitLaw.discount ω χ`, χ multiplicative, in [0, 1] | S |
| `syncProd_isSemiMarkov` | as `syncProd_isTick` | S |
| `parC_isSemiMarkov` | clocks and instants, untimed | V |

### 8.4 `Trial/Power/SemiMarkovReadings.lean`

- `SemiMarkovSit K`: the fields of `TickSit` without `t`, `τ`, and a field `wc : X → Bool`, the
  states where WC is asked (`start` for a member, `parFreshStart` for a product; Section 10,
  item 1) [proposed]. `TimedSit K extends SemiMarkovSit K` with `t τ : X → K` and `Timed` in its
  `Adm`.
- `hitTime … : Option K`, `hitTimeLaw : FinDist K (Option K)`, `EventDuration (x) (d : K)`,
  `AttainedNow`, `capv`, `ipv`, `ppv`, `tpv`, `lpv`, `IsPlay`, `par` (defs).
- Level C: `AxiomC2aSM`, `AxiomC3SM` (on `SemiMarkovSit`); `AxiomC1cSM`, `AxiomC3tSM`,
  `SMGACStep (C) (d : K)`, `AxiomC4aSM`, `AxiomC4tSM`, `AxiomC5aSM` (on `TimedSit`);
  `SMGACForm (C : GACObject ℝ)` with `Real.rpow`; `FindingC3StatesC1cSM`, `FindingC4aC3tSM`
  (S); `SMFirstTheoremGAC : Prop` (the claim (S4)); `AxiomC1cLaplace` (V).
- Levels I and P: the Tick readings on `SemiMarkovSit` (`SMIPAt`, `AxiomI1aSM` to `AxiomI6nSM`,
  `ScaledRealisedSM`, `SMIPSumForm`, `FindingI6nI2aSM`, `FindingI6aPowerSM`, `SMPPAt`,
  `AxiomP5aSM`, `SMPPSumForm`, `FindingP5aExpSM`); `AxiomI6dSM` with `WaitsThen` and any d ≥ 0;
  `FindingI6dPowerSM : Prop` (the claim (S5)).
- Products: `DecidedPairSM (σ₁ σ₂ : TimedSit K) x₁ r (d : K)` with `0 < d`; `AxiomI7ZSM`,
  `AxiomP8ZSM`; `SMZ2`, `SMP8Z : Prop`.
- Levels T and L: `eventPairs (v t : X → K) : List X → List (K × K)` (the terminal state counts
  one unit); `SMTPAtW`; `AxiomT1wSM`, `AxiomT0wSM`, `AxiomTMergeSM`; `AxiomR0SM`, (R0) for the
  insertion and the split at levels C, I, P, L and, under the instant reading, T (T of the image
  of a play equals T of the play); `FindingSplitConflictSM` (P, as (M11)). The readings (T2) to
  (T8) and (L5) on paths of P are not stated in phase 2 [open].

### 8.5 `Trial/Power/SemiMarkovExamples.lean` (proposed namespace `SemiMarkovExample`)

- `Ungraded` (S1): `isRound` (E or P), `no_time : ¬ ∃ t : X → K, TimeInState WaitLaw.fixed t`
  (P, by `WaitLaw.fixed_inj`), `isSemiMarkov` (P).
- `Clock`: a member with one exponential clock (`WaitPiece.clock`): `isSemiMarkov` (E or P),
  `not_timed : ¬ ∃ t τ, Timed WaitLaw.fixed t τ` (P: a clock is not a fixed piece).
- `SplitRound` (S7): the two plays and the split at age 1/2 over ℚ with γ = 1/4 and the factor
  table χ(1/2) = 1/2, χ(1) = 1/4; the inner sums 145/136, 693/680, 321/260 and 5393/4420 (E).

What stays `sorry`: the rows marked S; the claims stated as `Prop` (`SMFirstTheoremGAC`,
`FindingI6dPowerSM`, `SMZ2`, `SMP8Z`) are definitions and need no proof.

---

## 9. Open points

### 9.1 Questions for the user

- **Q1. The chain of domains.** Ruling 83 (b) says Round ⊂ Tick is to be proved in general, but a
  member of the Round domain in which a state is reached after one and after two rounds has no
  integer time (S1). Read the chain as (a) Round ⊂ SemiMarkov for every member and Round ⊂ Tick
  for the members with a time function [recommended]; (b) Round ⊂ Tick after putting the round
  count into the state (which ruling 81 set aside); or (c) widen the Tick domain so that it needs
  no time function.
- **Q2. The reading of T.** On the Round domain the instant reading of ruling 62 differs from the
  paper's (4) by more than a constant, and (4) changes when a round is split at half its duration
  (S7). Which should T be on the SemiMarkov domain: (a) the instant reading, with (4) kept as the
  Round domain's own reading (ruling 82 (c): results that differ are stated on both domains)
  [recommended]; (b) the per-event reading, which is (4) on the Round domain but not invariant
  under splitting; or (c) both, as separate objects?
- **Q3. Weights.** Should the SemiMarkov domain ask (a) unweighted players, as the Tick domain
  [recommended for phase 2]; or (b) positive weights, the unweighted readings taking unit weights
  as a hypothesis (ruling 58: weights serve "what we ultimately want")?
- **Q4. The laws in phase 2.** Is it enough for phase 2 that (a) the predicate and the readings
  use the finite family (fixed real durations, exponential and cut clocks, their sequences and
  mixtures) and only the form clauses take any type of law [recommended]; or should (b) the
  record and the objects be made generic in the type of laws now?

### 9.2 Choices to revisit (made by this note; easy to reverse)

1. The time is a hypothesis, `Timed`, not a clause (1b).
2. `sub` and not `InstantSubmoves`.
3. The terminal state counts one unit of time.
4. The instant state of an event sits after its actions, where the core puts the wait; `parA`'s
   pending states are "drawn, not acted" (Section 6.4).
5. `SemiMarkovModel` puts one law on the chance landing of each round; the timed variant fixes the
   duration at the start of the round.
6. WC on products asked at `parFreshStart` (`wc`), and along plays for T and L.

---

## 10. Findings

1. **In the Tick files: `TickSit.par` asks WC where the closure gives none.** `TickSit.par` sets
   `start := parStart`, so `(σ₁.par σ₂ μ κ).Adm` asks WC at every product state with the phase
   `fresh`, `pend₁` or `pend₂`, reachable or not, also at pairs where a component is inside an
   event [read off]. The stated closure gives WC at `parFreshStart` only
   (`parA_weak_of_persistent`), and `PendingExample` shows it failing at a reachable pending start
   state [evaluated in Lean]. So `AxiomI7Z`, `AxiomP8Z`, `AxiomT8w` and `AxiomL5w` quantify over
   fewer products than (M13) uses ("the products Z_p stay in the domain under WC"). For components
   whose start states have a single draw (members of the Round domain and `TickModel`s), the
   pending states of Z_p have the capabilities of their start states and WC holds there [by hand];
   in general it is open. Levels I and P need WC only at the fresh pair; T and L read P at the
   pending states of plays, and need it there. Proposed: the field `wc`, with `parFreshStart` for
   products, and WC along the plays that T and L read (Sections 8.4 and 9.2, item 6).
2. **Round ⊂ Tick fails for some members** (S1), against the wording of ruling 83 (b) (Q1).
3. **The brief lists `EventTimes` among the core's declarations**; it is in
   `Trial/Parallel/Product.lean` [read off].
4. **(4) is not invariant under splitting a round**, and the instant reading is not (4) on the
   Round domain (S7, Q2).
5. **Under the instant reading WC must hold at instant states** (S9); `parA`'s pending states can
   violate it.

Lines for `DECISIONS.md` (for the main session): none until Q1 to Q4 are answered. If Q1 is
answered (a), ruling 83 (b)'s parenthesis would read: "the first inclusion holds for the members
with a time function; every member of the Round domain is in the SemiMarkov domain (ruling 81)".

---

## 11. Answers of 14 December 2026 (rulings 84 and 85)

Added on 14 December 2026, before the trial files of phase 2 (plan rule 35). The user answered
Q1 by ruling 84 ("Also prove the copying now"), Q2 by ruling 85 (c) (option (c), both readings),
Q3 by ruling 85 (b) (option (b), positive weights) and Q4 by ruling 85 (a) (option (b) for the
record, the finite family for the objects). This section says what changes in Sections 2.3, 3.2,
5, 6.3 and 8; where it differs from them, it prevails. Sections 1 to 10 keep their phase-1 text.

### 11.1 Section 2.3: positive weights (w2)

- `IsSemiMarkov` has the clause `posWeights : H.PosWeights` in place of `unitWeights`
  (ruling 58: a counted player may stand for several humans). The Round and Tick domains keep
  `unitWeights`.
- `IsTick.toSemiMarkov` and `IsRound.toSemiMarkov` need `0 < 1` in the scalars
  (`[ZeroLEOneClass K] [NeZero (1 : K)]`): unit weights are positive weights.
  `isTick_iff_semiMarkov` and `isRound_iff_semiMarkov` gain the conjunct `H.UnitWeights`.
- Statements that are unweighted, as in the paper, take `H.UnitWeights` as a hypothesis. On the
  situations of Section 8.4 the levels C and I read no weight; the readings carried over from the
  Tick files at the levels P, T and L (the paper's unweighted readings) ask `σ.H.UnitWeights` in
  their realisation predicates and in the axioms on situations. The weighted readings stay those
  of `Trial/Power/Axioms/Weighted.lean`, which can be read on `semiMarkovDomain` with
  `PosWeights`.

### 11.2 Section 3.2: the record generic in the type of laws (2a)

- `WorldModel S X K D` with the default `D := WaitLaw K` (`Trial/Models/World.lean`);
  `WorldModel.WF` asks `[WaitWF D]`; `WorldModel.meanDuration` reads `WaitLaw.mean` and stays at
  the default.
- The functions of `HumanModel` take `EventGameForm S X K D` (`SafeAgents/Models/Humans.lean`):
  `WF`, `aimed`, `plain`, the two policy lemmas, `eventLaw`, `EventStart`, `othersLaw`,
  `OthersIgnoreAim`, `OthersAsJoint`, `UncorrelatedAtDraws`, `PaperSetting`, `capability` and
  `cap`; `TrajectoryGoals` and `GoalSet.trajectory` take `WorldModel S X K D`.
- What must follow, as far as the SemiMarkov files need it: the predicates of the Tick files that
  read no law (`WeakCoverage`, `GoalsPersistent`, `Coverage.weak`, `HumanModel.cap_addGoal_some`,
  `HumanModel.cap_listed`, `WeakCoverage.addGoal`, `GoalsPersistent.addGoal`) and
  `HumanModel.addGoal_wf` become generic in `D`.
- `IsSemiMarkov` is stated for every `D` with `[NoWait D] [WaitWF D]`, with `sub` reading
  `hold m = NoWait.noWait`; `SemiMarkovForm` is its part on the form, `Timed` takes
  `fixed : K → D`.
- At `WaitLaw K` stay: the objects of part (e), `RuleFamily`, `GenDomain` (so
  `semiMarkovDomain : GenDomain K` is the domain at the finite family), the situations and
  readings of Section 8.4, `SemiMarkovModel` (its laws are in the finite family), `IsTick`,
  `IsRound`. No statement changes its meaning at the default.

### 11.3 Section 5: the inclusions and the copying by round count (ruling 84)

- (a) `IsRound.toSemiMarkov` and `isRound_iff_semiMarkov` for every member (Section 5.2, with
  11.1); (b) `IsRound.toTick'` for the members with a time function (Section 5.3), with
  `HasHorizon.unitTime` for the old route.
- (c) **The copying by round count** (new file `Trial/Power/RoundCopy.lean`). The copy of a form
  has the states `X × ℕ`: a state and the number of rounds so far. Its draws, menus, information,
  laws of waiting and rank are those of the state; a move that ends an event raises the count by
  1, a sub-move keeps it (`EventGameForm.roundCopy`, `WorldModel.roundCopy`). The record's goals
  read the state (`GoalSet.comap`, `HumanModel.roundCopy`); its joint policies read information
  states, which the copy keeps. On a member of the Round domain the count is the round count and
  the copy is in the Tick domain with the time `t (x, n) = n` and the event time `n + 1`
  (`IsRound.roundCopy_isTick`), whether or not the member has a time function: the copy of (S1)
  is in the Tick domain.
- **The metrics are unchanged** (proved in `Trial/Power/RoundCopy.lean`). The copy is an exact
  lumping along `Prod.fst`: the law of a move at `(x, n)` is the law at `x` with the counts
  attached (`roundCopy_moveLaw`), so every linear metric with data read through the projection of
  the moves has at `(x, n)` its value at `x` (`roundCopy_linValue`, by the core's
  `linSolve_lump_toKern`). Proved for every weight and every count `n`: GAC (`roundCopy_gac`),
  the capability of a waypoint sequence (`roundCopy_seqCap`), the record's capabilities of both
  kinds of goals (`HumanModel.roundCopy_cap`), the image of the path law (`roundCopy_pathLaw`),
  and the concrete forms of Section 11.4 (`SMConcrete.smC_roundCopy`, `smIP_roundCopy`,
  `smPP_roundCopy`, `smTPEv_roundCopy`, `smTPInst_roundCopy`, `smLP_roundCopy`): T along a
  history of the copy equals T along its image under `Move.fst`; L, which reads the path law, is
  unchanged since the path law of the copy has the path law of the state as its image. The
  hypothesis is `SMConcrete.CopyOK`: the rank law, and policies of the listed goals' aims on the
  menus (not derived from the well-formedness of the record); the counted humans at `(x, n)` are
  those at `x`.
- **The abstract objects.** For an object of part (e) invariance under the copying is not a
  theorem: an object is any function on models. It is the named candidate axiom
  `AxiomRoundCopy` (the conjunction of `AxiomRoundCopyC`, `…I`, `…P`, `…T`, `…L`: on the members
  of the Round domain with a robot policy, `RoundMember`, the values at `(x, n)` are those at `x`,
  T along the image of the history; a definition, not an axiom of Lean). Proved: the copy of a
  member with a robot policy is an admissible situation of the Tick domain (`RoundCopy.sit`,
  `RoundCopy.sit_adm`, without the candidate axiom), and under it its values are the member's
  (`RoundCopy.reaches`); so every statement on the Tick domain about the values at admissible
  situations reaches every member of the Round domain.

### 11.4 Section 6.3: both readings of T (ruling 85 (c))

- The per-event reading T_ev and the instant reading T_inst are both candidates; every axiom of
  the levels T and L says for which it is stated, by the suffix `Ev` or `Inst` of its name (ruling
  46). Q2's recommendation (a) is withdrawn.
- **Per event**: T_ev is a function of the event pairs (value of P, duration); `AxiomT1wEv`,
  `AxiomT0wEv`, `AxiomTMergeEv` (the merge of Section 6.3) and (T8) as `AxiomT8wEv`; (M11) as
  `FindingSplitConflictSM` (with the strict part of (C3-t) the split of a wait raises the capability
  inside it; that T_ev then changes is [by hand]).
- **Instant**: T_inst is unchanged by splitting a wait: (R0) for the split at level T,
  `AxiomR0SplitInst`; with the insertion (`AxiomR0SM`) at the levels C, I, P and L. The readings
  (T2) to (T7) on paths of P are stated since (11.6); (T8) and (L5) stay open (Section 6.3).
- **L** reads T, so the axioms of L carry the suffix of the reading of T that they read.
- **The concrete forms** (Section 8.4, the paper's formulas on the general layer, over ℝ):
  `smIP`, `smPP`; `smTPEv`, with the durations read from the laws through a weight δ on laws:
  γ_r^(t_k − t_0)·[d_k] becomes the product of the weights of the earlier events times
  (1 − δ(ℓ_k))/(1 − γ_r), which is Section 6.3's formula where δ(fixed d) = γ_r^d and the
  paper's (4) on the Round domain; `smTPInst`, P integrated over the instants of each wait of a
  fixed duration d, read from its law, with the instant state of age u after the event's actions
  (Section 6.4), where the capability is χ_h(d − u) times the expectation over the landing of 1 in
  the goal and the capability elsewhere; `smLP`, −ld E 2^(−ρT) for either reading.

### 11.5 Section 8: the trial files

- **8.1**: `IsSemiMarkov`, `SemiMarkovForm`, `Timed`, `SemiMarkovAdm`, `InSemiMarkovDomain` are
  generic in `D` (11.2); `semiMarkovDomain` is at `WaitLaw K`; `posWeights` (11.1). Proved, as
  listed there: the inclusions, `IsRound.toTick'`, `HasHorizon.unitTime`, `IsSemiMarkov.addGoal`,
  `IsSemiMarkov.cap_nonneg`, `WeakCoverage.paper_pos'`.
- **8.2**: as listed, except: `wait` reads the round state and the landing,
  `wait : RoundState St Ar Ah → St → WaitLaw K`, which holds the state, the robot's action and
  the humans' actions of 8.2's signature; `splitWait`, `splitWait_wf` and `splitWait_weak` are
  not written (open); `toTick0` (the `TickModel` with the same rounds and every duration 0) serves
  `delay_wf` and `insertCopy_wf`. The record of `SemiMarkovModel` gives every human the weight 1,
  so its image meets `posWeights` with `0 < 1`.
- **8.3**: as listed, with `posWeights` of the product from the first component (five of the rows
  are false as stated, 11.6).
- **8.4**: WC on products is asked through the admissibility at given start states
  (`SemiMarkovSit.AdmAt`; `ParAdm` with `parFreshStart`; WC at the start states of the plays from
  the fresh pair for T and L) in place of a field `wc`, as in the fix of Section 10, item 1, in the
  Tick files (`TickSit.AdmAt`, `TickSit.ParAdm`); unit weights in the unweighted readings
  (11.1); the axioms of the levels T and L in two readings (11.4): per event `SMTPAtEv`,
  `AxiomT1wEv`, `AxiomT0wEv`, `AxiomTMergeEv`, `AxiomT8wEv`, `AxiomL5wEv`; instant
  `AxiomR0SplitInst` and `AxiomL0SplitInst`, stated on the laws of the split (`TimedSit.SplitOf`)
  since `splitWait` is not written; `AxiomR0SM` for the insertion at the levels C, I, P and L.
  The concrete forms of 11.4 are `SMConcrete.smC`, `smIP`, `aggr`, `smPP`, `evFold`, `tv`,
  `smTPEv`, `instCap`, `instP`, `expWeight`, `instTerm`, `smTPInst`, `smLP`. `AxiomC1cLaplace`
  (V) is not stated.
- **8.5**: `Ungraded` (S1) is proved a member of the Round domain by its clauses, not through the
  type, whose statement `RoundModel.toGame_isRound` was `sorry` then (proved since,
  `SafeAgents/Models/RoundImage.lean`); with `no_time` and `isSemiMarkov` (P).
- **8.5**, further: `Clock` (`isSemiMarkov`, `not_timed`) and `SplitRound` (the four sums and
  the inequality of their ratios, by `decide`) as listed.
- **New, 8.6** `Trial/Power/RoundCopy.lean` (11.3): the copying, `IsRound.roundCopy_isTick`,
  `SemiMarkovExample.Ungraded.copy_isTick`, the invariance of GAC, the capabilities and the
  concrete forms (P), `AxiomRoundCopy` (a candidate axiom, a definition), `RoundCopy.sit_adm`
  and `RoundCopy.reaches` (P).
- Section 10, item 1, is fixed in the Tick files: `TickSit.Adm` keeps its meaning; `AxiomI7Z`,
  `AxiomP8Z`, `AxiomT8w` and `AxiomL5w` ask of the product WC at `parFreshStart` (and, for T and
  L, at the start states of the plays from the fresh pair) in place of WC at every `parStart`
  state, a change of their scope to the products that (M13) uses.

### 11.6 Since (to 25 December 2026)

- *Places.* Under `SafeAgents/Models/`: `Domains/SemiMarkov.lean` (the predicate, `Timed`, the
  inclusions, `UnitTime`), `Domains/SemiMarkovModel.lean` (the type), `Domains/RoundCopy.lean` (the
  copying), `Domains/Parallel/Product.lean` (`EventTimes`, `parA`), `Domains/Parallel/Clocks.lean`
  (`parC`), `World.lean` and `Humans.lean` (the record). Under `SafeAgents/Power/Axioms/`:
  `Domains.lean` (`SemiMarkovAdm`, `semiMarkovDomain`, WC), `SemiMarkovReadings.lean` (situations
  and axioms), `RoundCopy.lean` (the capabilities of the copy, `AxiomRoundCopy`), `Parallel.lean`
  ((I7p), (I7-S), (I7-Z), (P8-Z)), `Weighted.lean`, `LevelCSelectionForms.lean`
  (`FindingI6aPowerSM`, `FindingI6dPowerSM`). The other claims, the concrete forms, the disproofs
  on `parA` and `parC` and the examples stay in `Trial/Power/` and `Trial/Parallel/`.
- *Proved as stated in Section 8*: the rows marked P but the one on the split of a wait, and of the
  rows marked S `toWorld_isSemiMarkov`, `toWorld_timed`, `addHuman_weak`, `delay_weak`,
  `delay_cap`, `insertCopy_weak`, `insertCopy_cap`, `parA_timed`, `syncProd_isSemiMarkov`,
  `FindingC3StatesC1cSM`, `FindingC4aC3tSM`. Not written: the split of a wait as an operation, and
  a statement that `parC` stays in the domain.
- *False as stated, each with a disproof and a proved correction* (ruling 112). The statements are
  now the claims `ParAIsSemiMarkov`, `ParAWeakOfPersistent'`, `ParAStaticCap'`, `ParADecidedCap'`
  and `ParAPairGe'` of `Trial/Parallel/SemiMarkovProduct.lean`:
  - `parA_isSemiMarkov` (`not_parAIsSemiMarkov`): `parA_isSemiMarkov_of_inverse` asks also
    `μ (κ j) = j` for every mover `j` of component 2;
  - `parA_weak_of_persistent'` (`not_parAWeakOfPersistent'`): a component whose play ends with a
    move inside an event blocks the product; `parA_weak_of_persistent_of_waypointEnd'` asks that
    every play of both components ends with a waypoint move;
  - `parA_static_cap'` (`not_parAStaticCap'`): `parA_static_cap_of_carrier'` asks that the goal of
    component 1 is in the human's goal set;
  - `parA_decided_cap'`, `parA_pair_ge'` (`not_parADecidedCap'`, `not_parAPairGe'`):
    `parA_decided_cap_of_carrier'` and `parA_pair_ge_of_carrier'` ask both conditions, the second
    one of both goals.
- *The claims.* `SMFirstTheoremGAC` holds emptily (`smFirstTheoremGAC`), its reading at the state
  where the event ends is proved (`smFirstTheoremGACEnd`); see (S4). `FindingI6aPowerSM` and
  `FindingI6dPowerSM` are false (`not_findingI6aPowerSM`, `not_findingI6dPowerSM`), and proved for
  an inner function strictly increasing on `[0, 1]` (`findingI6aPowerSMMono`,
  `findingI6dPowerSMMono`); see (S5). `FindingI6nI2aSM` is false (`not_FindingI6nI2aSM`), and proved
  with realised profiles that contain a capability 0 or with the power form of the capability
  (`findingI6nI2aSMZero`, `findingI6nI2aSMPow`). *Status (25 December 2026):* `FindingP5aExpSM`
  is proved (`findingP5aExpSM`, `Trial/Power/P5aExpClaims.lean`); `SMZ2` and `SMP8Z` are proved, but
  hold only emptily (`smZ2`, `smP8Z`, `Trial/Power/Z2Empty.lean`): no individual power meets their
  hypotheses.
- *The examples.* (S1) (`SemiMarkovExample.Ungraded`), the member with a clock and the four sums of
  (S7), with the inequality of their ratios, are checked in Lean; the instant column of (S7) is not.
- *The axioms of the levels T and L*: (T2) to (T7) are stated per event (`AxiomT2wEv` to
  `AxiomT7wEv`, (T4a) as `AxiomT4aEv`) and in the instant reading (`AxiomT2Inst` to `AxiomT7Inst`,
  `AxiomT4aInst`), in `SafeAgents/Power/Axioms/SMLevelsT.lean`; (T8) and (L5) per event only.
