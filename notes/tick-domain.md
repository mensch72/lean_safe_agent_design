# The Tick domain: specification of task 2.20 (draft)

Draft of 13 December 2026, written before the trial files of the task (plan rule 35). The frame is
plan task 2.20 and rulings 56 and 59 (`DECISIONS.md`; ruling 59, weak coverage and goal
persistence, was given by the user while this note was written and is entered by the main
session), with rulings 5, 30, 39, 46, 55 and decisions 2 and 16 of the plan; the Round domain
(`IsRound`, `Trial/Power/Round.lean`; the operations of `Trial/Power/Operations.lean`); the
parallel evolution `EventGameForm.parA` (task 2.19; `notes/parallel-evolution.md`, Section 10);
and `notes/model-design.md`, Sections 2, 3.3, 8.1 to 8.4 and 8.7. This note is phase 1. It puts no
Lean file into the repository; phase 2 writes the trial files after the main session has reviewed
it.

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. This
note states what holds, what fails and what is open on the Tick domain, with the example where
something fails. Each reading of a condition is a statement of its own. Where a point has a working
default, the note takes it and says so (Section 5.1); choices it had to make are in Section 5.3.

**The task in the user's words** (ruling 56): event game forms "with the world time in the state",
waits "fixed durations 0 or 1", the goal and policy data of the Round domain; "T and L must weight
by time *anyway* to fulfill the time-refinement axioms we will have"; "parA is the main form of
product we use as it is the most realistic one". Ruling 59 (a): the Tick domain does not ask
coverage but weak coverage; (b): goal persistence is a named axiom, not a clause of the domain.

**Words.** A *start state* is a state at which an event starts: every waypoint move lands at one,
no sub-move does (in the Round domain: the states of stage 0). The *duration* of an event is the
time between its start state and the landing of its waypoint move. A *tick* of a play is a unit
interval [k, k + 1) of time; the state *at the tick* is the start state that the play occupies
during it, the last start state with time k. A *copy* of a start state x is a new state with x's
time and x's goal membership. A goal is *persistent* if every move from a state in it lands in it.
A component is *decided at once* at r (as in `notes/parallel-evolution.md`): r has one event, of
duration 0, a chance move to static states, and every goal that contains r contains all states
reached from r. Weak coverage (WC): at every start state every counted human has a goal that is
reached with positive probability under the robot's policy and the believed behaviour for that
goal.

**Status marks.** [compiled in scratch]: the definition or statement was type-checked against the
library in a private scratch file on 13 December 2026, under the lock with `scripts/check.sh`;
[evaluated in scratch]: the number was computed there by `decide +kernel`; [by hand]: a proof on
paper in this note, not checked; [a sketch]: an argument whose steps are named but not all
written; [by hand, earlier]: a result proved by hand before this note, outside this repository,
restated here and not checked again; [cited]: a published theorem, not checked against its source;
[open]: neither proved nor refuted; [proposed]: a definition proposed here. In the tables of
Section 1: P, to be proved in phase 2; S, stated, may stay `sorry` (rule 37) and is attempted; E,
evaluated by the kernel; V, an optional variant.

**Labels.** The reading codes ((C1c), (I6a), (T7c), …) are those of the statements of part (e)
(plan task 2.1 (e)); each is restated in words where it is used. Readings on the Tick domain have
the suffix -t ("read in time") or -w ("weighted by time"); (T0-w) and (R0) are new. (PE1) to (PE3)
are the labels of `notes/parallel-evolution.md`: (PE1) for persistent goals the capability of the
pair is at least the product of the capabilities; (PE2) if one component is decided at once, the
capabilities multiply, provided no event of duration 0 is pending at the other; (PE3), Proposition
Z2 of ruling 56: separability and (I7-Z) give equation (2) on coverage models. (M1) to (M19) are
this note's results. (A-I) is the separable form of level I, I = F(Σ_g f(C^g)) (the first claim of
Proposition 2); (A-P) that of level P.

Contents: 1, what phase 2 delivers; 2, the domain, its inclusion of the Round domain, closure; 3,
points 3 to 8 of the task, and goal persistence; 4, what changes in part (e); 5, open points; 6,
what is not in this step; 7, findings.

---

## 1. What phase 2 delivers

Five trial files. None changes the core, `Models/Goals.lean`, `Power/Metrics.lean` or another trial
file. General declarations are in the namespace `SafeAgents`; the examples are in
`SafeAgents.TickExample`. The names are proposals, fixed in phase 2 and entered in `NAMES.md` by the
main session; the name of the domain itself is open (ruling 56: "a name to be fixed in `NAMES.md`").
The tables below are those of the specification; what was proved, what was false as specified and
where the declarations are now is in Sections 8.2, 8.3 and 8.5.

**When a test passes** (as in `notes/steerability.md`): if its statements can be written and proved
against the core as it is. A statement that needs a change of the core is a finding for the note of
Checkpoint 2.

### 1.1 `Trial/Power/TickDomain.lean`: the predicate

Imports `Trial.Parallel.Relations` (`IsRound`, `HasHorizon`, `roundTime`, `EventTimes`) and
`Trial.Parallel.Clocks` (`Persistent`).

| Proposed name | Type, in words | Mark |
|---|---|---|
| `EventGameForm.StartStates G start` | Prop: every waypoint move lands at a state with `start = true`, every sub-move at one with `start = false` | P [compiled in scratch] |
| `IsTick W H r humans start t τ` | Prop on a world model, a record of state-set goals, the robot, the counted humans, the start states, the time `t : X → ℤ` and the event time `τ : X → ℤ`: the clauses of Section 2.1 | P [compiled in scratch] |
| `Coverage H humans start` | Prop: every start state lies in a reach goal of every counted human | P [compiled in scratch] |
| `WeakCoverage W H π humans start` | Prop: at every start state every counted human has a goal whose capability with weight 1 (the reach probability) under π and the believed behaviour for it is positive | P [compiled in scratch] |
| `TickAdm W H π` | Prop: an admissible pair (model, robot policy) of the Tick domain: `IsTick` for some witnesses, and `WeakCoverage` | P [compiled in scratch] |
| `GoalsPersistent W H humans` | Prop: (GP), `Persistent` for the target of every goal of every counted human | P [compiled in scratch] |
| `IsTick.timeInState`, `IsTick.hold_mem` | the time is in the state; a waypoint move has the law `fixed 0` or `fixed 1` | P |
| `IsRound.toTick` | `IsRound` with `HasHorizon stage T` gives `IsTick` with start = stage 0, t = −T, τ = 1 − T | P [compiled in scratch, statement] |
| `Coverage.weak` | coverage gives WC for every policy of the robot | P [compiled in scratch, statement] |
| `RoundClauses W r humans stage` | Prop: the round clauses of `IsRound` (`draw_same`, the stage clauses, `wp_iff`, `stage_next`, `observed`, `hidden`) | P |
| `isRound_iff_tick` | `IsRound` with a time in the state and event times (characteristic 0) ↔ `IsTick` ∧ `Coverage` ∧ `RoundClauses` ∧ every waypoint move of duration 1 | S |
| `IsTick.addGoal`, `WeakCoverage.addGoal`, `GoalsPersistent.addGoal` | adding a reach goal (`HumanModel.addGoal`) keeps the clauses and WC, and (GP) if the new target is persistent | P |
| `WeakCoverage.paper_finite` | under WC the paper's sum Σ_g (C^g)^ζ is positive at every start state, so (2) and (3) are finite | P |

### 1.2 `Trial/Power/TickModel.lean`: the type, and the operations that change states

The general layer has no operation that adds a human, a state or a copy (the header of
`Trial/Power/Operations.lean` says why for the first). As for the Round domain, they are written on
a type: `TickModel` extends `RoundModel` by a duration and a time on the round states.

| Proposed name | Type, in words | Mark |
|---|---|---|
| `TickModel n St Ar Ah Γ K` | `RoundModel` with `dur : St → Bool` (true: duration 1) and `clock : St → ℤ` | P |
| `TickModel.toWorld`, `TickModel.toHumanModel` | the interpretation: `RoundForm.toGame` with `hold` of the chance landing `fixed (dur x)` | P |
| `TickModel.WF`, `toWorld_isTick` | the laws of the type; its image satisfies `IsTick` (statement 3 of the Round domain, for this type) | S |
| `TickModel.ofRound` | a Round-domain model with every duration 1 and the time −T | P |
| `addHuman`, `addHuman_weak` | a bystander, as `RoundModel.addHuman`; WC holds if the new human satisfies it and the old humans' believed laws keep their marginals | S |
| `delay d`, `delay_weak` | a new state in no goal, with an event of duration d ∈ {0, 1} to s₀; it keeps WC | P |
| `insertCopy A`, `insertCopy_weak` | the time refinement (R0): before each start state x with `A x`, an event of duration 0 with one outcome, to a copy of x that has x's round | P |

### 1.3 `Trial/Parallel/TickProduct.lean`: products on the Tick domain

| Proposed name | Type, in words | Mark |
|---|---|---|
| `parA_isTick` | `parA` of two members along a matching (robots and the counted humans matched, `ParMatched`) satisfies `IsTick`, with `parTime` and the winner's event time | S |
| `parA_weak_of_persistent` | under (GP) in both components, WC of both gives WC of the product | S |
| `parA_persistent` | pair goals of persistent goals are persistent in the product | S |
| `parA_static_cap` | a component without events: the capability of g¹ × g² is C^{g¹}·1(t² ∈ g²) | S |
| `parA_decided_cap` | (PE2) on the Tick domain: a component decided at once multiplies the capabilities, at states whose next event has duration 1 | S |
| `parA_pair_ge` | (PE1) on the Tick domain: for persistent goals, the capability of the pair is at least the product, with the weight γ_h^d | S |
| `syncProd_isTick` | `syncProd` of two members with the same horizon satisfies `IsTick` with the first component's clock | S |

### 1.4 `Trial/Power/TickReadings.lean`: the readings of part (e) on the Tick domain

Stated on the general objects of `Trial/Power/Objects.lean`, so that the file depends on public
files only (Section 5.1). Every item is a `def … : Prop`, or a statement that names such defs.

| Proposed name | Type, in words | Mark |
|---|---|---|
| `eventDuration`, `hitTime` | the duration of the event from a start state; the first time at which a play's start state lies in the target | P |
| `AxiomC1cTick`, `AxiomC3t`, `AxiomC4t` | the capability depends only on the law of the hitting time; (C3) with "not attained surely at the present time"; one dependence for each duration | P |
| `TickGACForm` | f(C(s)) = E a^(τ_g − t(s)), f continuous, strictly increasing, f(0) = 0, f(1) = 1, 0 < a < 1 | P |
| `FindingC3StatesC1c`, `FindingC4aC3t` | (M2), (M3) | S |
| `TickFirstTheoremGAC` | (M4): the readings of Section 3.2 give `TickGACForm` | S |
| `tickSeq` | the values of P at the ticks of a play (a list of moves) | P |
| `AxiomT0w`, `AxiomT1w` … `AxiomT8w`, `AxiomL5w` | (T0-w), (T1-w) to (T8-w), (L5-w) of Section 3.4 | P |
| `AxiomR0` | the refinement candidate: `insertCopy` leaves C, I, P, T, L unchanged | P |
| `FindingSplitConflict` | (M11), on the variant with waits in ℕ | S |
| `FindingI6nI2aTick`, `FindingI6aPowerWC`, `FindingP5aExpWC` | (M7), (M8) | S |
| `TickZ2`, `TickP8Z` | (M13): (PE3) and (P8-Z) on the Tick domain | S |

### 1.5 `Trial/Power/TickExamples.lean`

The examples of Section 3 (E), each number [evaluated in scratch]: the commutation of point 4 for
three dependences (Section 3.2); the time-weighted T and L of model E and of its commuted form E′
(Section 3.4); insertion and splitting (Section 3.5); and, as data with their capabilities, the
pair of components for which WC fails in `parA` (Section 2.6).

---

## 2. The domain

### 2.1 The clauses

| Clause | Round domain (`IsRound`) | Tick domain (`IsTick`, [proposed]) |
|---|---|---|
| laws of form and record (`gameWF`, `dataWF`), `flat`, `unitWeights`, `robot` (one robot), `relevant_eq`, `listed`, `reach` | yes | the same |
| rounds: `draw_same`, the stage clauses, `wp_iff`, `stage_next`, `observed`, `hidden` | yes | not asked (Section 2.5) |
| start states | stage 0 | a witness `start` (`StartStates`) |
| coverage (G1) at start states | yes | not asked (ruling 59 (a)) |
| weak coverage (WC) at start states | follows from coverage | asked; it reads the robot's policy |
| time | waypoint moves `fixed 1`, sub-moves `none` | `t : X → ℤ` in the state (`TimeInState`); waypoint moves of duration 0 or 1; sub-moves `none` |
| event times | `EventTimes` holds (`IsRound.eventTimes`, proved) | a witness `τ` with `EventTimes` |

The clauses are the brief's list: the time in the state, waits 0 or 1, the goal and policy data and
the believed behaviour of the Round domain, one robot, and (ruling 59) WC in place of coverage.
Since WC reads the robot's policy, the domain is one of admissible pairs (model, robot policy),
`TickAdm`. The definitions elaborate [compiled in scratch].

**The duration is fixed when the event starts.** `EventTimes` asks that the event time is a
function of the pre-event state and is kept through the sub-moves (`keep`); `parA` takes it as a
hypothesis. So the duration of a round may not depend on the actions or the outcome. A form whose
duration depends on the outcome is in the class that `TimeInState` alone allows; it is not in this
domain, and putting the outcome into an intermediate state to restore the clause changes T and L
(the intermediate state knows the outcome: the future in the state, as in Section 3.5).

### 2.2 What the time in the state gives: formula (1) in time

**(M1)** [by hand]. On the Tick domain the paper's equation (1), read with the duration d ∈ {0, 1}
of the event from s, is C(s) = 1 if s ∈ g, 0 at a terminal state outside g, and otherwise
γ_h^d·E C(s′) over the next start state s′. Equivalently C^g(s) = E γ_h^(τ_g − t(s)), with τ_g
the first time at which a start state of the play lies in g (γ_h^∞ = 0). At an event of duration
0, C(s) = Σ p·C(s′). The general layer's capability with the weight `weight (discount ω χ)`,
χ(d) = γ_h^d, is this, since the discount of `fixed 0` is 1.

### 2.3 Waits in ℕ against waits in {0, 1} (point 1)

**(M19)** [by hand]. *As classes of forms with records, the two agree up to intermediate states;
for the levels T and L they do not.* A wait of n ≥ 2 from x is replaced by n − 1 events of duration
1 through copies x⁽¹⁾, …, x⁽ⁿ⁻¹⁾ (trivial menus, deterministic), the round of x moving to the last
copy, its policies and believed laws transported. Coverage asks that every copy lies in a goal of
every counted human; the copy rule (each copy in exactly the goals of x) gives it from coverage at
x, and under WC every placement satisfies it (a copy reaches what x reaches). The law of the states
at the ticks is kept, and so are C, I, P at the states of the original model. But a copy is nearer
to every goal not yet attained: under (1), C^g(x⁽ᵏ⁾) = γ_h^(n−k)·E C(s′) > C^g(x) where E C(s′) > 0.
So P at the ticks inside the wait rises, and T and L change (example in Section 3.5). No model with
waits in {0, 1} has the tick sequence of P of a wait of n ≥ 2 with a goal not yet attained and
reachable, since the time is in the state and the state at each tick is a new one.

### 2.4 Weak coverage (ruling 59 (a))

- **(M5)** [by hand]. *WC is exactly what keeps the paper's metrics finite.* I = λ ld Σ_g C^ζ is
  −∞ iff every capability is 0, iff (with (C2a), "C = 0 iff g is not reached with positive
  probability under the robot's policy and the believed behaviour for g") no goal is reached: the
  negation of WC at the state. P = −ld Σ_h 2^(−ξ I_h) is finite iff every counted I_h is. At a
  terminal state WC is coverage (the state reaches only itself). Under coverage I ≥ 0 (Σ ≥ 1);
  under WC I takes every real value. For an I that is not of the form F(Σ f(C)) with an outer
  logarithm, finiteness does not need WC (I = k + S/(1 + S) is finite at the profile of zeros).
- WC is the domain that the appendix's function Φ has, ⋃_n [0, γ_h]ⁿ ∖ {0}ⁿ (profiles without
  the profile of zeros); on the Tick domain the entries lie in [0, 1].
- **Profiles that occur under WC** [by hand]: at start states, every finite multiset of values in
  [0, 1] with a positive entry. Positive entries come from an event of duration 0 with outcomes in
  the goals, and a dead outcome that reaches the first goal after N units of time, the
  probabilities solved for the targets; entries 0 from goals that are never reached. Under coverage
  only those with an entry 1.
- WC is asked at start states only (Section 5.1); inside an event the actions already chosen may
  make every goal unreachable, and no metric is read there.

### 2.5 The inclusion of the Round domain

- **(M17)** [by hand; statement compiled in scratch]. `IsRound W H r humans stage` with
  `HasHorizon stage T` gives `IsTick W H r humans (stage = 0) (−T) (1 − T)`: the clauses of the
  record are those of `IsRound`; `StartStates` follows from `stage_next`; the time and the event
  times are `IsRound.timeInState` and `IsRound.eventTimes` (proved in
  `Trial/Parallel/Relations.lean`), cast from ℤ; coverage gives WC (`Coverage.weak`). A member of
  the Round domain without a time in the state (a state reached by plays with different numbers of
  rounds) is not a member until the time is added to its states.
- **The part of the Tick domain without events of duration 0 is larger than the Round domain**
  [by hand]. It contains forms whose events are not synchronous rounds (the robot need not move
  first; nobody need observe the state), the products by `parA` (two moves of each mover in a joint
  event), and models with WC and without coverage. With the round clauses and coverage the equality
  holds (`isRound_iff_tick`, [proved in Lean]): given a time in the state and event times, over
  scalars of characteristic 0, `IsRound` is exactly `IsTick` ∧ `Coverage` ∧ `RoundClauses` ∧ every
  waypoint move of duration 1.
- **With the round clauses as part of the domain, `parA` leads out of it** [by hand]: a joint event
  has two moves of the robot, of each human and of chance in one round (against the stage clauses);
  the race's draw changes the phase (against `draw_same`); the phase, which holds the pending draw,
  is in nobody's information state (against `observed`, where one pair of component states is
  reached with two phases, after a joint event and after an event of one component). A product in
  rounds (at each state either one component's event of duration 0, or a joint round of both,
  ties joint by ruling 55, with no phase in the state) would stay in; it is not defined (Section 6).

### 2.6 Closure

The clauses of `IsTick` and WC are listed separately, since ruling 59 makes WC fail where the
clauses hold.

| Operation | Clauses of `IsTick` | WC | Hypotheses | Status |
|---|---|---|---|---|
| adding a reach goal | kept | kept | the new believed law legal (as `IsRound.addGoal`) | [by hand] |
| adding a human (bystander, on `TickModel`) | kept | kept if the new human satisfies it | the new laws are joint laws; the old humans' believed laws keep their marginals | [by hand] |
| a delay of duration 1 or 0 (a new state in no goal) | kept | kept: C(s₀) = γ_h^d·C(s) > 0, and with (C2a) for every C | none | [by hand]; on the Round domain it leads out (`delay_not_wf`) |
| inserting a copy of duration 0 (R0) | kept | kept | the copy rule | [by hand] |
| splitting a wait | leads out (times not whole), except 1 = 0 + 1, which is the insertion | — | — | [by hand] |
| `parA` | kept along the histories from start states, not at every state (Section 8.5) | **not kept** for goals that are not persistent; kept under (GP) at the start states without a pending draw, if every play of both components ends with a waypoint move; kept with a component without events, or with a component decided at once | movers matched (ruling 39), robots and counted humans matched, `ParMatched`; no horizon condition; event times are whole numbers by the predicate | [by hand]; needs the statements of task 2.19 left as `sorry` |
| synchronous product (`syncProd`) | formally kept, with the first component's clock | as `parA` | the same horizon (ruling 5) | [by hand] |

Notes on the table:

- **`parA`** [by hand, except the durations]. The time of the product is `parTime`, the larger
  component time; along every history from a start state the duration of a waypoint move is 0 or 1
  (`parA_isTick_reach`, [proved in Lean]); at a product state that no start state reaches it can be
  2 (`not_parAIsTick`, [proved in Lean]); event times
  stay whole numbers since they are those of the components; the start states are the phases
  `fresh`, `pend₁`, `pend₂`; the pair goals g¹ × g² are reach goals of volume 1. `InstantSubmoves`
  fails for `parA` (task 2.19), but it is not a clause. A component that has ended stays at its
  terminal state while the other moves, so ruling 5 (equal horizons) is not needed.
- **WC fails for `parA` and `syncProd`** (ruling 59; [by hand]). Component 1: at the root s¹ the
  human chooses α or β (events of duration 1). Under α the play visits a¹ at time 1, leaves G¹
  and ends at t_H at time 3; under β it visits b¹ at time 1, leaves H¹ and ends at t_G; goals
  G¹ = {a¹, t_G} and H¹ = {b¹, t_H}, with the believed behaviour α for G¹ and β for H¹.
  Component 2: the same with one more unit of time before the goal states, so that they are
  visited at time 2 (and the plays end at time 3).
  Each component satisfies WC (C^{G¹}(s¹) = γ_h, C^{G²}(s²) = γ_h²), but each believed behaviour
  leaves its goal and ends in the other goal; no pair goal is ever attained (the parts are attained
  at times 1 and 2 and left), so all four pair capabilities at (s¹, s²) are 0. The example has
  equal horizons, so it applies to the synchronous product too.
- **(GP) restores the closure** at the start states without a pending draw, if every play of both
  components ends with a waypoint move ([proved in Lean],
  `parA_weak_of_persistent_of_waypointEnd`): under the product behaviour for g¹ × g² both parts are
  reached with positive probability, independently, and kept, so the pair is reached at the later
  of the two times. WC is also kept [by hand] when one component has no events or is decided at
  once ((PE2),
  Section 3.6): the pair capability is then C^{g¹}·1(t² ∈ g²) or C^{g¹}·C^{g²}(r²).
- **The synchronous product** does not lead out of the clauses: with the first component's clock
  (`syncProd` takes its `hold`) the product has the time in the state and waits 0 or 1. Where the
  two rounds of a pair of states have different durations it runs the second component at the
  first one's pace, so the second component's capabilities in the product are not its own. It keeps
  both components' times iff at every reachable pair of start states the two durations agree (as on
  the Round domain). In this sense, and only in it, it leads out of the Tick domain.
- **Decision 16 (b)** asks that an operation does not lead out of its domain. Under ruling 59
  `parA` is a partial operation on the Tick domain, as the synchronous product is on the Round
  domain (ruling 5); the composition axioms quantify over pairs whose product is admissible
  (Section 5.1).

---

## 3. Points 3 to 8 of the task, and goal persistence

### 3.1 "One step later" is "one unit of time later" (point 3)

- **(C3-t)**, the strict part of (C3) read in time: C^g(s) = 1 if g is attained at time t(s) with
  probability 1 (s ∈ g, or every play reaches g by events of duration 0), and C^g(s) < 1 otherwise.
  Formula (1) in time satisfies it for γ_h < 1 [by hand].
- **(M2)** [proved in Lean: `FindingC3StatesC1c`].
  *(C1c) and the strict part of (C3) read at states conflict on the Tick
  domain.* (C1c): the capability depends only on the law of the time at which the goal is first
  reached, in any two situations. A state s ∉ g whose one event, of duration 0, leads into g has
  the hitting time 0 surely, as a state in g has; (C1c) and (C3) give C(s) = 1, the strict part at
  states asks C(s) < 1.
- **(C4-t)**: (C4) read for each duration: "C(s) depends only on the duration of the event from s
  and on the law of C(s′)". **(M3)** [proved in Lean: `FindingC4aC3t`]:
  *(C4a), one dependence for all models whatever the
  duration, conflicts with (C3-t).* A state s ∉ g with a sure event of duration 0 to s′ ∉ g with
  C(s′) = 1 (s′ goes into g by an event of duration 0) and a state r with a sure event of duration
  1 to s′ have the same law δ₁ of the next capability; (C4a) gives C(r) = C(s) = 1, (C3-t) gives
  C(r) < 1.
- The delay axioms. Their wording speaks of capabilities, so it is unchanged; what changes is the
  footnote's example and the operations:

| Axiom | Round domain | Tick domain |
|---|---|---|
| (I6a), (P5a): every capability at s₁ is γ times that at s₂ | the footnote: s₁ → s₂ deterministically, one step | s₁ → s₂ by an event of duration 1 (factor γ_h under (1)); an event of duration 0 gives the factor 1; a random number D of units gives E γ_h^D, every value in (0, 1) |
| (I6e), (P5e): on realised profiles | profiles scaled by γ, or shifted by ζ ld γ | the same; the profiles are those of Section 2.4 |
| (I6d), (P5d): the delay operation | leads out | a new state in no goal with an event of duration 1 before the state; in the domain |
| (T7a), (T7d): every value shifted by δ < 0 | every entry of the sequence | every value at the ticks (Section 3.4); a state of duration 0 has no weight; δ = ξζ ld γ_h is the shift of one unit of time |
| (T7c), (L4b): capabilities scaled state by state along plays | the same wording; empty (coverage) | the same wording; empty under WC too (M8) |
| (I6-E), (I6-SG): delay gadgets with new goals or the same goals | factors γ_h(p + qγ_h) | factors p (duration 0) and γ_h p (duration 1), so every factor in (0, 1) |
| (I6-D): a wait of any real duration | no instance of a wait that is not whole | waits of whole durations only: factors γ_h^n |
| (P5-S), (P5-SC), (T7-S), (T7-SC), (L4-S), (L4-SC): a static component | the synchronous product | `parA` with a component without events; unchanged |

### 3.2 Hitting-time dependence forces f ∘ F linear (point 4)

**(M4)** [a sketch; one step cited]. In Lean the result is proved if (C4-t) and (C5a) read the next
capability at the state where the event ends (`tickFirstTheoremGACEnd`); read at the next start
state, no capability meets (C1c), (C2a) and (C5a) (`not_axiomsC1cC2aC5aTick`), because an event can
end at a terminal state that is not a start state.
*On the Tick domain, let C satisfy (C1c), (C2a), (C3-t),
(C4-t) and (C5a) (the dependence of (C4) is continuous and strictly increasing), and let the laws
below be realised. Then there are f, continuous and strictly increasing on [0, 1] with f(0) = 0
and f(1) = 1, and a ∈ (0, 1), with*
- *f(C(s)) = E f(C(s′)) at an event of duration 0, f(C(s)) = a·E f(C(s′)) at an event of duration
  1;*
- *equivalently f(C^g(s)) = E a^(τ_g − t(s)): C is a strictly increasing transform of formula (1)
  with γ_h = a.*

In Proposition 1's form C = F(E f(C′)) at a step of duration 1 this is F = f⁻¹(a·), so f ∘ F is
linear; without the normalisation f(0) = 0, f ∘ F(y) = a·y + (1 − a)·f(0), the ruling's
C = f⁻¹(a·E f(C′) + b) with b = (1 − a)·f(0). The paper's form is f the identity, a = γ_h.

*Steps.*
1. (C1c): C = Ψ(law of τ_g − t(s)).
2. Duration 0. A sure event of duration 0 keeps the law of the hitting time, so Φ₀(δ_c) = c. An
   event of duration 0 followed by events of duration 0 has the law of the mixture; with (C4-t),
   replacing a part of the law by its value keeps the value. With (C5a) the theorem of de Finetti,
   Kolmogorov and Nagumo on quasi-arithmetic means [cited] gives Φ₀(ℓ) = f⁻¹(E_ℓ f).
3. Duration 1, sure. Let ψ(c) be the capability one unit of time before a state of capability c.
   Model A (chance first: an event of duration 0 to states s_i with probabilities p_i, each with a
   sure event of duration 1 to u_i) and model B (a sure event of duration 1, then an event of
   duration 0 to the u_i with the p_i) give the same law of the hitting time, so by (C1c)
   f⁻¹(Σ p_i f(ψ(c_i))) = ψ(f⁻¹(Σ p_i f(c_i))). For h = f ∘ ψ ∘ f⁻¹ this is
   h(Σ p_i y_i) = Σ p_i h(y_i) on f([0, 1]): h is affine, f(ψ(c)) = a·f(c) + b.
4. (C2a): ψ(0) = 0, so b = (1 − a)·f(0) = 0 after f(0) = 0; (C3-t): ψ(1) < 1, so a < 1; (C2a):
   ψ(1) > 0, so a > 0.
5. Duration 1, any law ℓ: the round of duration 1 has the law of the hitting time of a sure event of
   duration 1 followed by an event of duration 0 with the law ℓ, so Φ₁(ℓ) = ψ(Φ₀(ℓ)) =
   f⁻¹(a·E_ℓ f). Induction along the rank gives f(C) = E a^(τ − t).

*Which reading supplies "depends only on the law"*: (C1c). It is used three times (Φ₀(δ_c) = c,
the reduction of compound events of duration 0, the commutation). (C1a), "the law of the
trajectories in two models on one type of states", does not compare A and B, whose trajectories
pass through different states; (C1d) neither. With (C4b), one dependence for each model, the same
holds with f and a for each model where A and B lie in one model [a sketch]. Realisation: the laws
of steps 2 to 5 are realised on the Tick domain (events of duration 0 with any probabilities;
values filling [0, 1], Section 3.3). By (M2) the strict part of (C3) cannot be read at states
here.

**Example over ℚ** [evaluated in scratch]. Goal g = {y}. Model A: s, an event of duration 0 with
probability 1/2 each to a and b; a goes to y, b to n by events of duration 1. Model B: s goes to u
by an event of duration 1; u, an event of duration 0 with 1/2 each to y and n. In both the hitting
time is 1 with probability 1/2 and never otherwise.

| Dependence (duration 1; duration 0 the mean) | C at s in A | C at s in B |
|---|---|---|
| paper, C = γ_h·E C′, γ_h = 1/2 | 1/4 | 1/4 |
| Proposition 1's form with f = id, F(y) = y²/2 (f ∘ F not affine) | 1/4 | 1/8 |
| f(x) = x², a = 1/4, in the coordinate u = f(C) | u = 1/8 | u = 1/8 |

The second row satisfies Proposition 1's conditions (F(f(0)) = 0, F(f(1)) = 1/2 < 1) and violates
(C1c).

### 3.3 Capabilities fill [0, 1] (point 5)

- **(M6)** [by hand]. *Over the domain the values of capabilities fill [0, 1]*: an event of
  duration 0 that reaches the goal with probability p gives C = p under (1), and C = f⁻¹(p) under
  (M4). *State by state the gap remains*: at a start state whose next event has duration 1 the
  capability of a goal that does not contain the state is at most γ_h under (1) (at most f⁻¹(a)
  under (M4)). Ruling 56 point 3 ("the gap between γ_h and 1 is gone") holds for the set of values
  of the domain, not for the profile at a given state; (PE3)'s proof needs a change for it
  (Section 3.6).
- **Proposition 1** works on an interval: the realised values are [0, 1], so the representation of
  lotteries applies on the laws on [0, 1], not on [0, γ] only; on the Tick domain it is (M4).
- **(I2)**: (I2a) (continuous jointly in all entries) and (I2b) (in one entry) have content on all
  of [0, 1]: a goal whose capability approaches 1 from below and a goal that is attained now are
  near.
- **(M7)** [by hand, from a sketch of the lexicographic form]. *(I6n) conflicts with (I2a) on the
  Tick domain.* (I6n): write a profile as 1ᵏ + x with k entries 1 and the entries of x below 1;
  scaling x by γ keeps the order of powers. With (I1a) (one dependence on the multiset of
  capabilities), (I2a), (I4b) (an entry 0 changes nothing) and scaled profiles realised for every
  small γ (Section 2.4), (I6n) gives I(1ᵏ + x) < I(1ᵏ′ + x′) whenever k < k′ [a sketch]. Take
  k = 1, k′ = 2, x = (y, y), x′ empty: I(1, y, y) < I(1, 1) for all y < 1, but by (I2a)
  I(1, y, y) → I(1, 1, 1) > I(1, 1, 0) = I(1, 1) as y → 1. Under WC k = 0 is allowed and the same
  argument runs with (y, y) against (1). With the gap of the Round domain, I = k + S/(1 + S),
  S = Σ x^ζ, satisfies (I1a) to (I5a) and (I6n) [by hand, earlier].
  *Status (24 December 2026).* The argument also reads I(1, 1, 0), I(1, 0, 0) and I(1, 0). With
  these profiles realised too, or for every capability of the power form with no profile assumed,
  the conflict is proved in Lean on the Tick and the SemiMarkov domain, without (I1a) and the
  scaled profiles (`findingI6nI2aTickZero`, `findingI6nI2aTickPow` and the same with `SM`,
  `SafeAgents/Power/Axioms/I6nI2aZero.lean`, `I6nI2aPow.lean`). `FindingI6nI2aTick` itself is false
  as stated [proved in Lean, 25 December 2026: `not_FindingI6nI2aTick`,
  `Trial/Power/I6nI2aNot.lean`, and `not_FindingI6nI2aSM`].
- **(M8)** [by hand; the scaling and translation theorems cited]. *Under WC the printed delay
  axioms have content.* With (1) and (2):
  - (I6a) and (I6e): s₁ is a new state in no goal from which s₂ is reached after a random number of
    units of time (an event of duration 0 chooses the wait), so the profile at s₁ is c times that at
    s₂ for every c ∈ (0, 1), and s₁ satisfies WC. With (A-I), (I6a) says that the order of Σ f(x)
    is kept under every scaling; by the scaling theorem (Roberts 1980, which the paper cites;
    Aczél 1966, Section 3.1) [cited] f is a·x^r + b, −a·x^(−r) + b or a·ln x + b on (0, 1];
    f(0) = 0 (from (I4b)) and continuity at 0 leave f = αx^ζ (with (I5), ζ > 1). The third claim
    of Proposition 2 then follows from the printed (I6), which on the Round domain is empty. For a
    C of the form (M4) with f not a power the premise "every capability γ times" is realised only
    for special profiles [open].
  - (P5a): the same gadget scales every capability of every counted human; with (2) every I_h moves
    by λζ ld c, every δ < 0; with (A-P) the translation theorem (Pfanzagl 1959) leaves f^P affine
    or of the types a·e^(rx) + b, −a·e^(−rx) + b on the range of I, which is the whole line under
    WC [cited]. The paper's (3) satisfies it (P moves by ξδ).
  - (I6d), (P5d): the delay is in the domain, with the factor γ_h and its powers only. With (A-I)
    the sure case: f(γ_h x) = κ·f(x), which leaves the log-periodic family
    f(x) = x^ζ·Θ(log_{γ_h} x), Θ of period 1 [a sketch, the Round-domain argument with sure
    gadgets, by hand, earlier, on the Tick domain's profiles]; for P, invariance under the shifts
    by multiples of λζ ld γ_h [a sketch].
  - (T7c) and (L4b) stay empty: the premise asks the scaling at every state of the plays, terminal
    states included, and at a terminal state WC is coverage, so some goal has capability 1 there,
    and 1 = γ·C ≤ γ < 1 is impossible.

### 3.4 Levels T and L weighted by time (point 6)

**Formula (4) in time-weighted form** [proposed]. For a play from s_t with the start states s_u,
their times t_u and durations d_u (a terminal state counting one unit, Section 5.1):

T(s_{≥t}) = −ld Σ_u γ_r^(t_u − t_t)·[d_u]·2^(−η P(s_u)),  [d] = 1 + γ_r + … + γ_r^(d−1),

so [0] = 0 and [1] = 1: T = −ld Σ_k γ_r^k·2^(−η P(x_{t+k})) over the ticks k, x_τ the state at the
tick. L = −ld E (Σ …)^ρ, with this inner sum. On the Round domain every d_u is 1 and t_u − t_t =
u − t: the paper's (4) exactly [by hand]. Decision 2 (ρ = 1, ∫ e^(−ω_r τ) 2^(−η P(x_τ)) dτ in
continuous time): for a P constant on each tick the integral is the tick sum times
(1 − γ_r)/ω_r with γ_r = e^(−ω_r), so T and L (ρ = 1) differ from it by the constant
−ld((1 − γ_r)/ω_r) [by hand]; the terminal state counts one tick here and the rest of time there.

**The duration-weighted readings** [proposed]. T is a function of the sequence of pairs
(P(s_u), d_u).

- **(T1-w)**: T(s_{≥t}) = Φ((P(s_u), d_u)_u), one Φ for all models, lists and plays.
- **(T0-w)**: a state of duration 0 contributes nothing: Φ(a ++ (x, 0) :: b) = Φ(a ++ b).
- With d ∈ {0, 1}, (T1-w) and (T0-w) together say that T depends only on the tick sequence
  (P(x_{t+k}))_k [by hand]. On waits in ℕ one would add the merge
  Φ(a ++ (x, d + d′) :: b) = Φ(a ++ (x, d) :: (x, d′) :: b).
- **(T2-w)** to **(T8-w)**: the Round-domain statements (T2) to (T8) applied to the tick
  sequence: continuity and monotonicity in each tick value; independence of a common value at the
  same tick (the same time, not the same index of state); (T4-w) a final tick with a value that
  grows without bound; (T5-w) prepending a tick (prepending a state of duration 0 changes nothing,
  by (T0-w)); (T6-w) exchanging the first two ticks; (T7-w) shifting every tick value; (T8-w)
  "one-shot" read as "every play from the state ends at time t + 1, after any events of duration
  0", so that the tick sequence has two entries, with `parA` as the product. Under `parA` the
  product's state at a tick has the pair of the components' states at that tick as its world part
  [by hand]: every event of time k is processed before time moves on, ties joint.
- **(L1-w)** to **(L5-w)**: (L1) to (L4) unchanged in wording, with T time-weighted; (L5-w) with
  the condition of (T8-w).

**What the paper's formulas do** [by hand]: (4) in time-weighted form satisfies (T0-w), (T1-w),
(T2-w), (T3-w), (T5-w), (T6-w) (γ_r < 1) and (T7-w) (adding δ to every value adds ηδ), and (T4-w)
(the last term tends to 0); it fails (T8-w) for the reason it fails (T8a) on the Round domain (the
models A and A × A have unit durations and the same tick sequences), and L fails (L5-w) with it.
(4) read per state (every state weighted 1, γ_r to the power of its index) fails (T0-w).

**Example over ℚ** [evaluated in scratch]. One human, γ_h = γ_r = 1/2, ζ = 2, ξ = η = ρ = λ = 1,
goals G₀ (all states) and G₁ = {y}; then 2^(−P) = 1/(1 + C²) with C = C^{G₁}. Model E: s at time
0 goes by an event of duration 1 to u; u, an event of duration 0 with 1/2 each to the terminal
states y and n (time 1). C at s, u, y, n: 1/4, 1/2, 1, 0; 2^(−P): 16/17, 4/5, 1/2, 1. Model E′
(chance first): s′, an event of duration 0 to a or b; a and b go to y and n by events of duration
1; C at s′, a, b: 1/4, 1/2, 0.

| | play to y | play to n | E (inner sum), ρ = 1 |
|---|---|---|---|
| E, time-weighted | 81/68 | 49/34 | 179/136 |
| E, (4) per state | 997/680 | 541/340 | — |
| E′, time-weighted | 21/20 | 3/2 | 51/40 |

T = −ld of the inner sum, L = −ld of its mean. C, I, P at the root are the same in E and E′; T and
L are not (Section 3.5, (M12)).

### 3.5 The candidate axiom of time refinement (point 7)

**(R0), insertion** [proposed]. The operation `insertCopy A` on a member: before each start state x
with `A x` an event of duration 0 with one outcome (singleton menus, the robot's and the humans'
actions of the inserted round fixed as in `RoundModel.delay`), to a copy x̂ of x that has x's round,
time and goal membership; the robot's policy, the believed laws and the weights are transported to
x̂. (R0): in the refined model with the transported policy, C, I and P at x and at x̂ equal C, I and
P at x in the original, T of the image of a play equals T of the play, L at x is unchanged, and so
is the robot's policy where it is computed by (5).

- **(M9)** [by hand]. *(R0) at level C follows from (C1c)* (the hitting time is unchanged, since
  the copy rule puts x̂ in the goals of x and the inserted event takes no time); *at levels I and P
  from level C* with (I1a) and the one-dependence readings of level P, since the profiles at x and
  x̂ are those of x; *at level T* it asks only that a state of duration 0 with the value of the next
  state can be deleted, which (T0-w) gives; *at level L* from level T with (L1a). So (R0)
  constrains level C where (C1c) is not assumed (it then asks Φ₀(δ_c) = c), and level T where (T0-w)
  is not assumed; it constrains I, P and L through them only. A refinement changes the type of
  states, so (C1a) does not apply to it.
- **(M10)** [by hand]. *The paper's formulas in time-weighted form satisfy (R0)*: C(x) = C(x̂) by
  (1) at duration 0; the profiles agree; x has duration 0 and contributes nothing; the robot's
  values agree where (7) is read with [d] (V(s) = [d]·U(s) + γ_r^d·E V(s′)). *(4) read per state
  fails (R0)* (example below).
- **(M11)** [by hand]. *Splitting a wait.* On the Tick domain a wait of 1 splits only into 0 + 1,
  which is the insertion; a split into halves leads out (times not whole). On the variant with waits
  in ℕ, splitting a wait of n ≥ 2 by a copy is an operation, and it changes T for every chain of
  levels with (C3-t), strict monotonicity of the dependence on sure laws ((C5c)), (I2), (P2) and
  (T2): for a goal attained surely at the end of the wait, with ψ the dependence at a sure event
  of duration 1, C(x) = ψ(ψ(1)) < ψ(1) = C(x′), since ψ(1) < 1 and ψ is strictly increasing; hence
  P(x′) > P(x), and by the merge and (T2) T rises. The candidate as worded by ruling 56 ("or
  splitting a wait") therefore holds on the Tick domain only because it reduces to insertion there.
- **(M12)** [by hand]. *Commuting an event of duration 0 with a wait is not a refinement*: it keeps
  the law of the hitting time and so C at the root (by (C1c)), but it reveals the outcome a unit of
  time earlier, which changes P at the ticks and so T and L (models E and E′ of Section 3.4).
- The refinement axiom of ruling 30 (the quantities outside a part depend on it only through its
  response) does not give (R0) by itself (ruling 56): the response of a part absorbs its inner
  states, whereas T reads the inner states at the ticks.

**Example over ℚ** [evaluated in scratch], with the data of Section 3.4.

| | inner sum of T, time-weighted | inner sum, (4) per state |
|---|---|---|
| model E, play to y | 81/68 | 997/680 |
| a copy s₀ of s inserted before s (duration 0) | 81/68 | 2277/1360 |
| a wait of 2 from x to y (waits in ℕ), C^{G₁}(x) = 1/4 | 209/136 | — |
| the same wait split by a copy x′ at time 1, C^{G₁}(x′) = 1/2 | 997/680 | — |

### 3.6 (I7-Z), (PE3) and (P8-Z) on the Tick domain (point 8)

*Status (25 December 2026).* The axiom (I7-Z) as stated in Lean (`AxiomI7Z`) is also asked of
products in which the second component stops inside its event, and there it contradicts (I5a). So
the claims (Z2) and (P8-Z) hold only emptily (`Trial/Power/Z2Empty.lean`). With (I7-Z)
asked only at products that meet the conditions of (PE2), and f ≥ 0 on [0, 1], formula (2) is
proved (`Z2Gadget.logPowTick_of_addsAtPairs`). These variants are stated as (I7-Zm) and (P8-Zm)
(`AxiomI7ZMatch`, `AxiomP8ZMatch`, `Trial/Power/Z2Match.lean`); with them the claims are proved, and
not only emptily (`tickZ2MatchNonneg`, `tickP8ZMatch`; a power that meets all hypotheses:
`z2MatchNonneg_hypotheses`, `p8ZMatch_hypotheses`). The condition f ≥ 0 on [0, 1] cannot be dropped
(`not_tickZ2Match`). With the steps read at the end of the event the claims hold with (CD-tr)
(`tickZ2CDtrEndMatch`, `tickP8ZCDtrEndMatch`). (CD-t) does not give the power form of C there: P =
μI still follows (`tickP8ZCDtEndMatch`), but formula (2) does not (`not_tickZ2CDtEndMatch`). It
then holds for a changed capability H(C), with H continuous and strictly increasing
(`exists_rescaled_paperForm`).

- **(M13)** [proved in Lean: `parA_decided_cap_of_carrier`]. *(PE2) holds on the Tick domain, if
  every play of both components ends with a waypoint move* (without this it fails,
  `not_parADecidedCap`): for Γ² decided at once at r² (one event of
  duration 0, static outcomes t²) and a state s¹ whose next event has duration 1 (or that is
  terminal), C^{g¹×g²}(s¹, r²) = C^{g¹}(s¹)·C^{g²}(r²) for every goal g¹ of the human,
  persistent or not, under (1)
  in time. The event of r² happens at time t, before s¹'s; if r² ∈ g² all states of Γ² are in g²;
  otherwise C^{g²}(r²) = Pr(t² ∈ g²), with no discount since the duration is 0. The proviso is
  needed as in continuous time: with an event of duration 0 also at s¹ the joint event of ruling 55
  gives 0 against 1/2 for g¹ = {s¹} (task 2.19, `TieExample`).
- **(PE3) carries over, with γ_h in place of the rate** [by hand]. *On the Tick domain (A-I) and
  (I7-Z) (I(s¹, r²) = I(s¹) + I(r²) on `parA` with Γ² decided at once, at the states s¹ of the
  proviso) imply I = λ ld Σ_g C^ζ on every realised profile; with (I5), ζ > 1.* The proof's steps:
  1. Profiles at the states s¹ of the proviso. In continuous time a clock gives every value in
     [0, 1); here a goal that does not contain s¹ has capability at most γ_h (Section 3.3). So the
     profiles are those with entries 1 (goals that contain s¹) and entries in [0, γ_h]; under WC a
     profile need not contain 1.
  2. Scaling. Z_p (r² in the goal of all its states, one more goal holding at the outcome of
     probability p ∈ (0, 1), duration 0) has the profile (1, p), and by (PE2) the profile at
     (s¹, r²) is x ∪ px. (I7-Z) gives Σ f(px) = τ_p(Σ f(x)); concatenating profiles makes τ_p
     additive on the realised sums ([α, ∞) under coverage, (0, ∞) under WC), so τ_p(u) = a(p)·u.
     With x = (1): f(p) = a(p)·f(1). With x = (1, y), or (y) under WC: f(py) = a(p)·f(y), but only
     for y ∈ (0, γ_h]. **The change**: φ = f/f(1) is first multiplicative on (0, γ_h]
     (φ(uv) = φ(u)φ(v)), so φ(y) = y^ζ there (Cauchy's equation on a half-line, continuity); then
     φ(p) = φ(pγ_h)/φ(γ_h) = p^ζ for every p ∈ (0, 1), since p ranges over (0, 1) at r². So
     f = αx^ζ on [0, 1].
  3. Outer transform, unchanged: Σ f(x ∪ px) = (1 + p^ζ)·X with X = Σ f(x), which fills [α, ∞)
     (under WC (0, ∞)); the multipliers 1 + p^ζ fill (1, 2); F = λ ld + b, b = −λ ld α.

  The proof uses p < 1 only, so it does not depend on the reading of (C3) for an event of duration
  0 into a goal. The products Z_p stay in the domain under WC: the pair g¹ × (all states of Γ²) has
  the capability C^{g¹} at every state of the product.
- **(P8-Z)** carries over [proved in Lean with (P8-Zm): `linear_of_axiomP8ZMatch`; without the
  power form of C: `linear_of_axiomP8ZMatch_mean`]: with one human, I(r²) = λ ld(1 + p^ζ) fills (0,
  λ) and I(s¹) fills [0, ∞) at the states of the proviso (under WC the whole line), so the function
  Ψ with P = Ψ(I) is additive and P = μI. Under WC, I takes every real value, so this fixes Ψ on
  the whole line, where under coverage the values below 0 were not reached.

### 3.7 Goal persistence (ruling 59 (b))

**(GP)** [proposed]: along every play, once a goal's target is reached the play stays in it. Read
from every state, this is `Persistent` (`Trial/Parallel/Clocks.lean`: every move from a state in
the target lands in it) for every goal of every counted human, `GoalsPersistent`
[compiled in scratch]. The Round domain's form, a goal set whose every legal round from a
non-terminal state in a goal lands in it, is this on the interpretation, since a sub-move keeps the
round state (statement for phase 2, S). `Persistent` is taken as the form: it is on event game
forms, so it covers the Tick domain and `parA`. A weaker reading, (GP-π), asks it only along plays
of positive probability under the robot's policy and the believed behaviour for that goal; it is a
predicate on admissible pairs, and the closure below holds with it too.

- *Goals of trajectories.* (GP) reads: the set of history prefixes at which the goal counts as
  attained is closed under extension along plays. A goal of waypoint cells, attained when its last
  cell is passed, satisfies it by construction (the number of cells passed does not decrease); a
  reach goal satisfies it iff its set of states does; "g has been visited", read as a goal of
  trajectories, satisfies it for every g.
- **(M14)** [by hand, except as marked]. *Under (GP), WC passes to the synchronous product, and to
  `parA` at the start states without a pending draw if every play of both components ends with a
  waypoint move* (the latter proved, false without the condition on the ends; Sections 2.6, 8.3 and
  8.5). The events of `parA` keep the pair goals of persistent goals, its moves need not (8.3, item
  2). (GP) is kept by adding a persistent goal,
  by the delay (moves from goal states are unchanged) and by `insertCopy` (the copy rule).
- **(M15)** [by hand, from (PE1); the inequality proved in Lean: `parA_pair_ge_of_carrier`]. *(PE1)
  holds on the Tick domain, if every play of both components ends with a waypoint move* (without
  this it fails, `not_parAPairGe`): for persistent goals of the two humans, at equal times, and
  product policies, C^{g¹×g²} = E γ_h^(max(τ₁, τ₂)) ≥ E γ_h^(τ₁ + τ₂) = C^{g¹}·C^{g²}
  (independence), with equality iff almost surely one of the two times is 0 or never (γ_h < 1).
  So (2) violates (I7) on `parA` also for persistent goals when γ_h < 1, and satisfies it there
  when γ_h = 1 (then the capabilities multiply), which violates (C3-t).
- **(M16)** [by hand]. *What (GP) does to the conflicts of (I7) with the levels below.* The conflict
  on the Round domain (no C and I satisfy (C2a), (C3w), (C4a), (I1a), (I2a), (I4a) and (I7o), with
  the models A, B and B × B) has no instance among (GP) models: in B the goal {s} is left at the
  next step. What remains on (GP) models is the conflict with the strict part of (C3): a root with
  a goals of all states and k goals whose set is the one final state (reached after one unit of
  time; goals are labels) has the profile 1ᵃ ∪ γᵏ, and the product of two such models the
  profile 1^(ab) ∪ γ^(am+kb+km). With the outer transform F = λ ld(·/f(1)), which (I7-S) forces
  for every f (by hand, earlier), (I7o) on these products asks
  (a + ku)(b + mu) = ab + (am + kb + km)u with u = f(γ)/f(1), so u = 1: f(γ) = f(1), against (I2)
  when γ < 1 (for the paper: γ_h = 1). Without the form of F this was a sketch; it stays a sketch
  for a general F.
- Statements are made with and without (GP) (ruling 46): every closure statement of Section 2.6 and
  every composition result names it where it is used.

### 3.8 The conflicts of (I7) remain

**(M18)** [by hand]. The models A, B and B × B satisfy coverage, have unit durations and agree with
their products by `parA` (task 2.19 (c), proved: `parA_sync_round`, `parA_sync_gac`),
so they are members of the Tick
domain, and the conflict of (I7) (in the reading (I7p), on `parA`) with (C2a), (C3w), (C4-t),
(I1a), (I2a), (I4a) holds there: a larger domain adds instances and removes none (decision 16
(a)). (C4-t) suffices since only events of duration 1 occur. The same holds for the reading with
(C1a) over an Archimedean field and for (P8). Under (GP) see (M16).

---

## 4. Which statements of part (e) change on the Tick domain

"Paper" is the paper's formula read on the Tick domain ((1) in time, (2), (3), (4) time-weighted).

| Axiom | Reading on the Round domain | Reading on the Tick domain | Paper there |
|---|---|---|---|
| (C1c) law of the hitting time | as stated | the same; the hitting time is a time | satisfies |
| (C1a) law of the trajectories, one type of states | as stated | the same; it does not compare a model with its refinement | satisfies |
| (C2a) zero iff not reached | as stated | the same; WC asks it positive for one goal | satisfies (γ_h > 0) |
| (C3) strict part | at states | (C3-t), in time; at states it conflicts with (C1c) (M2) | satisfies (C3-t), fails at states |
| (C4a) one dependence | for all models | (C4-t), one for each duration; one for both conflicts with (C3-t) (M3) | E C′ at duration 0, γ_h E C′ at 1 |
| (C5a), (C6a) | as stated | for each duration, at the state where the event ends (M4) | satisfies if every event ends with a waypoint move |
| Proposition 1 | values [0, γ] ∪ {1} | values [0, 1]; (M4): f(C) = E a^(τ−t) | f = id, a = γ_h |
| (I1a) to (I5a) | profiles with an entry 1 | profiles with a positive entry, entries in [0, 1] | satisfies |
| (I2a) | the gap (γ, 1) unread | read on [0, 1] | satisfies |
| (I6a), (I6e) | empty (coverage) | content under WC; with (A-I), f = αx^ζ (M8) | satisfies |
| (I6n) | satisfiable (k + S/(1 + S)) | conflicts with (I2a) (M7) | fails |
| (I6d) | leads out | content: factors γ_h^n; a log-periodic family (sketch) | satisfies |
| (I6-E), (I6-SG) | factors γ_h(p + qγ_h) | factors p and γ_h p | satisfies |
| (I6-D) | needs real waits | whole waits: factors γ_h^n | satisfies |
| (I7p) on `parA` | as the synchronous product (stated) | `parA`; partial under WC; the conflict remains (M18) | fails |
| (I7-S) | static component | via `parA` | satisfies |
| (I7-Z) | no instance | instances; (PE3) carries over (M13) | satisfies |
| (P5a) | empty | content under WC; with (A-P), f^P affine or exponential (M8) | satisfies |
| (P5d) | leads out | content: shifts by multiples of λζ ld γ_h | satisfies |
| (P5e), (P5-S), (P5-SC) | as stated | unchanged; static component via `parA` | satisfies |
| (P8a) | synchronous product | `parA`, partial under WC | fails |
| (P8-Z) | no instance | P = μI on the whole line (M13) | satisfies (μ = ξ) |
| (T1) | the sequence of P, one entry per step | (T1-w) pairs (P, duration), with (T0-w) | satisfies; (4) per state fails (T0-w) |
| (T2) to (T6) | on the sequence | on the tick sequence | satisfies |
| (T7a), (T7d) | every entry shifted | every tick value shifted; one unit of time δ = ξζ ld γ_h | satisfies |
| (T7c) | empty | empty (terminal states carry coverage) | — |
| (T7-S), (T8-S) | static component | via `parA`, on tick sequences | satisfies |
| (T8a) | horizon 1 at the state | (T8-w): plays of one unit of time, `parA` | fails |
| (L1) to (L3), (L4a) | law of T | law of time-weighted T | satisfies |
| (L4b) | empty | empty | — |
| (L4-S), (L5-S) | static component | via `parA` | satisfies |
| (L5a) | one-shot | (L5-w), one unit of time | fails |
| (R0) refinement | no instance (an inserted event leads out) | candidate; follows from (C1c), (I1a), level P, (T0-w), (L1a) (M9) | satisfies; (4) per state fails |
| (GP) | — | a predicate on models, with and without | — |

---

## 5. Open points

### 5.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| Clauses of the domain | the brief's list: record, one robot, time, waits 0 or 1, event times, start states, WC; no round clauses | the brief; ruling 59 |
| Where WC is asked | at start states | coverage of the Round domain (stage 0) |
| WC, which capability | the reach probability (weight 1) under the robot's policy and the believed behaviour for the goal | ruling 59 (a); equal to "positive capability" under (C2a) |
| Durations | fixed when an event starts (`EventTimes`) | `parA`'s hypotheses |
| Time | `t : X → ℤ`, cast to K | the Round domain's time −T |
| The duration of a terminal state in T | one unit | the paper's (4) on the Round domain |
| "One-shot" in (T8), (L5) | every play from the state ends one unit of time later | ruling 56 point 2 |
| (T0-w) | part of the duration-weighted reading | ruling 56 point 4: "a state that lasts no time contributes nothing" |
| Composition axioms under WC | for pairs whose product is admissible | ruling 5 (the synchronous product is partial); decision 16 (b) |
| (GP), its form | `Persistent` for every goal of every counted human; (GP-π) a second reading | ruling 59 (b) |
| Operations that add states or humans | on the type `TickModel` | as `RoundModel.addHuman`, `RoundModel.delay` |
| Where the readings of part (e) on the Tick domain live | a public trial file over the general objects | the statements of part (e) are not trial files yet |

### 5.2 Questions without a working default (rule 36)

- **QM1. Should the Tick domain ask that every event is a synchronous round** (the robot moves
  first, then each human once, then chance; everyone sees the state when a round starts)? Ruling
  56 says both that the Round domain is the Tick domain's part without events of duration 0 and
  that the product is `parA`. With synchronous rounds the first statement holds exactly, but `parA`
  as built (a joint event is two rounds in a row, and the product's state holds a pending draw that
  nobody sees) is outside the domain, and a simpler product in rounds would be needed. Without them
  (the brief's list, used here) `parA` stays inside, and the Round domain is a strict part of the
  events of duration 1. Not blocking: phase 2 states both predicates (`IsTick`, and `IsTick` with
  `RoundClauses`).
- **QM2. What should the refinement axiom say about splitting a wait?** Adding an instant at which
  nothing happens changes no metric of the paper's formulas in time-weighted form. Cutting a long
  wait into two shorter ones, with a state in between, cannot leave power unchanged if power grows
  strictly with capability, because in the middle of a wait the goal is nearer (M11). On the Tick
  domain only the first operation exists, so the question matters for any later domain with longer
  or finer waits. Not blocking: (R0) is stated with insertion only, and splitting as a finding.
- **Answered (13 December 2026, ruling 62).** QM2: the instant reading. T reads P at every
  instant, with the time already waited a part of the state, so that splitting a wait inserts the
  state one unit into the wait; the axiom of time refinement covers insertion and splitting. QM1:
  the working default stands (no round clauses); the Round domain is contained in the Tick domain.

### 5.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The file names of Section 1 and the namespace `SafeAgents.TickExample`.
2. `IsTick` repeats the clauses of `IsRound` on the record instead of being defined through it.
3. The witnesses `start`, `t`, `τ` as arguments of `IsTick`, as `stage` is of `IsRound`.
4. `WeakCoverage` with the weight 1 and the continuation 0 at terminal states.
5. `TickModel` with `dur : St → Bool`, not a law.
6. The tick reading of T (each unit of time weighted γ_r^k), not the integral of decision 2, which
   differs by a constant.
7. `insertCopy` with the inserted round's actions given as arguments, as in `RoundModel.delay`.

---

## 6. What is not in this step

- The product in rounds of Section 2.5 (QM1); a variant of `parA` without the pending draw (task
  2.19, Section 10.5); products of more than two components.
- The proofs of the statements of task 2.19 that `parA_isTick` needs (`parA_wf`, `parA_rankLaw`,
  `parA_timeInState`, `parA_waypointBeforeEnd`).
- The metrics of levels I to L on `parA` as objects, and the robot's policy (5) on the Tick domain
  beyond the remark in (M10).
- The waits in ℕ or on a finer grid as a domain; decision 2's continuous time (Stage 7).
- Goals of trajectories as data (task 2.2), for the reading of (GP) on them.
- Any change of the core, of `Models/Goals.lean` and `Power/Metrics.lean`, of other trial files or
  of the drafts of part (e); the entries in `Trial/README.md`, `NAMES.md`, the plan, `DECISIONS.md`
  (ruling 59) and the audit, which the main session makes.

**Size of phase 2 (estimate).** `TickDomain.lean`: about 15 declarations, 300 to 450 lines (the
inclusion and `addGoal` are proofs by clauses). `TickModel.lean`: about 12 declarations, 400 to
600 lines (the interpretation and three operations, mostly statements). `TickProduct.lean`: about 7
statements, 150 to 250 lines, most with `sorry` (they rest on the sorried lemmas of task 2.19).
`TickReadings.lean`: about 25 definitions and statements, 400 to 600 lines. `TickExamples.lean`:
about 25 declarations, 300 to 450 lines of data and kernel evaluations. Together about 85
declarations, 1,550 to 2,350 lines; two working runs of an agent.

---

## 7. Findings

1. **The Round domain is a strict part of the Tick domain's events of duration 1** (Section 2.5).
   Ruling 56's "its part without events of duration 0" holds only with the round clauses and
   coverage, and with the round clauses `parA` leads out (QM1).
2. **Durations must be fixed when an event starts** (Section 2.1): `parA`'s `EventTimes` needs it;
   durations chosen by the outcome put the future into the state.
3. **The synchronous product does not lead out of the clauses** (Section 2.6): with the first
   component's clock it is a member; it is the wrong product where the durations of a pair differ.
4. **(M4) is stronger than the ruling's sketch**: b = (1 − a)·f(0), so 0 after normalisation, and
   C is a strictly increasing transform of (1) with γ_h = a. The reading that supplies "depends only
   on the law" is (C1c); (C3) at states conflicts with it (M2), and (C4) must be read for each
   duration (M3).
5. **The gap below 1 is gone over the domain, not state by state** (M6): at a state whose next
   event lasts one unit of time, a goal not containing it has capability at most γ_h. (PE3)'s proof
   needs one change for it and then carries over (M13).
6. **Splitting a wait fails for every strictly monotone chain** where it is an operation (waits in
   ℕ), and is the insertion on the Tick domain (M11); waits in ℕ and in {0, 1} differ for T and L
   (Section 2.3). Commuting an event of duration 0 with a wait keeps C and changes T and L (M12).
7. **Under ruling 59 `parA` is partial** (WC fails for goals that are not persistent), against the
   letter of decision 16 (b); (GP) restores the closure under two conditions (M14).
8. **Under WC the printed delay axioms have content** (M8): (I6a) and (I6e) give f = αx^ζ, (P5a)
   an affine or exponential f^P, (I6d) and (P5d) the sure, log-periodic case; (T7c) and (L4b) stay
   empty because terminal states carry coverage.
9. **The conflicts of (I7) remain** (M18); under (GP) only the conflict with the strict part of (C3)
   is left, and with the outer transform that (I7-S) forces it is by hand (M16).

---

## 8. Result (phase 2, 14 December 2026)

Five trial files, about 2,820 lines; every file compiles against the library as it is, the core
unchanged. Marks: [proved] in Lean; [stated] with `sorry` (rule 37); [proposition] a claim stated as
a `def … : Prop` whose proof is not attempted (no `sorry`); [evaluated] by the kernel over ℚ
(`decide +kernel`). `TickReadings.lean` imports the helpers of part (e) in
`Trial/Power/Axioms/Common.lean` (`valueLaw`, `RaisesLaw`, `NearLaw`, `NearList`, `NearProfile`),
which must be in the library with it.

### 8.1 What compiles

| File | Lines | `sorry` |
|---|---|---|
| `Trial/Power/TickDomain.lean` | 609 | 0 |
| `Trial/Power/TickModel.lean` | 453 | 6 |
| `Trial/Parallel/TickProduct.lean` | 406 | 7 |
| `Trial/Power/TickExamples.lean` | 695 | 0 |
| `Trial/Power/TickReadings.lean` | 659 | 2 |
| Total | 2,822 | 15 |

### 8.2 What is proved and what is stated

- `TickDomain.lean`. [Proved]: every item of Section 1.1, `isRound_iff_tick` included (marked S;
  it takes the time in the state and the event times as hypotheses, over scalars of characteristic
  0); `Coverage.weak` with one more hypothesis (8.3, item 1); `WeakCoverage.paper_finite` under
  the name `WeakCoverage.paper_pos` (with weak coverage, the sum over the listed goals of a
  counted human of the capabilities to a natural power ζ is positive at every start state, for a
  profile that is a policy and move weights in (0, 1]). Beyond the table: `EventPersistent` and
  `Persistent.eventPersistent`, `InTickDomain`, `IsRound.startStates`, `IsRound.roundClauses`,
  `IsRound.tickAdm`, `gac_pos`, `gac_nonneg`, `gacBelow_pos`, `gacBelow_nonneg`,
  `HumanModel.cap_listed`, `IsTick.cap_nonneg`.
- `TickModel.lean`. [Proved]: the definitions of Section 1.2, `toGame_hold_waypoint`,
  `toGame_hold_sub`, `ofRound_toGame`, `ofRound_wf`, `delay_wf`, `insertCopy_wf` and the copy rule
  `insertCopy_target`. [Stated]: `toWorld_isTick`, `addHuman_weak`, `delay_weak`,
  `insertCopy_weak` (the last two marked P), and `delay_cap`, `insertCopy_cap` (under formula (1)
  in time a delay multiplies the capabilities by the factor of its duration, an insertion leaves
  them unchanged). These proofs need the correspondence between a round of the interpretation and
  a step of the model (`RoundForm.toGame_nextWaypointAt`) and the laws of the interpretation
  (`RoundForm.toGame_wf`), statements of the Round domain left with `sorry`, and a transfer of
  capabilities along an embedding of states, which the library does not have.
- `TickProduct.lean`. [Proved]: `parTime_cast`, `parEventTime_cast`, `FinDist.race_charges`,
  `parPre_charges`, and `parA_startStates`: the start states of `parA` are the phases `fresh`,
  `pend₁`, `pend₂` (a claim of Section 2.6). [Stated]: the items of Section 1.3, with
  `parA_eventPersistent` in place of `parA_persistent` and `parA_weak_of_persistent` read at
  `parFreshStart` (8.3, items 2 and 3).
- `TickExamples.lean`. [Evaluated]: models A and B as members (`TickModel`), with the capability
  1/4 at the root in both and 1/2 at `a`; the three dependences of Section 3.2 (1/4 and 1/4,
  1/4 and 1/8, 1/8 and 1/8); every number of the tables of Sections 3.4 and 3.5; the pair of
  Section 2.6 (component capabilities γ_h and γ_h², all four pair capabilities 0);
  `PendingExample` and `PersistExample` (8.3). `PersistExample.not_persistent` is a theorem.
- `TickReadings.lean`. The readings are on the general objects of `Trial/Power/Objects.lean`, over
  situations `TickSit` (a model with the witnesses of `IsTick` and the robot's planned policy,
  the basis of ruling 63; no other basis is stated here), with `TickSit.par` for the race product
  and `TickModel.sit` for the type. Every reading of Section 1.4 is a definition, with
  `EventDuration` (a Prop) for `eventDuration`. [Stated]: `FindingC3StatesC1c` (M2),
  `FindingC4aC3t` (M3). [Proposition]: `TickFirstTheoremGAC` (M4), `FindingI6nI2aTick` (M7),
  `FindingI6aPowerWC`, `FindingP5aExpWC` (M8), `TickZ2`, `TickP8Z` (M13). [Proved]:
  `FindingSplitConflict` (marked S), the inequality ψ(ψ(1)) < ψ(1) on which (M11) rests.

### 8.3 Findings

1. **`Coverage.weak` as stated in Section 1.1 is false.** The capability of a reach goal is its
   reach probability under its aim only if it has exactly one aim, which the laws of the goal
   set give. Corrected: coverage gives WC for every robot policy if the goal set of every counted
   human satisfies its laws [proved].
2. **Pair goals of persistent goals are not persistent in `parA`** (against Section 1.3,
   `parA_persistent`, and (M14)). Inside a joint event the end of component 1's part shows
   component 1 at its state before the instant, so a move from a state of the pair goal can land
   outside it (`PersistExample.not_persistent` [proved]). Corrected: the pair goal is kept by the
   events of the product from its start states, `EventPersistent` at `parStart`
   (`parA_eventPersistent` [proved since]). `EventPersistent` reads all start states of the product,
   reachable or not.
3. **Under (GP) WC does not pass to every start state of `parA`** (against Section 2.6, "(GP)
   restores the closure", and (M14)). At a start state with a pending draw the draw of a component
   is already made, and WC of the component is not asked at its pre-event states: in
   `PendingExample` both components satisfy WC and (GP), the pair of roots has the pair capability
   1/2, and at the reachable start state with the human's event pending every pair goal has the
   capability 0 [evaluated]. The start states of the product also include pairs at which a
   component is not at a start state. Corrected: WC at `parFreshStart`, the start states with no
   pending draw and both components at start states (`parA_weak_of_persistent`, false as stated;
   proved if every play of both components ends with a waypoint move, Section 8.5). Read as
   a clause at every start state, WC makes `parA` partial on the Tick domain also under (GP).
4. **`syncProd_isTick` needs no hypothesis on the horizons** (against Section 1.3); it needs the
   round clauses (`RoundClauses`) of both components, since `syncProd` reads their stages, and the
   owners of simultaneous draws matched (`OwnersMatch`) [proved since].
5. **Under the instant reading of ruling 62 the split of Section 3.5 leaves T unchanged in the
   example**: the unsplit wait of 2, read at every unit of time with the time already waited in the
   state, has the inner sum 997/680, that of the split [evaluated]. (M11) is a conflict of the
   reading at start states, which ruling 62 replaces; the invariance in general is by hand.

### 8.4 Choices to revisit (phase 2)

1. The name of the domain (`IsMain`, "the main domain") was a working name (ruling 56); ruling 83
   names it the Tick domain (`IsTick`), and the file names of Section 1 and the namespace
   `SafeAgents.TickExample` follow.
2. Items 2 to 7 of Section 5.3 stand as made there.
3. The weights of new states: a delay gives its new state the weight 1, as `RoundModel.delay`; an
   insertion keeps the old weight on the originals. The original of a state in `insertCopy` is
   `(s, false)` and its copy `(s, true)`; the copy of a state that is not refined is not reached.
4. `parEventTime` outside a joint event is the later of the winner's event time and the other
   component's time, so that a component that is behind moves in no time of the product.
5. `parFreshStart` asks both components to be at start states; a reading at the states reachable
   from the weight's support would avoid the unreachable pairs, not the pending ones (8.3, item 3).
6. The readings are on the general objects with one family of discount rules for all situations
   (`RuleFamily`), fixed with the readings.
7. The counted humans are the record's relevant humans, the list of `IsTick`, and not empty where
   an aggregate is read; the last state of a play counts one unit of time.
8. (R0) is stated at levels C, I, P (at a state and its copy) and L (at the state), with the
   humans' policies transported (`TickModel.insertHumanPolicy`); its part at level T needs the
   image of a play in the refined model, which is not defined.
9. (M11) is stated at level C only, as the inequality it rests on; waits in ℕ are not a domain of
   the trial.

### 8.5 Since (to 25 December 2026)

- *Places.* `TickDomain.lean` is now `SafeAgents/Models/Domains/Tick.lean` and
  `SafeAgents/Power/Axioms/Domains.lean`; the type is in `SafeAgents/Models/Domains/TickModel.lean`,
  the readings in `SafeAgents/Power/Axioms/TickReadings.lean`. The claims on the readings stay in
  `Trial/Power/TickReadings.lean`.
- *Proved as stated in Section 8.2*: `toWorld_isTick`, `addHuman_weak`, `delay_weak`,
  `insertCopy_weak`, `delay_cap`, `insertCopy_cap`, `parA_eventPersistent`, `syncProd_isTick`,
  `FindingC3StatesC1c`, `FindingC4aC3t`.
- *False as stated, each with a disproof and a proved correction* (ruling 112):
  - `parA_isTick` (`not_parAIsTick`); `parA_isTick_reach` asks also `μ (κ j) = j` and has the
    waits 0 or 1 only along the histories from the start states;
  - `parA_weak_of_persistent` (`not_parAWeakOfPersistent`): a component whose play ends with a move
    inside an event blocks the product; `parA_weak_of_persistent_of_waypointEnd` asks that every
    play of both components ends with a waypoint move;
  - `parA_static_cap` (`not_parAStaticCap`): `parA_static_cap_of_carrier` asks that the goal of
    component 1 is in the human's goal set;
  - `parA_decided_cap`, `parA_pair_ge` (`not_parADecidedCap`, `not_parAPairGe`):
    `parA_decided_cap_of_carrier` and `parA_pair_ge_of_carrier` ask both conditions, the second one
    of both goals.
- *The claims.* `TickFirstTheoremGAC` holds emptily (`tickFirstTheoremGAC`), its reading at the
  state where the event ends is proved (`tickFirstTheoremGACEnd`); see (M4). `FindingI6aPowerWC` is
  false (`not_findingI6aPowerWC`), since its sum form does not ask `f` increasing, and proved for
  `f` strictly increasing on `[0, 1]` (`findingI6aPowerWCMono`). `FindingP5aExpWC` is proved
  (`findingP5aExpWC`, `Trial/Power/P5aExpClaims.lean`); `TickZ2` and `TickP8Z` are proved, but hold
  only emptily (`tickZ2`, `tickP8Z`, `Trial/Power/Z2Empty.lean`); they assume the power form of
  the capability (`TickGACPowForm`).
