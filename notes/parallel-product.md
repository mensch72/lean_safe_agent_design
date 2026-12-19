# The independent parallel evolution: specification of plan task 2.19 (b) (draft, 19 December 2026)

Written before the trial file of the step (plan rule 35). The frame is plan task 2.19 with
decision 16, task 2.1 (d) and its Done paragraph, Section 5.3, L4 and L7 with their amendments;
`DECISIONS.md`, rulings 39, 47 and 48; `notes/model-design.md`, Sections 2.5, 2.7, 2.11 and 2.14
(the proposal "The product of plan task 2.19 (b)" is the starting point);
`notes/power-axiomatics.md`, Sections 2 and 6.4; questions E2 and E10 of `notes/questions.md`; the
code `SafeAgents/Core/Fin.lean`, `Core/Wait.lean`, `Trial/Power/Operations.lean`, `Trial/Models/`
and `Trial/README.md`. This note is
phase 1: it contains no Lean file. Marked **[checked]**: elaborated against the code in a private
scratch file in phase 1 (every definition and the type of every statement below; the facts of the
example by the kernel).

**What the step tests.** Two forms with the world time in the state run side by side on one time
axis; a race between their next events decides which moves next and in which component (ruling
47 (c)). Is this product an event game form of the existing core types, with the time in the state
(ruling 48 (b))? Does the core lack anything that the product needs? A missing part is a finding
(Section 2); no change is made.

**Method (ruling 46; plan rule 41).** The product is an operation on models; this note says what
holds of it. Nothing is said about which axioms about it are wanted.

**Words.** Component 1 and 2 are the forms G₁, G₂. A *product state* has the two component states
and a *phase*. A component's *pending draw* is the draw (e, y) of its next event, made and not yet
moved. The *event time* of a draw is the time at which the event it begins happens. A *start state*
has the phase `start` and equal component times.

---

## 1. The step and its file

One trial file, `Trial/Power/Parallel.lean`: the product is an operation on models of the kind of
`Operations.lean` (row `Models/Domains` of plan Section 7.3). It imports `Trial.Models.Humans` only,
not `Operations.lean`, which has `sorry` (through `Sync.lean`) and would keep the file out of the
audit. Statements marked S go to `Trial/Power/ParallelOpen.lean`, which nothing imports. Namespaces
`SafeAgents` and `SafeAgents.ParExample`; the names are proposals.

### 1.1 Declarations

| Proposed name | Type, in words | Mark |
|---|---|---|
| `GameSig.par S₁ S₂ κ` | movers and kinds of S₁; event types `S₁.E ⊕ S₂.E`; information states `S₁.B × S₂.B`; actions `S₁.A ⊕ S₂.A`; owner of `inl e₁` is `S₁.owner e₁`, of `inr e₂` is `κ (S₂.owner e₂)`; menu of `inl e₁` at b is `S₁.menu e₁ b.1` mapped by `inl` (`inr` alike) | def [checked] |
| `ParPhase E₁ X₁ E₂ X₂` | `start`; `last₁ (mid : Bool) (pend : Option (E₂ × X₂))`: component 1 moved last, `mid` if that move did not end an event, `pend` component 2's pending draw; `last₂` alike; with `setLast₁`, `setLast₂` and `shape` (the phase without the pending draw) | def [checked] |
| `ParState S₁ S₂ X₁ X₂` | the structure of `s₁ : X₁`, `s₂ : X₂`, `ph : ParPhase S₁.E X₁ S₂.E X₂` | def [checked] |
| `TimeData S X K` | `t : X → K`, the time at a state; `et : X → S.E → X → K`, the event time of a draw (e, y) from x | def [checked] |
| `EventGameForm.EventTimeAt G c` | **condition 1 of Section 2.5 with the time in the state**: a move that ends an event lands at the event time of its draw, `t dst = et src e y`; after a sub-move every draw from the landing state has that event time | def [checked] |
| `EventGameForm.EventNotEarly G c` | every charged draw from x has `t x ≤ et x e y` | def [checked] |
| `EventGameForm.MatchedOwners G₂ S₁ μ κ` | at every charged draw of G₂ with owner j: `μ (κ j) = j` and `S₁.kind (κ j) = S₂.kind j` | def [checked] |
| `ParState.time c₁ c₂` | `max (t₁ s₁) (t₂ s₂)`: the time of the last product event | def [checked] |
| `parRace c₁ c₂ tie x₁ x₂ p₁ p₂` | the product draw of a race: `inl` with p₂ pending if `et₁ < et₂`, or equal and `tie` says 1; else `inr` with p₁ pending | def [checked] |
| `parOK G₁ G₂ c₁ c₂ x` | **the guard** (Boolean): at `start` equal times; a pending draw is charged by its component's state and not earlier than the product time; every charged draw of the component that draws is not earlier than it | def [checked] |
| `parPre G₁ G₂ c₁ c₂ tie` | the pre-event kernel before the guard (Section 1.2) | def [checked] |
| `parInfo G₁ G₂ μ` | `i, x ↦ (G₁.info i s₁, G₂.info (μ i) s₂)`, the pair along the matching | def [checked] |
| `EventGameForm.par G₁ G₂ c₁ c₂ κ I fixed tie` | **the product**: information `I`; pre-event kernel `parPre` where `parOK`, else none; landing of the moving component, phase set by its flag; law `fixed (time dst − time src)` on moves that end an event, `NoWait.noWait` on sub-moves; flag of the component's draw; rank `rank₁ s₁ + rank₂ s₂` | def [checked] |
| `ParInfoAgrees G₁ G₂ κ I` | `(I (owner e₁) y).1 = G₁.infoAt e₁ s₁`, and for a charged draw (e₂, y₂) of G₂ and `y.s₂ = y₂`, `(I (κ (owner e₂)) y).2 = G₂.infoAt e₂ y₂` | def [checked] |
| `ParInfoBlind I` | `I i y` depends on `y.s₁`, `y.s₂` only | def [checked] |
| `StatePolicy.ReadsNoPending σ` | σ e y depends on `y.s₁`, `y.s₂` and `y.ph.shape` only | def [checked] |
| `parInfo_agrees` | `MatchedOwners` gives `ParInfoAgrees` for `parInfo` | P [checked] |
| `par_isMove_inl`, `_inr` | a product move of component 1 (2) is a move of G₁ (G₂), and the other state is unchanged; under `ParInfoAgrees` | P [checked] |
| `par_rankLaw` | from `G₁.RankLaw`, `G₂.RankLaw` and `ParInfoAgrees` | P |
| `par_wf` | **well-formed** from `G₁.WF`, `G₂.WF`, `ParInfoAgrees`, the kinds of the owners matched, `fixed d` well-formed for `0 ≤ d`, `noWait` well-formed, and `EventTimeAt` of both | P [checked] |
| `par_timeInState` | `TimeInState fixed (ParState.time c₁ c₂)` from `TimeInState` of both (only "a sub-move keeps the time" is used) | P [checked] |
| `par_instantSubmoves` | from `InstantSubmoves` of both and `ParInfoAgrees` | P [checked] |
| `par_hold_inl`, `_inr` | at a move that ends an event of component 1 from a state with `t₂ s₂ ≤ t₁ s₁`, the product's law is G₁'s, under `TimeInState` of G₁ | P [checked] |
| `lift_par_readsNoPending` | under `ParInfoBlind I` the lift of every profile reads no pending draw | P [checked] |
| `Profile.par π₁ π₂` | goal-wise product: `inl e₁` reads `b.1` with π₁, `inr e₂` reads `b.2` with π₂ | def [checked] |
| `Profile.par_legal` | legal (on the menu, probabilities) if both are | P |
| `InfoPolicy.par κ own₁ own₂ τ₁ τ₂`, `liftInfo_par` | product of joint policies as `InfoPolicy.prod`, with no condition on owners (a move is one component's); its lift under `parInfo` is the components' lifts mapped by `inl`, `inr` | def [checked]; P |
| `Meaning.par`, `GoalSet.par` | goals g¹ × g² on product states: a pair of reach goals is attained at the first product waypoint where both hold; pairs of sequences cell by cell; volumes multiply | def [checked] |
| `HumanModel.par μ κ H₁ H₂`, `WorldModel.par` | the record as `HumanModel.prod`; the world model with Ψ₁ × Ψ₂ at the start states | def [checked] |
| `parSplit κ` | the component moves of a product history, as a pair of lists | def [checked] |
| `par_reach_ok` | every state on a history from a start state passes the guard (under `ParInfoAgrees`, `TimeInState`, `InstantSubmoves`, `EventTimeAt`, `EventNotEarly` of both) | S [checked]; attempted |
| `par_split` | **independence**: from a start state, under `Profile.par π₁ π₂`, the law of `parSplit` of the product's histories is the product of the two path laws (denotations), for both values of `tie` | S [checked] |
| `ParExample.*` | Section 1.3 | def, kernel |

### 1.2 The construction

- **Pre-event kernel.** At `start` both components draw (a `bind` of the two kernels) and every pair
  races; a terminal component lets the other run alone. At `last₁ false (some p₂)` component 1
  draws and each draw races p₂; if component 1 is terminal, p₂ moves. At `last₁ true pend`
  component 1 continues its event without a race: the race was decided at its first draw, and no
  event of the other comes between the sub-moves of one event (Section 2.14). At `last₁ false
  none` component 1 runs alone. `last₂` alike. A product draw is `(inl e₁, ⟨y₁, x₂, ph′⟩)`, whose
  phase carries the pending draw for the landing.
- **The time.** Not stored: `ParState.time` is the larger component time. Under `TimeInState` a
  state inside an event carries the time of the previous event of its component, so the component
  that moved last does not carry the product's time while it is inside an event; the maximum does.
- **The guard.** `WF` and `RankLaw` quantify over all states. A phase with a pending draw that its
  component's state does not charge has moves that need not lower the rank, and a pending draw
  earlier than the time gives a negative duration. `parOK` removes the draws there, as `syncProd`
  removes them where the stages differ. `par_reach_ok` says that no state that a play from a start
  state reaches is cut.
- **Laws.** The product reads no law of a component: under `TimeInState` its laws are fixed
  durations from the times, and `par_hold_inl` shows that they agree with the component's where
  that component moved last. It asks of `D` only `NoWait` and the map `fixed` that `TimeInState`
  already takes.

### 1.3 The example `ParExample` (over ℚ)

One human h, kind player, owns every move in both components; the information state is the
component state; the matching is the identity. Component A: `a0 → a1 → a2` with events at the times
1 and 2 (forced action), and `c0 → cL | cR`, where h decides at the time d. Component B: from `b0`
one event of nature at the time u or v, probability 1/2 each (pre-event states `p1`, `p3`), forced.
All laws are fixed durations. Facts, by the kernel **[checked]**:

| Fact | Value |
|---|---|
| `formA_wf`, `formB_wf` | by `wfB` |
| `ex1_tieA` (d, u, v = 1, 1, 3; A first at ties) | histories A, B, A with durations 1, 0, 1 and A, A, B with 1, 1, 1; weight 1/2 each |
| `ex1_tieB` (B first) | B, A, A with 1, 0, 1, and A, A, B with 1, 1, 1 |
| `ex1_pairGoal` (pair goal (a1, b0), weight 1) | 1 with A first, 1/2 with B first |
| `guard_cuts` | a pending draw not charged by `b0`, or earlier than the time, gives no draw |
| `ex2_order` (d, u, v = 1, 1, 1; h observes B, plays L once B has moved) | R with A first, L with B first; under the product profile L in both orders |
| `ex3_clairvoyant` (d, u, v = 2, 3, 4; goal (cL, b1) or (cR, b3)) | `gacMaxOver` 1; each policy that does not read the pending draw 1/2 |

Phase 2 adds the instances of `par_wf` and `par_timeInState` for the example, and checks
`par_split` on ex1 by the kernel.

---

## 2. Relation to existing declarations

**Reused unchanged.** The core: `EventGameForm`, `IsMove`, `WF`, `RankLaw`, `TimeInState`,
`InstantSubmoves`, `NoWait`, `WaitWF`, `lift`, `liftInfo`, `believed`, `pathLawFrom`, `gacMaxOver`,
`FinDist` with `bind`, `map`, `support`, `Charges`. The trial: `HumanModel`, `GoalSet`,
`WorldModel`, `WaitLaw.fixed_wf`, `WaitLaw.none_wf`. From `Operations.lean` the pattern, not the
code: the matching of ruling 39 (movers of the first component, `μ` and `κ`), the information pair
along `μ`, `InfoPolicy.prod`, `HumanModel.prod`, the product weight of `WorldModel.syncProd`.

**Considered and not used.** `GameSig.prod` does not fit: its event types are pairs owned by the
owner of the first, and its actions pairs with the product of the menus, because both components
move at once; here a move is one component's, so event types and actions are sums and the owner of
a move of component 2 is found by `κ`. `syncProd` and `OwnersMatch` belong to that signature.
`GameSig.IsMatching` is not imported: `par_wf` needs only `MatchedOwners`, which `IsMatching` gives
for the players (the movers of other kinds need it as a hypothesis, as for `OwnersMatch`).
`FinDist.prod` is replaced by a `bind`. `ofDraw` and `DrawOnly`: not needed.

**What of the core is missing** (findings for Checkpoint 2; no change made).

1. *For the product as an event game form: nothing.* Every field, `WF`, `TimeInState` and
   `InstantSubmoves` are stated with the existing types, if the tests of Section 3 pass.
2. *The event time.* `TimeInState` gives the time at states, not the event time of a draw; the
   race needs it, so `TimeData.et` and `EventTimeAt` are new (trial). With the measurable
   convention (the time at the pre-event state, `notes/measurable-layer.md`) `et` would be read
   from y for forms whose every event is one move; with sub-moves it cannot be, since a state inside
   an event carries the time of the previous event.
3. *A hidden part of the state.* State policies, `Staged.withChoice` with `gacMaxOver` and
   `gacMinOver`, and `AmbiguityObservesState` read the whole state, and here the state holds the
   future: the state-wise optimum is clairvoyant (`ex3_clairvoyant`: 1 against 1/2), and no
   information map of the type `S₁.B × S₂.B` is injective on states that differ only in the phase.
   The core has no optimum over the state policies that do not read a given part of the state.
   Lifts of profiles and joint policies are fine (`lift_par_readsNoPending`). Ways without a core
   change, not in this step: the maximum over a list of policies that do not read it, or the
   product with the pending draw drawn afresh after every event from its law given its age, which
   has no hidden part but needs conditional laws, so a field.
4. *Global laws.* The guard (Section 1.2) needs decidable equality of K and of the component states.
   The sum of the ranks is a rank only with it (Section 2.14 states it without a condition).
5. *Laws of waiting times.* The product needs no race of laws (plan task 2.19 (a) confirmed): `D`
   is used through `NoWait`, `fixed` and `WaitWF`, and the product adds the hypotheses that `fixed
   d` (d ≥ 0) and `noWait` are well-formed.

---

## 3. The tests

| Test | What phase 2 shows | Passes if | A change of the core is needed if |
|---|---|---|---|
| T1. An event game form | `EventGameForm.par` elaborates **[checked]**; `par_wf`, `par_rankLaw` | proved with the hypotheses listed | a clause of `WF` cannot hold for the product under any guard that keeps the reachable states (`par_reach_ok`) |
| T2. The time in the state | `par_timeInState`, `par_instantSubmoves`, `par_hold_inl`; ex1 durations | proved | `TimeInState` cannot be stated for the product time |
| T3. The race and ties | ex1 (both orders), `ex1_pairGoal`, `ex2_order` | kernel facts | — |
| T4. Independence | `par_split`; checked on ex1 by the kernel | proved, or stays S with the kernel instance | — (an S statement is not a failure) |
| T5. The pending draw | `lift_par_readsNoPending`; `ex3_clairvoyant` | proved; kernel | — (finding 3 of Section 2 is a finding, not a failure of T5) |
| T6. The record | `parInfo_agrees`, `Profile.par_legal`, `liftInfo_par` | proved | — |

---

## 4. Scalars

- **No scalars**: `GameSig.par`, `ParPhase`, `ParState`, `parSplit`.
- **`[Semiring K] [LinearOrder K] [Sub K] [NoWait D]`** and decidable equality of the component
  states: `parRace`, `parOK`, `parPre`, `EventGameForm.par`; `[Zero K]` for the named predicates;
  `[Mul K]` for `GoalSet.par` and `HumanModel.par`.
- **`[Ring K] [LinearOrder K] [IsOrderedRing K]`** (the generic ordered field included), with
  `[WaitWF D]`: every P and S statement. `WorldModel.par` asks `[Ring K]` (the finite family).
- **ℚ**: the example by the kernel, through `Semiring ℚ`, `LinearOrder ℚ` and `Sub ℚ` only, never
  `Field ℚ`. Cost in phase 1: 6.4 s and 6.6 GB, the imports dominating.

---

## 5. Open points

### 5.1 With a working default

| Point | Working default | Source |
|---|---|---|
| Ties | an order of the components, as the argument `tie` on the two draws (example: both constants); a component whose last move did not end an event moves first | Section 2.14 |
| Ties and goals | the product visits the state between two simultaneous events, so a pair goal can depend on the order without observation (`ex1_pairGoal`); kept | consequence of the default |
| The pending draw | read by no information map and no lift; ambiguity movers read no pending draw, so `AmbiguityObservesState` fails, and views that assume it need a version up to the phase (not in this step) | Section 2.14 |
| Movers of the product | those of component 1, along a matching | ruling 39 |
| Goals | pairs g¹ × g², a pair of reach goals attained at the first product waypoint where both hold | plan task 2.19 (b); `Meaning.prod` |
| Policies | goal-wise products (`Profile.par`, `InfoPolicy.par`) | plan task 2.19 (b); `InfoPolicy.prod` |
| Ψ of the product | the product weight, at the start states | `WorldModel.syncProd`; `SyncModel.toWorld` puts the weight at the round states |
| Event time | an argument `et` with `EventTimeAt` | condition 1, Section 2.5 |

### 5.2 Questions without a working default (rule 36)

- **P1. What a mover observes of the other component.** The definition takes the information map
  `I` as an argument and every statement holds for each I with `ParInfoAgrees` (and, where needed,
  `ParInfoBlind`), so nothing is decided. Options: (a) its match's information there, `parInfo`, as
  in the synchronous product; the example uses it; (b) nothing of it; (c) more, such as the other
  component's time. Section 2.14 says that the movers may observe the other component's state at
  its last event and its time, and gives no default.
- **P2. Coarse forms whose duration depends on the action** (ruling 20 (i)). `EventTimeAt` excludes
  them. A product for them would race the end of a running action of one component against the
  other's events, with a pending landing in the state rather than a pending draw. Is it needed?

### 5.3 Choices to revisit (easy to reverse)

1. The file, its imports and the namespaces; `Operations.lean` not imported.
2. The time is derived (`ParState.time`), not stored; a stored copy needs the same guard.
3. The guard as a Boolean on the state rather than a rank built from the landings of the draw.
4. `et` reads the source, the event type and the pre-event state.
5. Sub-moves of the product take `NoWait.noWait`, not the component's law.
6. `tie` reads the two draws only.

---

## 6. What is not in this step

- Part (c): that on models of the first domain with equal horizons the product, sampled at the
  ends of the rounds under product policies, has the law of `syncProd` (every round is a tie;
  with the order, the whole round of component 1, then that of component 2). It needs a sampling
  operation on forms (the macro form of task 2.9 by cells is the nearest), and `syncProd`, in a
  file with `sorry`. Not cheap; not stated.
- Part (d): the composition axioms on the product. They need the capability of a pair goal and the
  axioms of task 2.1 (e), which are not in the library. Not stated.
- The tie as one joint sub-move: event types and actions for pairs (a third summand), defined only
  where the owners of the two draws are matched. The product with fresh draws (Section 2, finding
  3). Optima that do not read the pending draw. Perfect recall and the label condition of the
  product.
- Any change of the core or of other trial files; the entries in `Trial/README.md`, `NAMES.md`
  and the audit.

**Size of phase 2 (estimate).** About 30 declarations and 600 to 800 lines; `par_wf` (case
analysis over the phases, about 150 lines) and `par_reach_ok` (an invariant on the phase, about
150) are the longest; the example about 150 lines. One run of an agent; `par_split` may stay S.

**Main session, at the review (19 December 2026).** Accepted as the specification of phase 2. The
two points P1 and P2 of Section 5 have no working default and are registered as questions C43 (what
a mover of the product observes of the other component) and C44 (a product for coarse forms whose
duration depends on the action) in `notes/questions.md`; the trial takes the information map as an
argument, so it does not answer C43. The correction of finding 4 (the rank of the product is the sum
of the ranks only under the guard) is recorded in `notes/model-design.md` beside the proposal of
task 2.19 (b). Findings 3 (state-wise optima of the product read the pending draw) and 4 go to the
Checkpoint 2 note. Phase 2 writes the Lean file as specified, with no `sorry`, the statements marked
S in a separate open file, and tries to prove `par_reach_ok`; parts (c) and (d) stay out of this
step.

---

## 7. Result (phase 2, 19 December 2026)

**Files.** `Trial/Power/Parallel.lean`, 1489 lines, no `sorry`; it imports `Trial.Models.Humans`
only. `Trial/Power/ParallelOpen.lean`, 47 lines, one `sorry` (`par_split`); nothing imports it.
`Parallel.lean` was checked with `lake env lean` and the options of `scripts/check.sh`: no error,
no warning, 10.2 s, peak 6.7 GB (the imports dominate). The open file was checked joined to
`Parallel.lean` in one scratch file. The laws use only `propext` and `Quot.sound`; the kernel
facts also use `Classical.choice`.

**Proved.**
- The draws: `par_pre_charges`, `parPre_charges_inl`/`_inr` (the case analysis over the phases),
  `parPre_mid₁`/`₂`, `par_draw_inl`/`_inr`, `par_land_inl`/`_inr`, `par_menuAt_inl`/`_inr`.
- The moves: `par_isMove_inl`/`_inr`.
- The laws: `parInfo_agrees`, `par_rankLaw`, `par_wf`, `par_timeInState`, `par_instantSubmoves`,
  `par_hold_inl`/`_inr`, `lift_par_readsNoPending`.
- The guard: `parOK_of_inv`, `parInv_start`, `parInv_of_inl`/`_inr`, `parInv_step` and
  **`par_reach_ok`**. `par_reach_ok` was marked S; it is proved.
- The record: `Profile.par_legal`, `lift_par_inl`/`_inr`, `liftInfo_par_inl`/`_inr`.
- The example: `formA_moves`, `formB_moves`, `formA_eventTime`, `formB_eventTime`, `formA_time`,
  `formB_time`, and the instances `prodF_wf` (from `par_wf`) and `prodF_timeInState` (from
  `par_timeInState`).

**Open.** `par_split` (independence) stays S. A proof needs a coupling by induction on the fuel,
over the states that satisfy `ParInv`. A component with a pending draw contributes the
continuation of that draw (policy, landing, then the path law). Binds of independent laws must
commute in the denotation. The route is in the header of `ParallelOpen.lean`; its size is
estimated at 300 to 500 lines. The kernel checks the statement on ex1 for both orders at ties
(`ex1_split`).

**Kernel facts** (all as in Section 1.3):
- `ex1_tieA`: histories A, B, A with durations 1, 0, 1, and A, A, B with 1, 1, 1; weight 1/2
  each.
- `ex1_tieB`: B, A, A and A, A, B, with the same durations.
- `ex1_pairGoal`: 1 with A first, 1/2 with B first.
- `guard_cuts`: no draw at a pending draw that is not charged or is earlier than the time; one
  draw at a valid one.
- `ex2_order`: R with A first, L with B first; under the product profile L in both orders.
- `ex3_clairvoyant`: `gacMaxOver` 1; each policy that does not read the pending draw 1/2.
- `ex1_split`: the two denotations are equal for both orders.

**Findings beyond the specification.**
1. *The invariant of the reachable states* (`ParInv`) carries one fact that the guard does not
   check. Inside an event of one component, its draws are not later than the other component's
   pending draw: the race was decided at the first draw of the event, and `EventTimeAt` keeps
   the event time through the sub-moves. `par_reach_ok` needs neither `InstantSubmoves` nor more
   of `TimeInState` than "a sub-move keeps the time".
2. *A component that ends inside an event stops the product.* At `last₁ true pend` with
   component 1 terminal there is no draw, so component 2's pending draw is lost. The product is
   still well-formed. `par_split` needs `WaypointBeforeEnd` of both components. Handing over to
   the pending draw there would move that hypothesis to `par_instantSubmoves` instead.
3. *Independence needs commutative scalars.* The product interleaves the weights of the two
   components, so `par_split` is stated over `CommRing K`. The proved statements need only
   `[Ring K] [LinearOrder K]`, with `[IsOrderedRing K]` and `[WaitWF D]` where `WF` is involved.
4. *The lift of a product of joint policies needs the matching of the players of component 2*
   (`μ (κ j) = j`, kinds equal), as `liftInfo_syncProd` does through `IsMatching`.
   `InfoPolicy.par` itself has no condition on owners, as specified.
5. *Size.* The file has 1489 lines against the estimate of 600 to 800. The two components are
   treated by symmetric pairs of lemmas: the signature is not symmetric (the movers are
   component 1's), so a symmetry argument would cost more than the duplication. The case
   analysis over the phases takes about 80 lines per component.

**Deviations from the specification, with reasons.**
- `par_isMove_inl`/`_inr` give the action as `∃ a₁, m.a = inl a₁` rather than taking it as a
  hypothesis. They also say that the pre-event state keeps the other component's state, and give
  the phase of the landing. All later proofs use this form.
- `par_hold_inl`/`_inr` also take `EventTimeAt` of the component. Without it the landing time
  could be earlier than the other component's time.
- `par_reach_ok` drops `InstantSubmoves`, which it does not need.
- `par_split` adds `WaypointBeforeEnd` of both (finding 2) and `CommRing K` (finding 3). It drops
  the legality of the profiles: weights enter both sides alike.
- Not in Section 1.1, added as tools: `ParWins` (the race as a proposition), `parWp`, `par_hold`
  and the lemmas of the draws. `liftInfo_par` is split into `_inl` and `_inr`.
  `Profile.par` needs no `[Zero K]`.
- `GameSig.par` is reducible, so that rewriting works across `(S₁.par S₂ κ).E` and
  `S₁.E ⊕ S₂.E`.
- The time laws of the example are proved by listing the moves (`formA_moves`, `formB_moves`),
  not by the kernel: laws of waiting times have no decidable equality.

**For the main session.**
- Enter the two files in `Trial/README.md`, `NAMES.md` and the audit.
- Decide whether `par_split` is worth a step of its own.
- Decide whether the product should hand over to the pending draw where a component ends inside
  an event (finding 2).

**Main session, at the review of phase 2 (19 December 2026).** Accepted. `Parallel.lean` is entered
in the audit and `Trial/README.md`. The deviations are accepted; `par_reach_ok`, marked S, is
proved. `par_split` drops the legality of the profiles; if a proof needs it, it is added (no claim
rests on the statement). Finding 2 is registered as question D27 with the trial's definition (the
product stops) as its default; the proof of `par_split` is left for part (c), before task 3.8 (plan
task 2.19, Done (b)). Findings 2 and 3 go to the Checkpoint 2 note beside findings 3 and 4 of
Section 2.

---

## 8. The proof of `par_split`: the statement corrected (19 December 2026)

**Result.** As first written, `par_split` assumed nothing of the profiles (Section 7, deviations:
"It drops the legality of the profiles"). It is false so: `Trial/Power/ParallelCounter.lean`
proves `ParSplitCounter.not_parSplitNoMenu`, where `ParSplitNoMenu` is that statement as a
proposition, binder for binder (checked: `@par_split` had this type). A landing after an action
off the menu is no move of the form, so the rank law does not bound it; a component's path law is
cut at its own rank, the product's at the sum of the ranks, so the product lets one component make
more moves than its own path law does.

**The instance** (over ℚ, by the kernel). One mover, one event type, one information state;
actions `Bool` with the menu `[true]`. From the state `false` one event at the time 1: `true`
lands at `true` (terminal, rank 0), `false` lands at `false` again (rank 1). The product of the
form with itself (`κ = id`, `parInfo`, component 1 first at ties) from `false`, `false`, under the
profile that plays `false` (a probability at every label; only the menu clause of `Profile.Legal`
fails); every other hypothesis holds. The product gives `([mv, mv], [])` with weight 1 (component
1 moves twice), the product of the path laws `([mv], [mv])` with weight 1 (`lhs_entries`,
`rhs_entries`). Under the profile on the menu the two sides agree (`split_on`). The file has 183
lines, no `sorry`; check 5.6 s, peak 6.4 GB.

**The correction.** `par_split` now asks the profiles on the menu, `π₁.OnMenu` and `π₂.OnMenu`
(implied by `Profile.Legal`), as the review of Section 7 provided ("if a proof needs it, it is
added"). No claim rested on the statement. A route of the proof with these hypotheses is worked
out on paper, not in Lean (private progress file of the step): induction on the product's fuel
over the reachable states, the law at a state as a pairing of one law per component (its path
law, or the continuation of its pending draw), binds of independent laws commuting in the
denotation. It uses no more of the profiles than `OnMenu`, and not `InstantSubmoves`; it needs a
fuel lemma (with `WF` and a state policy on the menu, the path law is the same for every fuel at
least the rank), a candidate for the core, and the commutation of independent binds
(commutative scalars).

**Main session, at the review (19 December 2026).** The counterexample is checked again against
the statement as first written (a scratch file importing `ParallelOpen.lean`:
`example : ParSplitNoMenu := @par_split` elaborates; axioms `propext`, `Classical.choice`,
`Quot.sound`). `ParallelCounter.lean` is in the audit; gate GATE-OK (1498 `SafeAgents`, 5700
`Trial` declarations). The review of Section 7 missed that dropping legality makes the rank law
unusable on one side; the checkpoint note has an addendum.

---

## 9. Result of the proof of `par_split` (19 December 2026)

**Proved.** `par_split` with the profiles on the menu (the statement of Section 8), in
`Trial/Power/ParallelSplit.lean`: 783 lines, no `sorry`, no warning; checked with
`scripts/check.sh` in 6.2 s, peak 6.4 GB (the imports dominate). Axioms: `propext`,
`Classical.choice`, `Quot.sound`. `Trial/Power/ParallelOpen.lean` is deleted.

**Route** (as planned in Section 8). Induction on the product's fuel, at least the sum of the
ranks, over the reachable states (`ParInv` of `Parallel.lean`, and `ParMid`: inside an event a
component is not terminal). The law of the remaining component moves at a product state is a
pairing of one law per component (`parLaw`): its path law, or the continuation of its pending
draw (`contLaw`: policy, landing, then the path law) where the other component moved last. One
step (`parStep`) is a draw of one component (`parStep_inl`, `parStep_inr`) or a race
(`parStep_race`: both outcomes give the pair of continuations); `parLaw_step` takes the phases one
by one, `parLaw_terminal` the terminal states; `par_split_fuel` is the induction.

**Candidates for the core** (a section of their own in the file; nothing about the product):
`Meas.bind_comm` (binds of independent measures commute; commutative scalars); the pairing
`Meas.pair` with its laws; `Meas.map_bind`, `bind_map`, `map_pure`, `bind_congr`; the fuel lemma
`EventGameForm.pathLaw_toFinsupp_of_rank_le` (under `WF` and a state policy on the menu, the path
law is the same for every fuel at least the rank), which needs that a state of rank 0 is terminal
(`isTerminal_of_rank_eq_zero`, from `exists_isMove`: a non-terminal state of a well-formed form
has a move, with no policy), so a non-trivial ring (`par_split` treats the trivial ring apart:
both sides are equal there); `pathLawFrom_toFinsupp_unfold` (from a non-terminal state the path
law is a draw, then `contLaw`); `moveLaw_bind_toFinsupp`, `pathLaw_of_terminal`, `lift_onMenu`,
and three facts about empty weighted lists.

**Findings.**
1. `InstantSubmoves` of the components is not used (the hypotheses stay, named `_hi₁`, `_hi₂`;
   rule 37). Every other hypothesis is used: `TimeInState`, `EventTimeAt`, `EventNotEarly` and
   the equal start times only through `ParInv` (the guard cuts no reachable state);
   `WaypointBeforeEnd` for `ParMid` (question D27: on such forms the two options agree); `WF` of
   both for the fuel lemma; `ParInfoAgrees` for the lifts and the rank law; `OnMenu` for the rank
   law along charged moves.
2. Of the profiles only `OnMenu` is used, not the probability clause; nothing of the order at
   ties.
3. The core lacks the fuel lemma and `Meas.bind_comm`; both are general and short (candidates for
   a second batch; none is made).

**Main session, at the review (19 December 2026).** Accepted. Checked again: a scratch copy that
imported the open file elaborated `example : type_of% @par_split := @par_split'` (the name
while both existed); axioms as above. The theorem is renamed `par_split`, `ParallelOpen.lean`
deleted, `ParallelSplit.lean` entered in the audit and `Trial/README.md`. Gate: GATE-OK (1498
`SafeAgents`, 5789 `Trial` declarations), 50 s. Parts (c) and (d) of task 2.19 remain, before
task 3.8.
