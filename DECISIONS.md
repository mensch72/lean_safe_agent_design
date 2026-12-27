# Decisions register

The short register of decisions and representation choices is Section 6 of `plan.md` (6.1 design
decisions, 6.2 Lean representation choices). This file holds the long form of the representation
choices fixed in Stage 0 (task 0.5): for each, the decision, the evidence, the alternatives
rejected, the cost and risk, and the observation that would refute it, with the trial that tests it.
The plan is authoritative; where the two differ, correct this file. The design decisions (plan
Section 6.1, decisions 1 to 17; 16 and 17 were added with plan Version 3) are recorded in the plan
only. Section 5 records the user's rulings 12 to 43 (4 to 10 December 2026), as plan Section 9.3
asks. A choice that the rulings change carries a paragraph "Amendment", as in the plan; the Lean
files were changed in steps 2 to 9 of the batch that applies `notes/model-design.md` (its Section
10.4), on 9 and 10 December 2026.

The choices are implemented by the compiled sketch, which since Stage 1 is the main library
(`SafeAgents/`; the tree view stays in `Trial/CoreSketch/Views.lean`; Lean and Mathlib `v4.36.0`).
They were fixed by comparing three independent compiled proposals, reviewed against the constraints
listed in Section 4 below, then by a compiled comparison of three carriers of finite distributions
on one test set (weighted lists with a setoid, a computable quotient of lists, Mathlib's finitely
supported functions). Measured times are single runs on a shared machine.

Items L8 (versions and dependencies), L9 (beliefs after events of probability zero) and L17 (file
format) are recorded in plan Section 6.2 only.

An entry keeps the file names of its time. If a file of `Trial/` that it names no longer exists, it
is in `SafeAgents/` under the same path (since merge batch 75, 26 December 2026; three have another
name: `Trial/Basics.lean` is `SafeAgents/Models/Basics.lean`, `Trial/Models/Inputs.lean` is
`SafeAgents/Power/Inputs.lean`, `Trial/Power/LPBellman.lean` is
`SafeAgents/Power/LPBellmanPaper.lean`), or it was deleted (`Trial/REGISTER.md` says so). A
definition or theorem is found by its name.

## 1. Representation choices L1 to L7 and L10 to L16

### L1. Finite distributions: `α →₀ K` is the reference, the weighted list is the data

Decision. Two layers. The reference is `Meas K α := α →₀ K` (Mathlib's `Finsupp`), with kernels
`Kern K α β := α → Meas K β`; every statement about measures, kernels, the solver, lumping and
elimination is made there, and equality is `=`. The data and computing form is the weighted list
`FinDist K α` (`entries : List (α × K)`): the fields of a model, the profiles and every kernel
derived from them are lists. `FinDist.toFinsupp` is the denotation; it commutes with `pure`,
`bind`, `map`, `reweight`, `filter`, `add`, `mapK` (one agreement lemma each), and `expect`, `mass`
of a list are those of its denotation (`expect_toFinsupp`, `mass_toFinsupp`). No theorem of the
theory states an equality between lists (four identities for the change of scalars are kept as
tools: `mapK_bind`, `mapK_map`, `mapK_reweight`, `moveLawAt_mapK`); an equation between kernels
of a model is an equation between denotations, decided on listed points by `equivB`
(`equivB_iff`).

Evidence.
- C36. The setoid variant (lists with a setoid): `≈` is not `=`; ten congruence lemmas (five
  operations, three evaluators, two laws), the laws had to be stated three times, and `≈` needed its
  own checker; verdict of that variant itself: partly met, costs grow with every operation. The
  quotient and `Finsupp` variants: true equality; the one-step equation of the eliminated kernel
  fell from 26 to 30 proof lines (list design) to 1 or 2.
- C37. The `Finsupp` variant: T1, T2, T3, T5 have 3 proof lines each, with no `List.` lemma in the
  reference files. Here: `Meas.lean` (256 lines) and `Linear.lean` (343 lines) contain no `List.`
  lemma (text search) and compiled at the first attempt; list inductions are confined to five proofs
  in `Dist.lean`.
- C35. All three variants kept lists as the data of a model and evaluated models on `ℕ`, `ℕ × Bool`
  and `List Bool`. Here: a ladder on `ℕ × Bool` with 1,026 states and 2^512 paths is solved by the
  table evaluator in 2.36 s of kernel time (L15).
- All three variants, and all three reviews, recommend the same split: an extensional type for the
  theory, lists for data and evaluation, agreement lemmas between them (plan Section 8.1, rule 2).

Rejected.
- The list alone (round 1): no extensionality; a list-only core cost two to three times the proof
  length on game-level lemmas (design review); elimination had to be stated through expectations.
- Lists with a setoid (the setoid variant): see C36 above; its own recommendation is the split
  chosen here.
- The computable quotient of lists (the quotient variant): true equality and still computable, but
  each operation out of the quotient needs an invariance proof (seven list lemmas, about 40 lines),
  the module instances had to be written by hand (16 lines), there is no decidable equality, the
  support comes back as a `Finset` whose sorted list does not reduce in the kernel, and the name
  collides with Mathlib's `Dist`. With lists as the data of a model, its one advantage over `α →₀ K`
  (a computable semantic type) is not used: examples evaluate the lists.
- A function `α → K` on a `Fintype`: excluded by C35.

Cost and risk. Six operations and three laws exist on both layers; a kernel that is defined by a
recursion and must also evaluate exists twice, with an agreement lemma through `rankFix_rel`
(shown for the first-arrival kernel: `elimKernelL_toFinsupp`, 8 proof lines, no law). The laws
of the data are entry-level; they imply the laws of the denotation (`IsProb.toFinsupp`,
`RankDecreasingL.toKern`), the converse is false when listed weights of opposite sign cancel and
is proved only for the support under non-negativity (`mem_support_toFinsupp_iff`). Reference
definitions do not evaluate: every value of an example passes through an agreement lemma.

Refuted if: in Stage 2 the hierarchy trial (a two-level model with at least 30 fine states;
exact lumping `∀ x, Meas.map p (k.toKern x) = k'.toKern (p x)` and elimination in two orders,
`elimKernel_trans`) needs, for more than two recursively defined kernels, a second list copy
whose agreement lemma is longer than about ten lines or needs a law; or if the belief trial of
the assistance strand needs measures as components of states that must be compared and
evaluated (lists make equal beliefs unequal states, `α →₀ K` does not evaluate). Either
observation favours the computable quotient of the quotient variant as the semantic type.

### L2. States and carriers: parameters, universe `Type`

Decision. `X`, `Rate`, `K` are parameters of `EventGameForm`; movers, event types, information
states and actions are fields of a signature `GameSig`, which is a parameter. Everything is in
`Type`. States are opaque (F5); pre-event states have the type `X` of states (no second type). `X`
needs no `Fintype`, no enumeration and no decidable equality in any definition or theorem of the
theory; decidable equality on `X` is asked for by evaluators, checkers and the view, an enumeration
only by the checkers `wfB`, `legalB` and `rankDecreasingB`.

Reasons. C35; the layout of `GTree S O K`; two models can share states or a signature; no
universe argument has to be given by hand (C17).

Rejected. `X` a `Fintype` (plan L2; C35, C16). All carriers as type parameters: eight parameters
in every statement. A second type of pre-event states: every component of the state would be
given twice (design review).

Risk. `wfB` needs `Enum X`; on a state type without an enumeration `WF` must be proved by hand
(the table evaluator needs no such proof, L15).

Refuted if: a Stage 2 model with thousands of states (C35) cannot state or check `WF` at
acceptable cost; trial: a model with states `List Bool` or histories, `WF` proved by hand, and a
checker of `WF` restricted to a list of reachable states.

Amendment (approved in rulings 1 and 7; recorded with the batch of 9 and 10 December 2026): `Rate`
is no longer a parameter of the game form, which becomes `EventGameForm S X K`; a discount rate is a
parameter of a metric (rulings 2 and 27; plan Section 6.2, L2; `notes/model-design.md`, Section
2.12).

### L3. Actions and availability: one action type, menus on labels

Decision. One action type `A` and one type `B` of information states for all movers.
Availability is `menu : E → B → List A`, a function of the event type and the owner's
information state, in the signature. Goals and contributions that refer to actions are
functions of whole moves (`Move`, a structure with named fields). `GameSig.withMemory` builds
the signature whose actions carry a memory to be written (C33).

Reasons. C1: a policy on information states is well defined by typing. C6: no casts
(mover-indexed families needed `h ▸ a` in a goal on the robot's actions and blocked `rw` in a
review's test).

Rejected. `A : M → Type`, `A : E → Type`; availability per pre-event state plus a law.

Risk. Weak typing: only `Legal` excludes weight on another mover's actions; a memory-writing
rule changes the action type of every mover.

Refuted if: the Stage 2 trial with three or more agents, beliefs and a memory-writing rule
(assistance game on `S.withMemory`) needs injections or case splits on the action type in more
than a few statements.

### L4. Rates: undiscounted kernel and discount weights

Decision. `pre : X → FinDist K (E × X)` is the undiscounted pre-event kernel. `disc : Rate → X →
E → X → K` is a discount weight in [0, 1] per draw; `preAt ω = pre · disc ω`. `occ` is kept with
non-negativity as its only law. `land` is rate-free. `Rate` is opaque. A state is terminal when
no pre-event draw is listed (`isTerminal`; for a well-formed form the same as no outgoing mass).

Reasons. C8: the path law needs the undiscounted kernel, and normalisation holds only there.
The terminal test needs no decidable equality on `K` and is unchanged by any change of scalars.

Rejected. One discounted kernel per rate with a zero rate (two more laws; division).
`isTerminal` through the computable support (round 1): needs `DecidableEq K` in every metric.

Risk. A rate cannot put weight outside the support of the undiscounted kernel. A model that
lists a draw of weight zero at a terminal state is not well-formed. `occ` is read by no
definition. `InstantSubmoves` is outside `WF`.

Per-agent rates and random holding times (checked 3 December 2026). Different agents' discount rates
(ω_h for each human, ω_r for each robot) are different values of the opaque `Rate`; each agent's
metric uses its own R^ω, and the model must supply `disc` at every rate a metric uses. The weight
of a draw is the conditional expectation d^ω(x; e, y) = E[e^{−ωτ} | x, e, y] of the holding time τ,
which is exact for every linear metric with one rate, provided τ affects the future only through
(e, y) (otherwise τ belongs in the pre-event state). Three limits follow:
- *Products of discounts within one step.* For random τ and a, b > 0, E[e^{−(a+b)τ}] ≥ E[e^{−aτ}] ·
  E[e^{−bτ}] (both factors decrease in τ, so Chebyshev's association inequality applies), with
  equality in general only for deterministic τ, so d^{a+b} is not determined by d^a and d^b. The
  moment recursion of LP with an integer ρ ≥ 2 needs d^{jω_r} for j = 1, …, ρ; the model must then
  list these rates itself, since `Rate` has no arithmetic. With deterministic holding times
  (synchronous rounds) d^{jω} = (d^ω)^j; this is to be a named property of a model,
  `DeterministicHolding`, like `InstantSubmoves`, not a law. ρ ≠ 1 is expected to be rare: ρ = 1,
  for which LP is linear, is the default (the user's statement, 3 December 2026), so the gap matters
  only for the rare models with ρ ≥ 2 and random holding times.
- *Running rewards over the holding time.* The weight E[∫₀^τ e^{−ωt} dt] is not determined by d^ω
  (for ω = 0 it is E[τ]). This is why `occ` is stored separately; with random τ no law can relate
  `occ` to `pre` and `disc` without the law of τ, so the absence of such a law is unavoidable.
- *Exponential discounting only.* Hyperbolic or quasi-hyperbolic discounting is not time-consistent
  and would need the elapsed time in the state, which the finite layer does not record.

Refuted if: a Stage 2 trial (trajectory power with holding times) needs a rate that changes the
support, or reads `occ` in a way that needs a law relating it to `pre` and `disc`; trial: the
discounted occupation measure as `linSolve` with values in `Meas K X` against the field `occ`. Also
refuted if a metric that is needed often (not only LP with ρ ≥ 2) multiplies discounts of several
rates within one step, so that listing the combined rates in each model becomes a burden; then
`Rate` would get an additive structure and `disc` a law for sums of rates under
`DeterministicHolding`.

Amendment (approved in rulings 1, 2, 7, 16, 20 and 38; recorded with the batch of 9 and 10 December
2026): the choice is replaced (plan Section 6.2, L4). A world model stores the undiscounted
pre-event kernel R⁰ (`pre`) and, for every move, the law of its waiting time (`hold : Move S X →
WaitLaw K`); no discount weight (`disc`, `preAt`) and no occupation kernel (`occ`). The law is a
finite mixture of finite sequences of pieces: a fixed duration d ≥ 0, a clock of a rate, or a clock
cut off before a time d, with a survival probability (`WaitPiece`, `SafeAgents/Core/Wait.lean`). A
duration is a number of the field that is not negative; no model has a time unit, and a fixed
duration is not a whole number of anything (ruling 38). Discounting is the metric's: the machinery
takes from the metric what its rate rule and the laws give, and at a step where the metric's formula
has an input (ruling 16) a contribution and a landing kernel (`notes/model-design.md`, Sections 2.5
to 2.7 and 7.2). A metric may have a rate for each human and rates that depend on the state (ruling
27). The paragraph on per-agent rates above therefore describes weights that no model stores any
more: the model lists no rate, and the weights at the rates jω_r that LP with ρ ≥ 2 needs are
computed by the metric from the laws. The standard weight of a metric with the rate ω is
`WaitLaw.discount ω χ`, with the metric's factor function χ, where χ d stands for e^(−ωd); over the
real numbers χ is determined by the rate (`expFactor`, `Trial/Models/Discount.lean`). The tests of
"Refuted if" concern `Rate`, `disc` and `occ` and lapse with them; so does core-design question 6
(Section 3).

Open (`notes/model-design.md`, Section 11.1, items 1, 2, 9 and 10): where the duration of an event
sits, how the machinery takes the discount, whether durations get a type of their own, and where the
discount sits. Working defaults: on the move that ends the event; a weight for each move, which the
metric computes from the law of the move; durations in the field of the values; the discount the
metric's rule for each person and state (`DiscountRule`), with the factor function given beside the
rate where the scalars have no exponential.

### L5. Values: module-valued linear solver over a semiring, on the reference layer

Decision. `linSolve rank c k : X → V` for `k : Kern K X X`, `[Semiring K] [AddCommMonoid V]
[Module K V]`, an instance of the recursion on the rank (L12). Rank law `RankDecreasing` on the
support of the kernel. Proved: defining equation, uniqueness, independence of the rank function,
additivity, homogeneity, monotonicity (values in an ordered module; in the constant), transfer
along a semilinear map, exact lumping as an equation, elimination as an equation between
solutions (`elimination`, on the retained subtype `elimination_subtype`), rank law of the
eliminated kernel, transitivity as an equation between kernels (`elimKernel_trans`).
Homogeneity, monotonicity and transfer need no rank law (`rankFix_rel`).

Reasons. C12, F10, C36, C37.

Rejected. Matrices and an inverse of I − K (ring, `Fintype`, no evaluation). The solver on lists
as the reference (round 1).

Risk. `linSolve` does not evaluate; see L15. Monotonicity in the kernel, non-negativity of the
solution and transitivity for the constant `elimConst` are not written.

Refuted if: a Stage 2 metric is not of the form `V = c + K V` with a rank law but needs a fixed
point without termination (excluded by F3) or a kernel whose support is not finite; trial: the
long-term power recursion for ρ = 1 (`BellmanLP` in a Stage 0 trial file).

### L6. Labels and meaning maps: above the core, both goal types with semantics

Decision. `Meaning X = reach (X → Bool) | waypoints (List (X → Bool))`; `GoalSpec Γ X K` with
`meaning` and `weight : Γ → K`; `GoalPolicy`, `AimPolicy` (aiming map). The game form does not
mention goals. `gac` (reach goal: first hit at a waypoint move, 1 on the goal) and `seqCap`
(waypoint sequence: a linear system on pairs of a state and the number of cells passed, the
human aiming at the next cell) are linear metrics with a continuation value read at terminal
states only; `capability` maps a meaning to its metric.

Reasons. F9, C19, C22, C10. The core stays unchanged when goal types are added.

Rejected. Goals as sets of complete histories (C19). Goal components in the state record (F5).
Remaining cells as part of the state of `seqCap` (round 1 probe): functions have no decidable
equality, so the table evaluator could not be used; the index can.

Risk. Joint policies for goal profiles (C21) are not represented. Whether landing in the goal
after a sub-move counts is fixed as "no".

Refuted if: the Stage 2 trial of trajectory power needs a waypoint-sequence metric that is not a
linear system on `X × ℕ` (for example cells that depend on the path), or the EMPO trial needs
joint goal-conditioned policies that a correlating chance move cannot encode.

Amendment (approved in rulings 3, 8, 19 and 21; recorded with the batch of 9 and 10 December 2026):
`GoalSpec` with its `weight` becomes `GoalFamily` (carrier, meaning, aims), common to the strand
libraries, and `GoalSet` adds the volume, for the kinds of goals that have one. The believed
behaviour is joint and indexed by aim labels; the aiming map is believed behaviour, a field of the
modeller's record, and no argument of a metric. `GoalPolicy` and `AimPolicy` go, and `seqKernel` and
`seqCap` take legs (plan Section 6.2, L6; `notes/model-design.md`, Sections 5.1 to 5.3 and 5.7). The
risk on joint policies for goal profiles (C21) and the second test of "Refuted if" lapse: the policy
for a profile of goals is no datum (ruling 22), and the believed behaviours are joint without a
chance move (rulings 4 and 12).

Amendment (ruling 40, 10 December 2026; met in step 8 of the batch): nothing uses `GoalSpec`,
`GoalPolicy`, `AimPolicy` and the `capability` built on the last any more, but they are still in
`SafeAgents/Metrics/Goals.lean`, and the note of Checkpoint 1 cites `capability_mapK`. They stay
until the move of task 2.18, which splits that file (the user: "2 keep"). Nothing new is built on
them.

Open (`notes/model-design.md`, Section 11.1, items 5, 7 and 13): how the record serves goals of
every kind, how the boundary values of a sequence goal are represented, and the carrier of a goal
family. Working defaults: a record generic in the type of its goal families; a function of the state
and the number of cells passed; a predicate.

### L7. Laws as predicates on the data, with checkers

Decision. No law is in a type. Laws of a model are stated on its data with the proposition
`FinDist.Charges d a` ("`a` is listed with a non-zero weight"), which needs no decidable equality;
`EventGameForm.WF` has eight clauses (plan Appendix A), each about charged draws only. The laws of
`WF` and of profiles have Boolean checkers with agreement lemmas (finding 7 of Section 3a):
`wfB_iff`, `legalB_iff`, `isProbB_iff`, `rankDecreasingB_iff`, `noAbsentMindednessB_iff`, and
`mem_histories` for the list of histories. Outside `WF`, by name: `NoAbsentMindedness who x₀`,
`PerfectRecall`, `TreeShaped`, `InstantSubmoves`, `WaypointBeforeEnd`, `Profile.Legal`.
`NoAbsentMindedness` is restricted to the labels that become decision nodes of the view: moves of
the players in `who` with at least two actions; nothing is asked of chance, the ambiguity agent,
forced moves or closed players.

Reasons. F8, C3, C9. `DecidableEq K` is needed by checkers and evaluators only, and comes from
the order where a lemma has one.

Rejected. Laws through the computable `support` (round 1): two routes to `DecidableEq K`. Laws
on the denotation only: the checkers would be sound but not complete. Recall inside `WF`.

Risk. `WF` is a law of the presentation: two models with equal denotations can differ in `WF`
(cancelling entries). Theorems carry `hG : G.WF` or `hG : G.RankLaw` and `hπ : π.Legal` or
`hπ : π.OnMenu`.

Refuted if: a Stage 2 construction produces models by operations that create cancelling or
zero-weight entries (for example a difference of kernels), so that entry-level `WF` fails for a
model whose denotation is lawful; trial: the eliminated model of the hierarchy trial as an
`EventGameForm`.

Amendment (approved in ruling 1; recorded with the batch of 9 and 10 December 2026): the clauses of
`WF` on discount weights and on occupation weights go, and one comes: the law of the waiting time of
every move is well formed (`WF.hold_wf`). The laws of the modeller's record of the other players are
stated relative to a game form (plan Section 6.2, L7; `notes/model-design.md`, Sections 2.12 and
6.2). `InstantSubmoves` is restated on `hold`: a move that does not end an event takes no time, and
nothing happens between the sub-moves of one event; whether it is a clause of `WF` stays core-design
question 7.

### L10. Mover kinds

Decision. `Kind = player | chance | ambiguity`, `GameSig.kind : M → Kind`; the owner of a move is
`owner : E → M`. Any number of movers of each kind. Chance has one action (`chance_forced`) and
therefore the trivial policy. The ambiguity agent is an ordinary mover whose actions select the
landing distribution (F6).

Reasons. C5; F2; views and bridges branch on the kind.

Rejected. A sum type `Mover I` with exactly one chance mover and one ambiguity agent.

Risk. Resolutions of ambiguity are per true state here (named predicate
`AmbiguityObservesState`: the information map of every ambiguity mover is injective) and per node
in the responsibility library (C7). They agree on tree-shaped models and, to be proved by backward
induction on the rank, for one likelihood of an event determined by states under fixed policies of
the others; for history-dependent quantities only bounds hold.

Refuted if: the Stage 2 trial on a model that is not tree-shaped shows that minima over
per-state resolutions and over per-history resolutions differ for a quantity the responsibility
strand needs exactly; trial: `gacMinOver` against the minimum over `Res` of the tree view.

### L11. Policies and profiles

Decision. `Profile S K := S.E → S.B → FinDist K S.A`, read at the label `(e, b)`.
`Profile.update π i σ` varies one mover, `updateGroup` a group. `Legal`: at every label only
menu actions are charged (`OnMenu`), and where the menu is not empty the policy is a
probability. Every signature has a legal profile (`Profile.first_legal`, `exists_legal`).

Reasons. F4, C2. `OnMenu` at every label makes the linear staged recursion local
(`Staged.linear_local`), which round 1 could not prove (the checker's counterexample).

Rejected. `M → B → FinDist K A` (cannot tell event types apart). `Legal` only where the menu is
not empty (round 1): not enough for locality. A probability at every label: no legal profile
when a menu is empty.

Risk. A policy of one mover is not a type of its own. A state-dependent rule (decision 13) is a
profile only if it depends on the state through the information map.

Refuted if: the Stage 2 trial of decision 13 needs robot rules that are not measurable in the
information state and cannot be treated under full observation; trial: `powerLawStaged`
(a Stage 0 trial file) with a predicate "the rule factors through `info`".

Amendment (approved in rulings 3, 4 and 12; recorded with the batch of 9 and 10 December 2026):
`Profile` stays, for the modeller's own policy and for individual policies. The machinery is defined
on state policies (`StatePolicy`, to which a profile lifts), and the believed behaviour has a type
of its own, a joint policy that reads the tuple of the information states of the believed players
(`InfoPolicy`, lifted by `liftInfo`). Core-design question 8 lapses (plan Section 6.2, L11;
`notes/model-design.md`, Section 3).

Open (`notes/model-design.md`, Section 11.1, items 3 and 4): where a state policy or a believed
policy must be legal, and the conditional laws of a joint policy at prefixes of mass 0. Working
defaults: at the draws of the form only (`LegalAtDraws`); the law of that entry alone.

### L12. The recursion on the rank and the staged structure of a move

Decision. `rankRec F bot n x` recurses on a fuel; `rankFix rank F bot x` uses fuel `rank x + 1`.
Under `RankLocal` it is the unique solution of `v x = F x v`; `rankFix_rel` transports relations
without a rank law. `Staged G β γ δ` has one combinator per stage (`draw`, `act`, `land`) and
three value types (states, state–action pairs, pending moves). `Staged.Local` gives the
defining equation from the rank law alone. Instances, each with locality proved:
`Staged.linear` (equal to the linear metric for commutative `K`, `linear_value`),
`withChoice who min` or `max` (`withChoice_local`), `hullStaged` (`hullStaged_local`).

Reasons. C28 to C31.

Rejected. A collapsed one-step kernel only. A masked `rankFix` that shows the operator only
values of lower rank (proposal B): the equation would hold without hypothesis, but for the
masked operator; locality is proved once per instance instead.

Risk. `withChoice` gives the value of an optimiser who sees the state (C29). `linear_value`
needs commutative scalars.

Refuted if: a Stage 2 stage operator (the power-law recursion, the prevention capability) is
not `Local` although its value is well defined; trial: locality proofs for `powerLawStaged` and
`prevStaged` of a Stage 0 trial file.

Amendment (approved in ruling 12; recorded with the batch of 9 and 10 December 2026): the recursion
takes a state policy and a weight for each move, and its instances lose their rate argument (plan
Section 6.2, L12; `notes/model-design.md`, Sections 2.6 and 3.6; the weight for each move is the
default of item 2 of its Section 11.1, under L4).

### L13. Enumerations

Decision. `class Enum α` with `elems : List α`, `complete`, `nodup`. No definition or theorem of
the theory asks for it; only the checkers `wfB`, `legalB`, `rankDecreasingB` do. The signature
no longer carries enumerations. `Enum.ofFinEnum` turns a Mathlib `FinEnum` into an `Enum`.
Recipe for an enumeration type: the three-line instance of `Toy.lean`.

Reasons. C16, C35.

Rejected. `Fintype` (no order), `FinEnum` as the class (its list is computed through an
equivalence with `Fin n`), enumerations as fields of `GameSig` (a model with `B = X` had to
enumerate `X`).

Risk. A second enumeration class beside Mathlib's.

Refuted if: Stage 1 needs sums over all elements of a carrier in a definition (not a checker);
then the sum must be over a `Finset` and `Enum` is the wrong tool.

### L14. Histories and the path law

Decision. A history is a `List (Move S X)`. `pathLaw π n x` is a weighted list of
histories; its denotation is a probability measure for a well-formed form and a legal profile
(`pathLaw_isProb`, `pathLawFrom_isProb`). `prefixMass` is the mass of the histories that extend
a prefix (the reach probability of a node, C27); `pathWeight` is the product of the weights of
the moves; their agreement is stated (`PrefixWeightAgrees`), not proved.

Reasons. C30, C31, C27. A law of the state after n moves loses its mass at terminal states.

Rejected. A state law after n moves.

Risk. The list of histories grows with the number of paths; it is for views and small models.

Refuted if: Stage 2 needs path-level quantities on models where histories cannot be listed;
then the path law must be defined on the reference layer by recursion on the rank, with the list
as its computing form; trial: a likelihood of an event on a model with paths that meet again.

Amendment (approved in ruling 12; recorded with the batch of 9 and 10 December 2026): the path law
takes a state policy, and so do `moveWeight`, `pathWeight` and `PrefixWeightAgrees` (plan Section
6.2, L14; `notes/model-design.md`, Section 10.3).

### L15. Evaluation: one table evaluator, one agreement lemma

Decision. Examples evaluate `tableValue F bot xs x`: a table filled over a list `xs` of states
in which successors come after their predecessors. Agreement lemma `tableValue_eq`: if `F`
reads, at each listed state, only states listed later and of lower rank (`ReadsBelow`), the
table value is `rankFix rank F bot x`. `ReadsBelow` is discharged by a Boolean check on the
listed states only: `linClosedB` for a linear system given by a list kernel (`linTable_eq`
gives the reference value `linSolve rank c k.toKern x`), `EventGameForm.closedB` for every local
staged recursion of a game form (`Staged.table_eq`; one check per model, independent of profile
and metric). No rank law on unlisted states, no enumeration of the state type and no hand proof
are needed. The metrics have the instances `gac_eq_table`, `gacMinOver_eq_table`,
`gacMaxOver_eq_table`, `seqCap_eq_table`.

Reasons. Measured: the fuel recursion costs the number of paths (368 ms at 8
levels of a two-successor ladder, 7.6 s at 12, no result at 16; 14.5 GB at 32 states of a
chain). Table, kernel time, one theorem per file: ladder on `ℕ × Bool`, 32 levels 117 ms (check
99 ms), 128 levels 576 ms (check 258 ms), 512 levels 2.36 s; toy model: check 15 ms, GAC 27 ms,
minimum 35 ms, waypoint sequence 46 ms.

Rejected. The fuel recursion as the evaluator. Support guards on a `Fintype` solver (C35). The
agreement lemma under a global rank law and closedness (all three carrier variants): the rank law
could not be checked on a state type without enumeration.

Risk. The list `xs` is written by hand or by a model-specific function; a wrong order is caught
by the check, not repaired. Values are rationals whose size grows with the depth.

Refuted if: for a Stage 2 model with thousands of reachable states the list `xs` cannot be
produced at acceptable cost, or the linear lookup in the table dominates (cost quadratic in the
number of listed states); trial: a generated grid model with at least 2,000 states; remedy to
test then: a table indexed by rank layers or a search tree.

### L16. Views and bridges

Decision. Views are rooted functions above the core. The tree view unfolds a game form from a start
state, opened movers and a profile into `GTree`; inside the sketch it targets a structural copy of
the tree type, because the responsibility library is not a dependency of the Stage 0 sketch; the
same unfolding is compiled against the real `Responsibility.GTree` in a Stage 0 trial file compiled
against the library, where the toy tree satisfies the library's own `GTree.WF`. The bridges to
`Convexity.StdSimplex` and `PMF` are in `SafeAgents/Bridges/Mathlib.lean`, above the core. The
GameTheory bridge is core-side data only.

Reasons. F11, F12, C13, C18.

Rejected. A Lake dependency on the responsibility library in the Stage 0 sketch (the manifest
may not be changed here).

Risk. `TreeViewWF`, `TreeViewLeaves` are statements; they hold for the toy model. The bridge
data are not type-checked against GameTheory.

Refuted if: in Stage 1, with the library as a dependency, the proof of `TreeViewWF` needs a
hypothesis the core cannot state (for example on labels of closed players), or likelihoods of
the view and masses of the path law disagree on the toy model.

Amendment (approved in rulings 4 and 12; recorded with the batch of 9 and 10 December 2026): the
views and bridges are about profiles. That the believed behaviour is uncorrelated becomes a
hypothesis of every bridge, and "discount rate 0" becomes "the weight 1 on every move" (plan
decision 8 and Section 6.2, L16; tasks 2.14 and 3.9; `notes/model-design.md`, Section 3.5).

Open (`notes/model-design.md`, Section 11.1, item 19): where "uncorrelated" is asked of an
interpreted product. Working default: at the draws of the form (`UncorrelatedAtDraws`).

## 2. What Stage 1 implements first and what Stage 2 tests hardest

The recommendation of the design, with the module names of plan Section 7.3 (which differ from
the design's working names: the design's reference layer `Meas` goes to `Core/Dist`, and its
first metrics go to `Metrics/`; the measurable layer is `Core/Measurable`). Stage 1
should implement first, in this order:
1. The files as `Core/Dist` (reference and data layer), `Core/Linear`, `Core/Eval`, `Core/Fin`
   (game form, profiles, path law, staged recursion), `Metrics/` (goal labels, first metrics),
   unchanged in content; views and bridges above the core.
2. The tree view against the responsibility library's real types (since the answer to question A1
   the library is the Lake library `Responsibility` of this repository), then `TreeViewWF`,
   `TreeViewLeaves`, `PrefixWeightAgrees`. The plan keeps this in the trial of task 2.3 (Stage 2),
   except `PrefixWeightAgrees`, which needs no import.
3. (Done in Stage 1; `checkpoints/CHECKPOINT-1.md`, Section 2.) The lemmas deferred here, all on
   the reference layer: sub-probability of the closed kernel at a
   rate (tools compiled: `Meas.IsSubProb.bind`, `FinDist.IsProb.toFinsupp`), the kernel-level
   deviation lemma, non-negativity of `linSolve`, monotonicity in the kernel, transitivity for
   `elimConst`, `(G.mapK φ).WF ↔ G.WF` for strictly monotone `φ`, the converse of `IsProb.toFinsupp`
   under non-negativity.
4. (Done in Stage 1, task 1.12.) A function that lists the reachable states in an order the table
   accepts, with a proof that its output passes `closedB`.
5. (Done in Stage 2, task 2.14: `Trial/GameTheoryBridge.lean`.) The GameTheory bridge data
   type-checked against GameTheory (moved to task 2.14 by the answer to question A2).

Stage 2 should test hardest:
1. The hierarchy trial of L1: lumping and elimination in two orders on a model with at least 30
   states; count the second list copies and the length of their agreement lemmas.
2. Measures as components of states (beliefs, Stage 5).
3. One action type and one information type with three or more agents and a memory-writing
   rule (L3).
4. A model with at least 2,000 states of which each move reaches two or three (C35, L15).
5. Resolutions of ambiguity per state against per history (C7) on a model that is not
   tree-shaped.
6. The joint recursion of decision 13 and the prevention capability: locality, and the
   measurability of the derived policy (L11, L12).
7. Joint goal-conditioned policies through a correlating chance move (C21). Overtaken (rulings 4, 12
   and 22): the believed behaviours are joint policies on the tuple of the information states of the
   believed players, given directly, and no chance move is needed for correlation.
8. The two-step protocol of the GameTheory bridge.

## 3. Open questions of the core design

These are listed in plan Section 6.2 as "Open (core-design question n)" lines; the user decides
them at Checkpoint 0 or lets the default stand.

1. Carrier. Accept `α →₀ K` as the reference and weighted lists as the data of a model, with
   the cost of risk 1? Default: yes; decide again after Stage 2, test 1.
2. Terminal states. Accept "no pre-event draw listed" as the definition, so that a model must
   not list a draw of weight zero at a terminal state? Default: yes.
3. Ambiguity. The framework resolves ambiguity per true state (`AmbiguityObservesState`; the
   user's ruling at Checkpoint 0: ambiguity is a feature of the world, not of anyone's
   knowledge), the responsibility library per node. Default: per true state in the core; the two
   agree on tree-shaped models and, to be proved, for one likelihood of an event determined by
   states; the view states bounds for history-dependent quantities. Background: the independent
   check of Stage 0 found a tree-shaped model where resolutions on a coarser information state all
   give 1/2 while the minimum per true state and per node is 0.
4. Absent-mindedness. Is it judged on the label `(e, b)`, and only for opened players at moves
   with at least two actions? Default: yes.
5. Goal attainment. Does landing in the goal after a sub-move count as a hit? Default: no; after the
   start state only waypoint moves count as visits (F2). Separately, the capability at a start
   state in the goal is 1.
6. Occupation kernel. Keep `occ` in the core although no definition reads it? Default: keep until
   Stage 2, then drop it if no trial definition reads it. Lapsed (rulings 1 and 7; L4): `occ` goes;
   the occupation kernel of the measurable layer has no rate (ruling 34).
7. Sub-moves. Should `InstantSubmoves` be a clause of `WF`? Default: no; it is a hypothesis of the
   theorems that compare discounting per move and per event. Since the batch the predicate is stated
   on `hold` (L7); the question and its default stand.
8. Goal profiles. Are joint goal-conditioned policies (C21) to be encoded by a chance move that
   draws the goal profile into the state? Default: yes; test in Stage 2. Lapsed (rulings 3, 4, 12
   and 22; L11): the believed behaviour is a joint policy on the tuple of the information states,
   and the policy for a profile of goals is no datum.

## 3a. Findings of the independent check (Stage 0)

An independent check of the design and the compiled sketch found no blocking problem. The six
theorems Stage 1 relies on most (`linSolve_eq` with `linSolve_unique`, `elimination`,
`tableValue_eq`, `Staged.linear_local`, `pathLaw_isProb`, `wfB_iff`) hold with the hypotheses
stated. Non-blocking findings, with their handling:

1. `TreeViewWF` and `TreeViewLeaves` asked only `[Field K] [LinearOrder K]`; with an order that
   does not fit the field operations the first is false (compiled counterexample on ℚ). Fixed in
   the sketch: both ask `[IsStrictOrderedRing K]`.
2. `TreeShaped` also counts terminal states, and resolutions that read a coarser information state
   than the true state do not agree with resolutions per node even on a tree-shaped model.
   Resolved: resolutions are per true state (`AmbiguityObservesState`, added to the sketch with a
   proof for the toy model); see question 3 above.
3. No lemma says that `pathLawFrom` lists exactly the complete histories; `pathLaw_isProb` holds at
   every fuel and uses four of the eight clauses of `WF`. Resolved in Stage 1:
   `pathLaw_sound`, `charges_pathLawFrom_iff`.
4. The table check certifies the rank law only on the listed states; theorems about reference
   values need it on all states, and no lemma gives the defining equation on a closed list.
   Resolved in Stage 1: `Staged.value_eq_of_closedB`, `closedB_reachableStates`.
5. `seqCap` has only its table agreement lemma; its rank law (about 20 lines, compiled in the
   check) and transfer lemmas for `seqCap`, `gacMinOver` and `gacMaxOver` are missing.
   Resolved in Stage 1: `seqKernel_rankDecreasing`, `seqCap_mapK`, `gacMinOver_mapK`,
   `gacMaxOver_mapK`.
6. C13 is partly met: `Bridges.lean` has constructions, no theorems about `PMF`.
   Resolved in Stage 1, task 1.11: `Meas.toPMFOption_bind`, `EventGameForm.stepAtPMF`.
7. Not every law has a checker: `PerfectRecall`, `TreeShaped`, `InstantSubmoves` and
   `WaypointBeforeEnd` have none. Deferred until a model needs them (Checkpoint 1).
8. Wording: `prefixMass` and `pathWeight` need `DecidableEq X`; list inductions are not confined
   to `Dist.lean`; the table lookup is quadratic in the number of listed states in the worst case;
   the 2.36 s of the ladder exclude its 0.99 s check.

## 4. Constraint identifiers

Doc comments of the sketch cite the fixed points `F1` to `F13` and the constraints `C1` to `C37`
of the Stage 0 design brief, a working document that is not part of this repository. Their first
sentences:

| Id | Constraint |
|---|---|
| F1 | Scalars: every definition and theorem of the core over a generic ordered field `{K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]` (weaker assumptions where they suffice); ℚ only for evaluating examples; ℝ only above the core (logarithms, real powers). |
| F2 | One mover per move; simultaneity is hidden information inside one event; events are waypoints, sub-moves are not. |
| F3 | Every model terminates. |
| F4 | Behavioural strategies (policies on information states) are primitive; pure strategies are the deterministic case. |
| F5 | States are an opaque type; components (memories, goals, codes, …) are read through functions. |
| F6 | The ambiguity agent of the finite layer is an ordinary mover with finitely many actions, each selecting one distribution (rectangular ambiguity only). |
| F7 | Observations are part of the state; there are no separate observation-likelihood objects. |
| F8 | Laws (non-negativity, normalisation, rank decrease, …) are separate predicates on the data, not built into the types. |
| F9 | Goals are labels with separate meaning maps, fixed before the state type. |
| F10 | Values live in a module over the scalars, so that vectors of metrics need no second implementation. |
| F11 | The responsibility library is reused by import; a view must map a finite model into its tree type `Responsibility.GTree S O K`. |
| F12 | Compatibility with elazarg/GameTheory matters; code that cannot be reused directly is reached by bridge theorems for real scalars. |
| F13 | No model identifiers in files; British spelling; names from the literature keep their meaning. |
| C1 | Both existing libraries tie the set of available actions to the mover's information: in the responsibility library the action shape is a function of the information-set label (`Sig.act : Y → Ix`); in GameTheory the menu is a function of the information state (`menu_adequate`). |
| C2 | A policy must be able to act differently at different event types (trajectory-power note); either policies read the event type, or the information state must determine it. |
| C3 | "No information state twice on a path" (no absent-mindedness) is the standing hypothesis of the responsibility library (`GTree.WF`); it is weaker than perfect recall and must be a named predicate, a hypothesis of the tree view, not part of the core's well-formedness. |
| C4 | Views and bridges are rooted: they take a start state. |
| C5 | Chance and ambiguity are node kinds, not agents, in both existing libraries. |
| C6 | In Appendix A the action type depends on the event through `A (owner e)`. |
| C7 | Resolutions of ambiguity in the responsibility library are chosen per node of the tree, that is per history; in the framework the ambiguity agent acts through an information map on states. |
| C8 | The path law needs the undiscounted pre-event kernel; Appendix A has an opaque `Rate` type with no distinguished rate 0, and "normalisation" can hold only at rate 0. |
| C9 | The rank law must be stated on transitions of non-zero weight (of the undiscounted kernels). |
| C10 | Terminal states: states with no outgoing pre-event mass. |
| C11 | Kernels of the linear core are not probability kernels: discounted and killed kernels have mass below one, count kernels can have mass above one. |
| C12 | The solution and elimination formulas of the linear core need only sums and products of scalars, no subtraction: they can be stated for a (commutative) semiring with values in a module over it; order assumptions are needed only for monotonicity. |
| C13 | Mathlib `v4.36.0` already has a type of finitely supported distributions over an ordered semiring, `Convexity.StdSimplex R X` (it bundles the laws and is noncomputable). |
| C14 | Expectation should be module-valued from the start (`∑ a, d a • f a`). |
| C15 | Zero-probability successors matter: the responsibility library's main measure changes its value when successors of probability zero are listed, and when forced single-action moves are listed. |
| C16 | The responsibility library lives in universe `Type` and evaluates examples over ℚ by `decide +kernel`; its trees need children in a fixed order and a list of all labels. |
| C17 | Universe-polymorphic carrier fields make universes non-inferable (GameTheory documents the cost and switches a linter off for it). |
| C18 | Lean's module system: a `module` file cannot import the responsibility library's ordinary files. |
| C19 | The EMPO paper's goals are sets of states with first-hit semantics; GAC is a discounted first-hitting probability, a linear metric with a kernel killed on the goal and on terminal states. |
| C20 | The paper's individual power is a pointwise non-linear aggregate (a sum of ζ-th powers) of GAC values; only GAC is linear. |
| C21 | The paper's human model is a joint policy π_H(s, g) for goal profiles; hidden sub-moves give product policies only. |
| C22 | The trajectory count recursion needs a human model that aims at the next target only (an aiming map); with a policy conditioned on a whole goal label the kernel recursion holds only under a stepwise hypothesis. |
| C23 | Exact computation over ℚ: with the proposed normalisation of the EMPO scales the log-free quantities are (Σ_g C^ζ), its (ξ/ζ)-th power, and so on; the exact layer should be parametrised by natural-number exponents on count-level quantities, with logarithms and the normalising factors only in the layer over ℝ. |
| C24 | Words and letters with two meanings: "event" (a thing that happens at a time, with a type e ∈ E; in the responsibility library a set of outcomes), "path", "profile", "outcome"; K (the field and the kernel of V = c + KV), X (states; a count in one note), r (robot; rank), L (long-term power; landing kernel; register ids), T, λ. |
| C25 | Terms to fix: move (one mover acts; has a type e ∈ E), event (a maximal run of moves ending with a waypoint), sub-move, landing kernel versus post-event transition kernel. |
| C26 | A weight function on states has no successor set apart from its support. |
| C27 | Views are rooted, and the responsibility library's main measure needs the probability of reaching each node from the root, not only likelihoods below it. |
| C28 | Metrics are not all linear, and not all are "a backward induction on states under fixed policies". |
| C29 | State-wise optimisation gives the values of an optimiser who observes the state. |
| C30 | Prevention goals of the steerability note constrain the robot's *actions* at sub-moves, not waypoints, so histories (and the path law) must record the actions taken, and goals must be able to refer to them. |
| C31 | Immediate contributions may depend on the whole move: on the event type, the action, the ambiguity agent's selection and the landing state (the nested-model draft couples the successor distribution and the reward in one selection). |
| C32 | Words such as "guarantee", "pessimistic", "ceiling" depend on whether the quantity is good or bad; for the likelihood of harm the lower bound is the best case. |
| C33 | A decision rule may have to write memory together with choosing an action (the aspiration rule draws action and next memory jointly). |
| C34 | Tie rules (for example for the limit of infinitely strong maximisation) are parameters of a decision rule, not of the core. |
| C35 | A model's state type must not have to be a Fintype, and evaluating an example must never enumerate a carrier; the data of a model carry explicit finite supports. |
| C36 | Equality of finite measures and of kernels must be usable without friction in statements of later stages (elimination, lumping, agreement of path laws, transfer). |
| C37 | Proofs of the theory should use Mathlib's lemma library for finite sums rather than re-prove list arithmetic. |

After the rulings of 3 to 7 December 2026, F4, C8, C21 and C22 read differently, and C9 stands; the
table keeps the first sentences of the brief. F4 stands for individual policies; added: the believed
behaviour of the other players is a joint policy on the tuple of their information states (ruling
12), and a model is closed with the own policy and the believed behaviour and, where a metric's rule
takes one, with a resolution of ambiguity (ruling 24; plan Section 4.3, "Closing a model"). C8:
`Rate` goes (ruling 1); the path law reads the undiscounted kernel R⁰, and "rate 0" becomes "the
weight 1 on every move". C9 stands: the undiscounted kernels remain. C21: the paper's policy for a
whole profile of goals is no datum; the two believed behaviours π_H(g_h) and π⁰_H are joint and
given directly, and averaging is one named way of obtaining them (rulings 4 and 22). C22 (the
constraint of the brief, not question C22 of `notes/questions.md`): the aiming map is the believed
behaviour for an aim label, a field of the modeller's record (ruling 19), and the stepwise
hypothesis becomes the named Assumption T, "one target at a time" (`notes/model-design.md`, Section
5.3).

## 5. The user's rulings 12 to 43 (4 to 10 December 2026)

Plan Section 9.3 asks that a change of a frozen decision be recorded in this register. The rulings
below are those of `notes/what-belongs-where.md`, Section 1, which holds their full text with the
questions put to the user; where the two differ, the note holds. Rulings 1 to 11 (3 and 4 December
2026) are recorded there too, and the amendments above cite them. The user's word to start the
implementation (ruling 37) started the batch that applies the rulings to the specification
`notes/model-design.md`, the plan and the code; its step 1, the plan and the registers, was written
last and is recorded in plan Section 1.6.

Each entry gives what the user ruled, in the user's words where the note quotes them; what is a
reading or a proposal, and so not decided; and where the plan applies it. "Default" and "Open" are
used as in the plan: what the specification recommends is a default until the user decides. Of the
three questions of its Section 11.3 the first and the third are answered (rulings 41 and 43), and
the second is deferred by the user (ruling 42).

### Ruling 12. Answers on the specification

Ruled on 4 December 2026 (the five points put to the user with `notes/model-design.md`). Ψ need not
sum to one and in general does not; it is a finite measure, the counting measure being an example. A
joint policy reads "the product of all the information states". The relevant humans are a field of
the modeller's record, a function of the state, and in addition an argument of the metrics that
aggregate over humans. The 35 axioms are stated first for models without exits. In the first domain
every goal has the volume 1.

Reading, to be confirmed: the information states that a joint policy reads are those of the players
whose joint policy it is, and nothing else of the state; this is then part of what a joint policy is
(in the specification, the type `InfoPolicy`).

Applied in the plan: Sections 3.3, 4.1, 4.3, 4.4, 5.1, 5.2, 5.5, 5.6 and 5.10; decisions 3 and 8;
L11, L12, L14 and L16; tasks of Stages 1 to 4; R4; question 9 of Section 10.

### Ruling 13. What a model of a robot is, seen from the analyst's side

Ruled on 4 December 2026 (the picture put to the user, confirmed: "yours is the right picture").
Every model that a robot holds is described by two independent things: which part of reality it
covers (from which situations it starts and at which it stops, its exits; a region, a stretch of
time, or what happens while the robot does a certain thing), and how coarsely it describes that part
(which real states it lumps together, which agents it lumps into groups or leaves to chance, which
small events it skips). Two models overlap where their parts intersect, and neither need contain the
other. A model of partial scope is a summary of a part of reality.

Applied in the plan: Sections 4.6, 5.8, 5.9 and 5.10; decision 14; tasks 2.15 and 6.1, and Stage 6,
where Section 5.9 is designed anew; R2; question 8 of Section 10.

### Ruling 14. Nothing is built before the basis is right

Ruled on 4 December 2026. The user on the specification: "this is the very basis of everything, so
we must get it right before doing anything else." The batch was not started; the specification went
through three independent checks (its mathematics by a second route, its Lean against the code, its
conformance with the rulings, the papers and the plan), and what a family of overlapping models of
partial scope is and means was to be worked out on paper before the single-level types are fixed.

Applied: the batch started only with the user's approval of the specification (ruling 37); plan
Sections 5.8 and 5.9, decision 14, Stage 6, R2 and question 8 of Section 10.

### Ruling 15. How two descriptions of one part of reality relate

Ruled on 4 December 2026 (the user's "yes" to the proposal). Where a fine model of a robot covers a
part of what a coarse model of the same robot also covers, the types put no constraint on the two
descriptions: they are separate beliefs and may disagree, and a metric that reads both says which
one it uses where. Two named special cases: *consistent*, the coarse description of that part is
exactly the summary of the fine one; *contained*, the coarse description is a set of possibilities
and the summary of the fine model lies in it, so that refinement only narrows.

Readings, to be confirmed (`notes/model-design.md`, Section 11.2): the same holds of every datum
that two models of one modeller both have (Ψ, the goal sets with their volumes, the relevant humans,
the joint policies); "volumes add up when goals are merged" is then a named property of two goal
sets, not a law; the definitions of the two cases, datum by datum, are the specification's, since
the ruling names the cases and does not define them.

Applied in the plan: Sections 4.6, 5.5, 5.8, 5.9 and 5.10; decision 14; Section 7.3; Stage 6; R2;
question 8 of Section 10.

### Ruling 16. The numbers for a model's blind spots are not in the model

Ruled on 4 December 2026 (the reading put to the user, confirmed: "yes, that's a good solution"). A
coarse model leaves out what happens beyond its exits, inside the steps that it skips, and inside a
player that stands for several people, and a power metric needs numbers there (for a group, for
instance, the power of each member). These numbers depend on a metric's parameters, so they are not
part of a world model. They are inputs of the metric's formula at the model's blind spots, of the
same kind as the values at exits (ruling 11): computed from a finer model of the blind spot where
the robot has one, otherwise the robot's own estimate, possibly only a bracket of a lower and an
upper value. They are held in the robot's state next to the metric that it uses, and not inside any
model.

Applied in the plan: the "annotations per metric" of Sections 5.1, 5.4, 5.8 and 5.9 (item 2),
requirement R2 and task 6.6 are reworded; also Sections 4.2, 4.6, 5.3, 5.11 and 7.3, decision 14,
L4, design principle 7, Stage 2 and question 8 of Section 10.

### Ruling 17. Other robots

Ruled on 4 December 2026. The user: "a robot models other robots the same ways it models humans. it
might not even be sure which agents are humans and which are robots."

Readings, to be confirmed: in a robot's own model the line that matters for behaviour runs between
the robot itself and all other agents; only its own policy is open, an argument of its metrics, and
the behaviour of every other agent, human or robot, is believed, so that the two believed joint
behaviours of ruling 22 are those of all agents other than the modeller's own. The modeller's record
says which movers are its own; for the analyst they are the movers whose policies the analyst varies
(decision 13), in the first domain the one robot. Whether an agent is a human is then a feature of
the states, read through the relevant humans (ruling 12) together with the belief about the present
state (ruling 23).

Applied in the plan: Sections 3.3, 4.1, 4.3, 5.1, 5.6 and 5.10; decision 13, where the reading is an
Open line with the reading as its working default; decision 14.

### Ruling 18. Behaviour inside a coarse world model

Ruled on 4 December 2026 (the reading put to the user, confirmed: "yes, your reading is correct.
however, the uncertainty about the finer-scale behavior might be represented as ambiguity"). A
coarse model cannot avoid containing assumed behaviour: that of agents which it leaves to chance,
and whatever agents do inside the steps that it skips. "No behaviour in the world model" (rulings 4
and 7) means none at the model's own decision points. What the model does not resolve is folded into
its chance laws and its durations or, where no probabilities are believed, into ambiguity, the moves
of the ambiguity agent. If a human h is a player of the coarse model and what h does inside a
skipped stretch depends on the goal of h, that dependence appears as a coarse action of h; if h is
left to chance, the power of h cannot be computed in that model and enters as an input at a blind
spot (ruling 16). The user on actions in a discrete model: "in a discrete model, an action
represents a partial behavior strategy on the continuous level. at the discrete time point, two
players can select actions that represent fine strategies that take into account the information
arriving on the fine level during the coarse step." "Simultaneous" in a discrete model is therefore
about the selection of coarse actions only.

Applied in the plan: Section 5.1 (design principle 1), decision 14, R6.

### Ruling 19. Goals that are sequences of targets: behaviour is given per target

Ruled on 4 December 2026 (confirmed: "yes. of course, we should admit that this is a very convenient
but not perfectly realistic assumption, but it is justified by the extreme simplification it
allows"). For a goal (A₁, …, Aₙ) of the human h the modeller's belief is one joint behaviour for
each target A: how the agents behave while the next target of h is A. The behaviour for the whole
sequence follows from it (steer at A₁ until it is reached, then at A₂, and so on); there is no
separate belief for each whole sequence. On the way to A₁ the behaviour of h does not depend on the
later targets: an assumption, to be named and admitted as such wherever it is used (Assumption T,
"one target at a time", of `notes/model-design.md`, Section 5.3). The believed behaviour of the
other agents may depend on the current target of h. The aiming map is part of the modeller's belief
about behaviour, and not an argument of a metric.

Applied in the plan: Sections 4.3, 5.5, 5.6 and 5.7; decision 6; L6; tasks of Stages 2 and 3.

### Ruling 20. Time: the duration belongs to the whole step, and real time is common to all models

Ruled on 4 December 2026 (confirmed: "right on both accounts"). (i) In a coarse model an action is a
partial strategy that runs for a while, so the law of the duration is attached to the whole step:
start state, event, action, end state. The finest model is the special case in which the action
takes no time and the duration depends on the state and the event only. (ii) Real time is common to
all models. A metric has one discount rate ω per unit of time, which serves all models of a robot;
the factor of a duration is not a separate choice. A metric is not free to discount differently in
different models of one robot. Refined by ruling 27, and corrected by ruling 38: the question as it
was put to the user also said that each model states how long its time unit is in real time, with
the factor γᵢ = e^(−ω uᵢ) for one time unit of the model i. These two sentences are superseded: no
model has a time unit, and the factor of a move with the duration D is E e^(−ωD).

Open (`notes/model-design.md`, Section 11.1, item 1): where the duration of an event of several
sub-moves sits. Working default: on the move that ends the event.

Applied in the plan: Sections 4.2, 4.7, 5.1 and 5.3; decision 16; L4; Appendix A; tasks of Stages 1
and 2.

### Ruling 21. Goals of the utility kind in the common type

Ruled on 4 December 2026 (confirmed: "yes"). All kinds of goals have one type, common to `Power`,
`Steerability`, `CIRL` and later `Responsibility` (ruling 8). Common to all kinds: a collection of
goals for each human, what each goal means, and the believed joint behaviour given the goal (for
sequence goals, given the next target; ruling 19). Only the lumpy kinds, state-set and trajectory
goals, carry a volume in addition. Goals of the utility kind carry no volume; the prior over them is
a probability and belongs to `CIRL`, not to the collection of goals. A human's own discounting in an
assistance game is part of the utility goal itself, neither a parameter of a metric nor part of the
world model; this is how the exception named in ruling 2 is to be read.

Applied in the plan: Sections 4.4, 5.5, 5.7 and 7.3; decisions 6 and 10; L6; tasks of Stages 2 and
3.

### Ruling 22. The candidate metrics, and the link to the paper

Ruled on 4 December 2026. The user: "the candidate metrics i want are the ones given by the pasted
equations 1-5, just with 'π_h(g_h), π_{−h}' replaced by π_H(g_h) according to what we agreed
earlier. the aggregation step (eq. 4) uses the completely goal-unconditioned π_H, which we should
maybe rename to π⁰_H to avoid symbol overload." The equations are (1) to (5) of the EMPO paper (plan
Section 3.3). π_H(g_h) is the believed joint behaviour given the goal g_h of the human h; π⁰_H is
the believed joint behaviour that is not conditioned on any goal, and it generates the path law in
the equations for long-term power and for the robot's policy. Axiom (C1) is formalised without its
clause that the others' policy "is averaged over all possible goals". The paper's policy for a whole
profile of goals, π_ℋ(s, g), is not a datum of the framework; averaging it is one named way of
obtaining π_H(g_h) and π⁰_H, and no part of a definition. The paper's setting is the special case in
which the others do not react to the goal of h. On the paper's two sentences that speak of a goal
profile and of averaging, the user: "i was sloppy in the paper it seems." The equations stand; the
two sentences do not bind the formalisation.

Applied in the plan: Sections 3.3, 4.3, 5.5 and 5.6; decision 6; tasks of Stages 2 and 3, task 3.8
and the glossary of axioms among them.

### Ruling 23. The belief about the present state

Ruled on 4 December 2026 (the proposal put to the user holds; the user: "i assume it does clash and
we can't use the belief-mdp style view. then (a) seems to be right."). A world model contains no
present state. A robot's belief b about the present state is a separate item of the robot's state,
one for each model that it holds. A metric stays a function of the state. What to do when the robot
is unsure of the state is the rule of its decision procedure.

Readings of why, with two named properties that are no laws: the belief MDP is a derived object,
which a world model together with b determines; b lies within one information state of the robot
(where the model lets the robot see more than it knows now, averaging over b is an approximation,
named as one); two beliefs of one robot in two of its models are consistent where the belief in the
coarser model is the image of the belief in the finer one. For the candidate metrics no new choice
arises: the value of 2^(−L) at b is the mean of 2^(−L(s)) over s drawn from b, not the mean of L.

Applied in the plan: Section 5.1 (design principle 4), decision 14, R4.

### Ruling 24. Where a narrower model starts, and ambiguity

Ruled on 4 December 2026. The law of where a narrower model is entered, given the state and the
coarse action of the wider model, belongs to the link between the two models, next to the exit map,
and to neither model (the user: "yes."). No rule for ambiguity is fixed (the user: "we leave that
open, some metrics/policies [d]o it differently than others").

Reading: a model holds the set of possibilities and nothing more; no common type fixes a rule or a
list of rules; each metric and each policy states its own when it is defined. Which rule each power
metric uses stays open.

Applied in the plan: Sections 4.3 ("Closing a model"), 4.6 and 5.9; decision 14; tasks of Stages 1
and 6.

### Ruling 25. Whose models, and who sets the yardstick

Ruled on 4 December 2026. The user: "ruling 9 is nonsense then. i said earlier that both the analyst
and each robot has a hierarchy of models, and the analyst's finest one is considered 'reality'. all
these models have a weight on states, the continuous models have Psi, the discrete ones have a
weight vector [...]. whether or not they agree in whatever sense is a possible later consistency
requirement. p_0 is stored where goal sets are stored". Ruling 9 is read "per modeller": the analyst
and each robot each hold a hierarchy of models; the analyst's finest model is taken as reality, and
a robot's models are attributes of the robot's state in that model. Every model has its own weight
on its states (Ψ in a continuous model, a vector of weights in a discrete one), and the types ask no
agreement between the weights of two models. p₀ is stored with the goal set, so the state weight w =
Ψ/p₀ is not stored in a world model; it is formed where a goal set is given.

Reading, to be confirmed (`notes/model-design.md`, Section 11.2): a modeller holds one record of the
other players, and one Ψ, for each of its models.

Applied in the plan: Sections 4.1, 4.4, 5.5 and 5.10; decisions 13 and 14; Stage 2.

### Ruling 26. The goal-conditioned and the unconditioned behaviour

Ruled on 5 December 2026 (the user: "no law."). A relation between the family π_H(g_h) and π⁰_H, for
instance that the others' marginal law under π_H(g_h) is their marginal law under π⁰_H when they do
not react to the goal of h, is not a law that every model satisfies. Such relations are named
assumptions, cited by the statements that need them.

Applied in the plan: Sections 3.3, 4.3 and 5.6; decision 6.

### Ruling 27. Discount rates

Ruled on 5 December 2026. The user: "discount rates are *not* part of any world model. they only
enter in specific metrics." In the paper's candidate the robot has one discount rate for itself and
another for all humans alike; other candidates might allow different rates for different humans, or
for different states, and "this should stay flexible". This refines ruling 20 (ii): a rate is a rate
per unit of time, and the factor of a duration is derived from it (ruling 38: no model has a time
unit), but a metric may have a rate for each human, and a rate that depends on the state. The
paper's candidate has two: ω_r for the robot's sum in equation (4), and one ω_h for all humans in
equation (1).

Readings, to be confirmed: the general objects take discounting in a form that allows all of this, a
weight for each move computed by the metric from its rate rule and the law of the duration of the
move (in the plan a default, `notes/model-design.md`, Section 11.1, item 2); a record with exactly
two rates is a parameter of the paper's candidate, not of the general objects; how a rate that
depends on the state is read on a coarse model against a finer one is a consistency requirement for
later.

Applied in the plan: Sections 4.2, 5.1 and 5.3; L2 and L4; Stage 3.

### Ruling 28. Changing populations

Ruled on 5 December 2026. Who is counted in P(s_u) inside equation (4) is a matter of each candidate
metric. The user: "in the paper, we do not consider a changing population, so that candidate's
domain is restricted to world models with constant population. extensions to domains with varying
population should vary in how they treat this, ideally governed by axioms, as everything else as
well." Three candidates named by the user: (A) "always sum over all humans, whether alive or not
(dead humans having only one action, passing)"; (B) "sum over all humans alive at the state the sum
is taken"; (C) "compute LP(s) from a version of PP(s') computed by summing over all humans alive at
state s, not s'."

Reading: the paper's candidate is defined on the domain of models with a constant population; who is
counted is part of each candidate's definition, not a datum of a model; axioms are to tell the three
apart. Open: which axioms; the user decides later, once the table of the proposed axioms is
complete (ruling 42, on question 2 of `notes/model-design.md`, Section 11.3). Withdrawn by ruling
46: no axiom is required; the table says which candidate satisfies which axiom.

Applied in the plan: Section 5.6; Stage 3; question 9 of Section 10.

### Ruling 29. Truncation as an axiom

Ruled on 5 December 2026. On the finding that for ρ ≠ 1 the value of L at the states behind an exit
is not a sufficient boundary value, the user: "should be turned into an axiom that requires that
upon truncation of the world model, the metric can be computed from the truncated world model and
suitable continuation values at terminals, and then we should show whether this axiom implies rho =
1." What a continuation value may be is ruled in ruling 31 (a).

Status: the specification states the expected result, that with the metric's own quantities as
continuation data the paper's candidate satisfies the axiom exactly for ρ ∈ {0, 1}, or for γ_r = 0,
on a domain with the richness stated there, as proved on paper, not in Lean
(`notes/model-design.md`, Sections 8.7 and 11.2). Answered by ruling 41 (10 December 2026): ρ = 1
is accepted for the candidates that are to satisfy the axiom, and ρ ≠ 1 is kept as a candidate known
to fail it (question 1 of that note's Section 11.3).

Applied in the plan: Sections 5.3 and 5.4; Stage 3.

### Ruling 30. How a metric uses numbers at a blind spot is not fixed in advance

Ruled on 5 December 2026. The user: "as always, that is not anything we specify upfront but let
emerge from axioms. you may at most propose several axioms and candidates." Which numbers a metric
needs at a blind spot, and how it combines them, is part of each candidate metric, constrained by
axioms; theorems show which forms the axioms force. The specification may propose axioms
(refinement; truncation, ruling 29, as the special case of a cut at the exits) and candidate forms
(the replacement (c*, K*); a factor on the coarse landing law; for ρ ≠ 1 a vector of moments), with
what each satisfies. The common types fix no form.

Reading, as a general rule: wherever the specification fixes how a metric behaves, rather than what
a model or a goal set contains, this is a candidate or an axiom, and is marked as one.

Applied in the plan: Sections 4.2, 5.4 and 5.8.

### Ruling 31. What a continuation value may be; how the specification is reviewed

Ruled on 5 December 2026 (the user: "(a) and (b) as you suggested."). (a) In the truncation axiom
(ruling 29) and the refinement axiom (ruling 30) the datum handed across the boundary consists of
the metric's own quantities at the boundary states, as they are in the full model; for the paper's
candidate, the capabilities C_h^g for every human and goal, and 2^(−L). (b) The user reviews a
summary of the specification, with `notes/model-design.md` as the reference; superseded on 6
December 2026 as to length and audience (the user: "rewrite it completely from scratch for someone
who has no idea what all this is about. make it very thoroughly and systematically"):
`notes/model-design-summary.md` is an introduction for newcomers, without a limit of pages.

Applied in the plan: Sections 4.2, 5.3 and 5.4; Stage 3.

### Ruling 32. Principles of the project

Ruled on 6 December 2026: the four principles that the user named. P1, axioms before candidates, as
in the responsibility library: desired properties are axioms, candidates are tested against them,
and each library keeps its axioms apart from its candidates; in the user's words, this applies "not
only to responsibility, steerability, and power metrics, but also to world model properties, model
updating rules, decision rules (also for CIRL), and so on." P2, no commitment to a specific metric
unless necessary (ruling 30): a candidate is adopted only when axioms force it or a use cannot
proceed without it, with the reason recorded. P3, flexible for later extensions: special settings
are named subclasses or assumptions, not the definition, and where a choice is made the extension
point is named. P8, carefully, the basis first (ruling 14).

Proposals, to be confirmed: P4 (generality stops at vacuity), P5 (what belongs where), P6 (every
model is someone's), P7 (no hidden laws), P9 (honest status), P10 (faithful to the sources, explicit
about departures).
Confirmed for now by ruling 45 (10 December 2026).

Applied: no plan text changes for this ruling, and the tables of `notes/model-design.md`, Section
10, list none. Plan Section 7.1, principles 9 and 10, states parts of P1 and P8;
`notes/model-design-summary.md` states the principles.

### Ruling 33. No results in the abstract or introduction of the introduction

Ruled on 6 December 2026. On `notes/model-design-summary.md` the user said that results have "*no
business* in the abstract or intro", and that "the abstract fails to mention steerability,
responsibility, and assistance games". The abstract and Section 1 say what the document is about and
what it does; results are stated only in the sections that develop them; the abstract names the
strands that the models serve. Of the design principles of plan Section 5.1, parts of four are
overtaken by rulings, and the rest of each stands: in principle 1, the default that a chance
sub-move draws a recommendation for each mover (ruling 12); in principle 3, how discounting enters,
by per-rate kernels built from discount weights stored with the model (rulings 1 and 27), while
"discounting lives inside the capabilities" stands in the sense that the user gave: "a candidate
capability metric might or might not use some form of discounting"; in principle 4, the words
"non-AI players" and "AI player" (ruling 17); in principle 7, "continuation values at terminal
states are annotations like any other" (ruling 16).

Applied in the plan: Section 5.1, design principles 1, 3, 4 and 7.

### Ruling 34. Laws of motion of continuous models

Ruled on 7 December 2026 (the user: "1,2 yes. 3 admit as assumed kernels. 4 spatial discretisation
is fine, but note all that somewhere"). (1) The core reads continuous dynamics only through the
pre-event kernel κ(x; dτ, de, dy) and an occupation kernel, on standard Borel state spaces, with
named properties (measurability, time consistency, no accumulation of events). (2) Flows of ordinary
differential equations with event intensities, guards and jumps (piecewise-deterministic Markov
processes) are the only class built for now. (3) Stochastic differential equations are admitted as
assumed kernels: a model may posit the two kernels with the named properties without constructing
them, and a constructor waits for the libraries. (4) Partial differential equations enter by spatial
discretisation, as models of finite dimension. The occupation kernel holds no rate (ruling 1); a
metric applies its own. The design is recorded in `notes/model-design.md`, Section 2.13.

Applied in the plan: Sections 2.4, 5.1 (the entry for κ), 5.3 and 7.3; tasks 7.1 to 7.3 and 7.6.

### Ruling 35. Aspiration-based rules and active inference are placed

Ruled on 7 December 2026 (the user: "yes, add both"): a section of the specification on decision
rules with memory, and a sentence or two in the introduction (`notes/model-design.md`, Section 7.5;
`notes/model-design-summary.md`, Sections 1.2 and 7). The ruling asks for the placement only.

Applied: no plan text changes. The aspiration material stands in the plan as before (Section 2.2,
test case 2 of Section 5.11, the caution of Section 5.6, task 2.16, Stage 9, questions C26, C27 and
C29).

### Ruling 36. Orders of aggregation

Ruled on 9 December 2026. The user asked whether there are types for all the possible levels of
aggregation of power, "also the alternative ones where we first aggregate individual power along
time and uncertainty and only then across humans", which "might be useful if we want to distinguish
between a human trading their own future power for present power vs trading a future cohort's power
for the present cohort's power". The twelve abstract objects followed the paper's order (goals, the
humans at each state, time, trajectories), and in that order the two trades cannot be told apart,
since long-term power reads a trajectory only through aggregate power, which is symmetric in the
humans. On the proposal to add objects per human and to name the other orders, the user: "yes, add
both, with a short motivation citing the corresponding literature in welfare theory that discusses
these two alternative aggregation orders".

Not decided: which order a candidate metric uses; the other orders are candidates. The user also
asked whether the alternative order "might also be easier to make consistent under refinements of
the time step". The answer of the specification, a derivation done once and not checked otherwise:
it is more modular (summaries per human), not more consistent.

Applied in the plan: Section 5.6 ("Orders of aggregation") and task 2.1 (c). In the specification:
Sections 6.7 and 8.1 (four objects per human, compiled).

### Ruling 37. The implementation starts

Ruled on 9 December 2026. The user: "would like to ask to start with the implementation,
parallelizing effectively, but very carefully so that we don't lock in things we might later regret.
go ahead!" This lifts the hold of ruling 14 on the batch of `notes/model-design.md`, Section 10: the
batch starts before the user has answered the questions of Section 11.3 of that note. What those
questions, the readings and the proposals leave open stays open in the code: an argument, a
hypothesis or a named property, never a silent choice. A choice that compiling forces is listed for
the user (`notes/model-design.md`, Section 10.4, "Met while implementing").

Applied in the plan: Section 1.6 (the entry of the batch); principle 2 of Section 7.1; questions 14
and 15 of Section 10.

### Ruling 38. No time units; durations are numbers that are not negative

Ruled on 10 December 2026. The user: "scrap all talk of time units. the whole project measures time
in a single universal time unit. durations are arbitrary non-negative (or positive?) numbers
(generally real unless you see a use for more general ordered fields for time values)." And before
it: "you should never introduce things on your own that directly contradict something i said (like
time being continuous)." Time is one real variable on a single scale for the whole project; no model
states a unit of its own; a duration is a real number that is not negative; a fixed duration is not
a whole number of anything. Durations are non-negative and not positive, because the sub-moves
inside one event take no time; a positive duration can be asked of whole events, as a named
property. Real numbers suffice for time; the general ordered field of the library is needed for
values, so that examples can be checked exactly over the rational numbers. The user accepted both
answers ("ok. acceptable.").

What it supersedes: in ruling 20, the sentences that each model says how long its time unit is and
that the factor for one time unit of the model i is γᵢ = e^(−ω uᵢ); in the specification, the
recommendation of fixed durations as whole numbers of a time unit (its Section 11.1, items 9 and
10), which the user had not answered and which the introduction had presented as decided. The time
unit was introduced by the main session, on 4 December 2026, and not by the user.

Open (`notes/model-design.md`, Section 11.1, item 9): whether durations get a type of their own, the
real numbers, apart from the field of the values. Working default: durations in the field of the
values.

In the library: the piece `fixed (d : K)` with 0 ≤ d (`SafeAgents/Core/Wait.lean`); the standard
weight `WaitLaw.discount ω χ` with a factor function χ, where χ d stands for e^(−ωd), and over the
real numbers `expFactor` (`Trial/Models/Discount.lean`); the move that ends a round of the first
domain has the law `fixed 1` (`Trial/Power/Sync.lean`).

Applied in the plan: Sections 4.2 and 4.7 (the glossary), 5.1, 5.3 and 5.6; decisions 11 and 16; L4;
tasks 2.1 and 3.8; Appendix A.

### Ruling 39. The product of two models is formed along a matching of the movers

Ruled on 10 December 2026. The batch found that the first domain as a predicate is not closed under
the product of two models as the trial defines it (`notes/model-design.md`, Section 11.1, item 21;
plan decision 16): the product of two signatures has pairs of movers, and a pair that mixes the
roles, such as a human of one component with the robot of the other, breaks the clause by which
nobody but the owner of a sub-move learns from it. Three repairs were put to the user: (a) ask the
clause of the robot and the listed humans only; (b) form the product along a matching of the movers;
(c) leave both, and state the axioms about products on the first domain as a type. Recommended: (b).
The user: "1b." The product of two models has the movers of the first component; the robot is
matched with the robot, and the humans with the humans in their listed order, as axiom (I7) pairs
them. No player of the product is a pair that mixes the roles.

Applied on 10 December 2026: the specification's Sections 8.3 and 8.4 were revised first (plan rule
35), then the product of the general layer in `Trial/Power/Operations.lean` (`GameSig.prod` and what
is built on it). Proved in the trial: the clause holds for the product along a matching
(`IsSync.prod_hidden`), and the product of two members of the first domain as a predicate is a
member (`IsSync.prod`). The hypothesis `EventGameForm.NoOwnRecord` is gone. The hypotheses of
`IsSync.prod`: the matching sends the robot to the robot and the listed humans to the listed humans
in order, and the owners of simultaneous draws are matched (`EventGameForm.OwnersMatch`); for the
movers of the kind chance the last is a hypothesis of its own, because the predicate admits several
of them. Read by the main session, to be corrected if wrong: the movers of the kind chance are
matched as well, although the ruling names the robot and the humans (`notes/model-design.md`,
Section 11.2). Not affected: the product on the first domain as a type (`SyncModel.prod`).

Applied in the plan: Section 1.6 (the entry of the batch); Section 4.7 (the glossary, "Domain");
decision 16; task 2.1 (d) and (e); question 15 of Section 10.

### Ruling 40. The goal types of the first core stay in the main library for now

Ruled on 10 December 2026. Since step 8 of the batch nothing outside `SafeAgents/Metrics/Goals.lean`
uses `GoalSpec`, `GoalPolicy`, `AimPolicy` and the `capability` built on the last (with
`capability_mapK`). Asked whether they leave the main library now or stay until the trial layer is
moved into it (plan task 2.18), with "stay" as the working default, the user answered: "2 keep."
They stay until task 2.18, which splits that file. Nothing new is built on them.

Applied in the plan: Section 1.6 (the entry of the batch); L6.

### Ruling 41. ρ = 1 for the candidates that are to satisfy the truncation axiom

Ruled on 10 December 2026, on question 1 of `notes/model-design.md`, Section 11.3. The options put
to the user: (a) the candidates that are to satisfy the truncation axiom (ruling 29) have ρ = 1, and
ρ ≠ 1 stays in the list as a candidate known to fail it; (b) ρ ≠ 1 is kept on a par by handing over
more at a cut, for a whole number ρ ≥ 2 the first ρ moments of the discounted sum beyond the cut;
(c) something else, for example not asking the axiom of long-term power. Recommended: (a). The user:
"a." The truncation axiom keeps its datum, the metric's own quantities (ruling 31). The degenerate
cases ρ = 0 and γ_r = 0 satisfy it too. The cost, as put to the user: the candidates with ρ = 1 have
no aversion to uncertainty across trajectories.

Not decided by this: no formula is adopted as a metric (plan decision 16); the moments stay a
proposal on paper for candidates with ρ ≠ 1; whether the refinement axiom is asked was not part of
the question. The result behind the ruling (in the paper's ranges the paper's long-term power
satisfies the axiom exactly when ρ = 1) is proved on paper and checked by computation, not in Lean.

Applied in the plan: Section 1.6 (the entry of the batch); Section 5.4; task 3.2; question 14 of
Section 10.

### Ruling 42. Who is counted: decided later; the datum at a cut follows the evaluation

Ruled on 10 December 2026, on question 2 of `notes/model-design.md`, Section 11.3, which was put
with the three candidates of ruling 28 and the table of the four proposed axioms: (i) a human alive
at no state changes nothing; (ii) a death does not raise L before it; (iii) L(s) does not depend on
humans not alive at s; (iv) truncation, with ρ = 1. The user: "decide later. note that in order for
(C) to fulfill (iv), we only need that the values at the cut represent the continuation values
computed from an arbitrary H. this is still one value per state (if rho=1). this should be allowed
by the framework. these values at the cut then of course need to be reestimated whenever someone
dies or gets born. also note somewhere that unborn people's welfare can still be taken into account
indirectly via the goals and choices of those alive."

Which of the four axioms are required is decided later, once the table is complete; all four stay
proposals. (Withdrawn by ruling 46: no axiom is required; the table is a result.) The datum of
the truncation axiom is the continuation value for the arguments of the
evaluation, among them the set H of the humans whose power counts: the axiom is asked of long-term
power computed with the same set H at every state, for every H, and for ρ = 1 the datum is one value
for each cut state. Candidate (C), which takes for H the humans alive at the state of evaluation,
then satisfies (iv) for ρ = 1 (derived once; the table said that it fails). The values at a cut have
to be estimated anew whenever someone dies or is born. The welfare of people not yet born can still
be taken into account indirectly, through the goals and the choices of those alive.

Open: the capability of a human who is not alive, which decides the entries of (ii) for (A) and (C)
(settled by ruling 46);
the robot's rule (5) under (C), where later choices are made with the set alive then.

Applied in the plan: Section 5.6; question 14 of Section 10.

### Ruling 43. A player's information state records its own action within a round

Ruled on 10 December 2026, on question 3 of `notes/model-design.md`, Section 11.3. A correlated
believed selection of several humans in one round is written as hidden sub-moves; so that a later
draw can depend on an earlier one, each player's information state records its own action for the
rest of the round. Nobody else's information contains it, the player's own choice never reads it,
and only the later factors of the joint law read it. The alternative put to the user was one joint
draw for the round by a mover that stands for the group. The user: "a." (the record). It is what the
trial has since step 7 of the batch (`SyncState.info`).

Applied in the plan: Section 5.1 (design principle 1; requirement R6); question 14 of Section 10.

### Ruling 44. The axioms that fail as printed: weaker forms now, limit theorems later

Ruled on 10 December 2026, after the private report on three failures of the paper's axioms
(composition additivity (I7) and (P8); the one-shot composition axioms (T8) and (L5); the delay
axioms (I6) and (P5)). The user: "find out which plausible weaker forms of I7, P8, T8 enforce the
paper's formulas or pin down other formulas uniquely. similarly for the other failures. if
necessary, focus on trajectory goals for now. and plan to later prove theorems about when the full
versions hold in the limit of gamma_h-->1 under special conditions, like under same-length
trajectory goals or presistent goals."

For each axiom that fails, the plausible weaker forms are listed, and for each form it is settled
whether the paper's formulas satisfy it and whether, with the remaining axioms, it singles out the
paper's formula or another formula; where goals as sets of states are intractable, for trajectory
goals first. The plan gets a task with statements to prove later, on when the full forms hold in the
limit γ_h → 1 under special conditions (trajectory goals of one length; persistent goals).

Status: done for now (10 December 2026). The results are in a private report, because it quotes
the unpublished paper; its hand proofs were re-derived by an independent check, which corrected
two statements and filled several gaps, and the corrected report was sent to the user. Applied:
task 3.11 of the plan (Stage 3, Phase A: the limit theorems); Section 3a of
`notes/normative-parameters.md` (the parameters and functions the weaker forms leave free).

### Ruling 45. The proposed principles are confirmed for now

Ruled on 10 December 2026, on question 4 of `notes/model-design-summary.md`, Section 13: confirm or
correct the proposed principles of ruling 32, P4 (generality stops at vacuity), P5 (what belongs
where), P6 (every model is someone's), P7 (no hidden laws), P9 (honest status) and P10 (faithful to
the sources, explicit about departures). The user: "on 4: those principles are good for now."

All ten principles now stand; P4 to P7, P9 and P10 "for now": they may be revised later like any
ruling, and until then they bind as P1 to P3 and P8 do. Their wording is that of ruling 32 and of
Section 3 of the introduction.

Applied: no plan or library text changes, since the principles state what the earlier rulings they
are drawn from already require; `notes/model-design-summary.md` (Sections 3 and 13, Appendix C)
and `notes/model-design.md` (Section 7.5) mark them as decided.

### Ruling 46. Goals do not end at death; a dead human does not choose; no axiom is required

Ruled on 10 December 2026, on the question put to the user after the table of births and deaths
was completed: which of the proposed axioms on who is counted are required (rulings 28 and 42).
The user:
"goals are independent of being alive, they can refer to being alive of course, but they can be
fulfilled when dead. e.g. i want my great great grandchildren to have a good life etc. a dead
person has either no decision nodes at all, or only one action ("remaining dead") if that is
technically necessary. we *do not* require axioms, we prove which candidates fulfill which axioms,
which axioms require which functional forms, and which are incompatible."

(a) *Goals and death.* A goal of a human does not depend on whether the human is alive: it may
refer to being alive, and it can be attained after the human's death. A dead human has no
decision nodes, or, where the representation needs one, a single action, "remaining dead" (the
"pass" of ruling 28). So recursion (1) and its generalisations run on unchanged through the states
after a death, with the dead human not choosing; the capability and the individual power of a
human who is not alive are given by the same formulas as for the living. Rules that end a human's
goals at death or set its capabilities to 0 do not fit this reading of goals. Whose power is summed
at which state (the candidates (A), (B), (C) of ruling 28), and any other term for a human who is
not alive in that sum, remain candidates.

(b) *Method.* No axiom is required. The work proves which candidates satisfy which axioms, which
axioms force which functional forms, and which axioms are incompatible (Principle 1, restated). The
question of ruling 42, which of the proposed axioms on who is counted are required, is withdrawn:
the table of births and deaths is a result, to be proved, not a menu.

(c) *Who chooses axioms* (the user, the same day): "personally if course i do have an opinion about
which axioms are more desirable than others, and that leads me in the search for candidates. but
ultimately society must choose axioms and this theory will then tell us what metrics result from
those choices." The user's views on which axioms are more desirable guide the search for candidates
and the order of the work; they are recorded as the user's working views (as the view that (C3)
matters more than (I7)), not as decisions of the project. The choice of axioms is society's; the
theory supplies what follows from each choice: which metrics a set of axioms forces, which
candidates satisfy it, and which sets are incompatible.

What follows, derived in the private catalogue of candidate axioms (part AG, Section 4.4; proofs by
hand, counterexamples computed; checked independently on 11 December 2026, and these statements
stand; a death presupposes that h is alive at some state outside the set where it is dead, and
the check corrected cells of other candidates): with the capability of (a), a death
that leaves the kernels unchanged (the bystander form of "no gain from a death") changes no
quantity under (A) and (C), so the axiom holds with equality, and it fails under (B) for ηρ > 0.
In the strong form, where the kernels may change because the dead human no longer acts while the
other humans' terms keep their law, all three candidates fail: a death raises L where the living
human was believed to choose noisily, or to walk into a worse state.

Applied in the plan: Section 5.6; question 14 of Section 10. Also `notes/model-design.md`
(Sections 6.6 and 11.3) and the introduction (Sections 11 and 13, Appendix C).


### Ruling 47. No sequential composition in the composition axioms; independent parallel evolution

Ruled on 11 December 2026, after the private review of weaker forms (ruling 44) had used the
sequential composition of models, and notes of a replaced session a serial product, for weaker
forms of (I7) and (P8). The user: "I rule out the sequential composition of models as an
operation for the composition axioms." The reason given: "if time goes on after the end of the
first model, then power metrics computed using that model already take into account the later
future via the continuation values stored in the terminal states of the model. A model whose play
ends while the world goes on is a truncated model; its terminal states carry the boundary data of
the truncation rulings 29 to 31. Attaching a second model there is not a composition of two
independent models whose powers could add. It replaces the boundary data by a finer description of
the same future. That is the subject of the truncation and refinement axioms, not of (I7), (P8),
(T8), (L5). And if nothing comes after the first model's end, there is no second model to attach."

(a) *No sequential composition.* The sequential composition of models (attaching a copy of a
second model at the terminal states of a first) is not an operation for the composition axioms
(I7), (P8), (T8), (L5). Attaching a model at terminal states is a refinement of the boundary data
of a truncated model (rulings 29 to 31; `notes/model-design.md`, Section 8.7), and belongs to the
truncation and refinement axioms. The weaker forms (I7-Q) and (P8-Q) of the private review are
removed, with every claim that rests on them; the review says what then remains as a derivation of
the outer transform and of the inner function at level I.

(b) *No serial product.* The user rejected the serial product of the replaced session's notes:
"It lets the human choose which component moves and freezes the other. In my model the points in
time where a human can decide are determined by nature (a threshold of a dynamical variable, or an
event rate depending on the continuously evolving state). Independent components evolve side by
side, and a race determines whose decision comes next." The weaker form (I7-N) built on it is
removed. The bound of Section 3 of those notes, 0 ≤ Δ_I ≤ ζ min(H₁, H₂) ld(1/γ_h) for persistent
goals in the synchronous product, is unaffected; it is to be checked before it is used.

(c) *Independent parallel evolution.* The product that the user's model calls for: "two models
evolving on the same continuous time axis independently side by side, with a race between their
decision points determining who moves next and in which of the two models." It was not defined in
the repository. The family of waiting-time laws (`notes/model-design.md`, Section 2.3) is not
closed under the race of two composite laws; the user: "This must be repaired, i.e., it must be
closed in this manner." Recorded in the plan as a task.

(d) *A proposal to examine, not a ruling:* the synchronous product may be justified as a
coarsening of the parallel evolution. The coarse model has an artificial clock with ticks at k·Δ;
at each tick every agent chooses a fine-level policy for the coming interval, which is the coarse
action, and the coarse transition is the law of the state at the next tick. The user's claims to
check: for independent components with product policies the interval law factorises,
exp(QΔ) = exp(Q₁Δ) ⊗ exp(Q₂Δ) with Q = Q₁ ⊗ I + I ⊗ Q₂, so sampling at common ticks gives exactly
the synchronous product of the sampled components; every coarse step has the fixed duration Δ, so
the obstacle of Section 2.3 does not arise; it is exact for the state at ticks only if the coarse
action set contains all closed-loop fine policies for the interval, and restricting it (one
emission level per period) changes the human's capabilities; goals are seen only at ticks, so the
discount is off by at most a factor e^(−ω_h Δ) per goal, and a goal that holds only between two
ticks is missed; Δ is a modelling choice, so the metrics must behave under refinement of Δ, or Δ
becomes a lever on the measurement; (I7) still fails in the sampled model, since a joint goal is
attained at the later of the two times.

(e) *To revisit:* which weakenings of (I7) and (P8), using the independent parallel evolution or
another realistic way of composing models, pin down functional forms.

What follows, from the private review of weaker forms (Section 2.10, added the same day; by hand,
checked by computation in a script, and checked independently the same day, with its corrections
applied here and in the review):

- On (a): in the paper's discrete models, after the removal, (I7) with a static component fixes the
  outer transform for every inner function and leaves the inner function free; on a domain of models
  with coverage (G1) and γ_h < 1, none of the composition forms examined (static component,
  replication, one length, ordinal, undiscounted) fixes the inner function (the one-length form does
  so only on models whose goals are sets of terminal states, and the undiscounted form only at
  γ_h = 1, where the strict part of (C3) fails); there it is fixed only by the delay forms of (I6).
  With these forms, equation (2) is not derived there without (I6) or a domain of models without
  coverage; whether another weakening of (I7) on the discrete models fixes it is not examined.
- On (d), the six claims: (1) holds for independent components with product policies (also for
  policies that change within the interval; with fixed durations the tick state must record what
  remains of a pending wait); the synchronous product of the sampled components is the sampled
  parallel evolution restricted to product policies. (2) holds for the coarse model; the obstacle
  moves into the coarse kernel (numbers such as e^(−ΛΔ), and the race within the interval for
  policies that react to the other component). (3) holds; the set of all closed-loop interval
  policies is infinite, so the coarse model is not finite, and one action per period lowered a
  capability from 0.786 to 0.428 in an example. (4) holds: for persistent goals e^(−ω_h
  Δ)·C ≤ C′ ≤ C; other goals can be missed, at every Δ if they hold only at an instant. (5): with
  the factor e^(−ωΔ) per tick, C′ tends to C as Δ → 0 for persistent goals and grows when Δ is
  divided by an integer; a sum over ticks with the weight Δ tends to the time integral, and with the
  weight 1 it differs from that by exactly log₂ Δ (L by ρ log₂ Δ); a goal held on a short interval
  is seen or missed depending on Δ, not monotonically. (6) holds: for persistent goals the pair's
  capability is at least the product, with equality only where ω_h = 0 or one goal holds at the
  present tick; the sampling also loses the form with a component decided at once.
- On (e): (I7) fails on the parallel evolution itself for every rate above 0. With a component
  *decided at once* (one event of duration 0, then static: a static component with a random state;
  durations 0 exist by ruling 38), capabilities multiply exactly, equation (2) satisfies this form
  of (I7), and with the first claim of Proposition 2 it forces equation (2) on models with coverage
  (G1), λ and ζ left, without a delay axiom. Reading the pair as "each goal attained while it is
  relevant" (way out (e) of `notes/power-axiomatics.md`) does the same on the parallel evolution if
  the first claim of Proposition 2 applies also to the product with its conjunctions; its
  conjunction is not a set of states (in the timing of (1) it is attained at τ₁ + τ₂). At level P,
  for one human, these give P = μ·I.

Applied (11 December 2026): the private review of weaker forms (Sections 0, 1, 2.3, 2.4, 2.7 to
2.10 and 6; its check record and scripts annotated), the private catalogue parts IT (IT-18 to
IT-20) and FC, the private draft of part (e), the private report on three failures (Section 7);
publicly the plan (task 2.19, new; task 3.11; the note on the rulings), `notes/power-axiomatics.md`,
`notes/questions.md` (E2, E7), `notes/normative-parameters.md` (rows N17 and K6),
`notes/model-design.md` (Sections 2.3 and 2.11) and `notes/what-belongs-where.md`.

### Ruling 48. A fully general type of duration law; the world time in the state

Ruled on 11 December 2026 (about 22:35 UTC), on the repair that ruling 47 (c) asked for (the
family of waiting-time laws is not closed under the race of two composite laws, and after a race
the loser's remaining wait depends on the winner's time). The user: "regarding the parallel
models: the framework must use a fully general type of duration law. the current world time can
easily be assumed part of the state since models are acyclic anyway."

(a) *A general type of duration law.* The framework does not restrict the laws of waiting times
to a family (the three pieces of `notes/model-design.md`, Section 2.3, and their finite mixtures
of sequences). The type of duration laws is fully general; the finite family stays as one
instance of it (exact arithmetic over a field), not as the definition. So the closure of a
family under races, and the table of numbers e^(−r·d) that such a family needs over a field
without an exponential (plan task 2.19 (a), as corrected after the independent check), are no
longer requirements of the framework; they remain results about that instance.

(b) *The world time in the state.* The current world time may be taken as part of the state.
Models are acyclic (the rank law), so this adds no cycle. With the time in the state, what remains
of a pending wait after a race is the law of that wait given its age, and the age is the current
time minus the time at which the wait began, both read from the state; the product needs no
separate record of ages.

Applied (11 December 2026): plan task 2.19 rewritten; `notes/model-design.md`, Section 2.3 (the
note "To be repaired"); `notes/what-belongs-where.md`; HANDOVER. How the core represents a
general duration law (the event game form and its weight function on laws) is worked out under
task 2.19 before Checkpoint 2, since it changes the core.

Applied in the core (12 December 2026; public `da12471`): `notes/model-design.md`, Section 2.14,
checked independently. `EventGameForm S X K D` takes the type of laws as a parameter with the
finite family as default; the core asks only `NoWait` and `WaitWF` of it; `TimeInState` puts the
fixed duration on the moves that end an event and keeps the time along sub-moves (the first
version, with the fixed duration on every move, excluded every form with a sub-move); probability
measures on [0, ∞) over the real numbers are an instance, with the Laplace transform as the
standard weight. No statement changed for the finite family; `Trial`, `Examples` and `Audit` are
unchanged.

### Ruling 49. Task 2.3 takes the embedding of the library's trees

Ruled on 12 December 2026. The user noted that the worlds of the responsibility library need no
rewriting once a wrapper exists: "it makes no sense to rewrite existing worlds from Responsibility
as they exist already and should be usable rightaway once the wrapper code for Responsibility is
written, right? what's the status regarding the latter?" Told that the unfolding model → tree
existed only against a structural copy of the library's tree type and that the embedding tree →
model was held by no task, and asked whether to add it to task 2.3 and do task 2.3 now, against
the real library, the user answered: "yes, add the wrapper".

Applied (12 December 2026): plan task 2.3 (the embedding, its statements, embedded library
examples, the trial file against the library's own tree type), Sections 1.6 and 5.7;
`notes/what-belongs-where.md` (entry 49); HANDOVER. The library `Responsibility/` is read and
built by the trial, never edited.

### Ruling 50. No exact module for stationary examples (question B3)

Ruled on 13 December 2026. Asked whether, besides reproducing stationary (cyclic) examples by an
event cut with an error bound, an optional exact module outside the core should certify the unique
non-negative solution of V = c + KV for a fixed policy, the user answered: "Not needed". Stationary
examples are reproduced only by an event cut with an error bound (option (a) of B3).

Applied (13 December 2026): `notes/questions.md` (B3); HANDOVER. The checkpoint note need not
propose moving B3.

### Ruling 51. All results of the steerability note not yet placed go into task 4.5 (question C30)

Ruled on 13 December 2026. Asked where Propositions 1, 4, 5, 6, 8, 9(b)–(c), 14 and 15,
Observation 1 and Remark 1 of the steerability note belong (neither scope of question C16 names
them; Proposition 7(b) uses Proposition 8(a)), the user answered: "All into task 4.5".

Applied (13 December 2026): `notes/questions.md` (C30); HANDOVER. Plan task 4.5 widened (14
December 2026).

### Ruling 52. A trajectory prevention goal is a trajectory of complements (question C31)

Ruled on 13 December 2026. Asked what the j-th step of a trajectory prevention goal (c¹, …, cᵏ) is
when an event has several robot moves or none, the user answered: "make is as analogous to
trajectory goals as possible, in particular regarding the recursive computability. can we not
conceive of this as a trajectory of "complements"?" Asked to confirm the reading (step j is the
j-th event, delimited by the waypoints that trajectory goals use, so that it follows what task 3.8
settles for question B4; computed by the move-reading automaton, one cell per waypoint move) and
what "the robot's behaviour in event j lies outside cʲ" means, the user chose "Cells of per-event
behaviour": the cells partition the robot's whole behaviour within one event (the tuple of its
moves in that event, possibly empty), as the cells of a trajectory goal partition landing states.

Consequences, to be specified in task 4.5: question D18 (one fixed partition of the robot's single
actions) is replaced for prevention goals by a partition of per-event behaviours; the automaton of
`Trial/Steer/Sequential.lean` reads a whole event before it consumes a cell; the hypothesis
`OneRobotMovePerEvent` is no longer needed for the definition, and on forms that satisfy it the two
definitions agree when each cell of single actions is read as the cell of one-move behaviours.

Applied (13 December 2026): `notes/questions.md` (C31); HANDOVER. Plan task 4.5 (14 December
2026).

Found in task 4.5 (25 December 2026): on forms with one robot move per event the two definitions
agree if, in addition, every move into a terminal state is a waypoint move
(`eventCapOpt_eq_prevCapOpt`); without this they can differ (`not_agreeAllForms`).

### Ruling 53. In an embedded tree each decision is an event by default (questions C33, C6)

Ruled on 13 December 2026. Asked which of four readings of the default of C6 the flag of an
embedded tree takes, the user answered: "i can't judge that as i don't understand it. there must
be a clear unambiguous way to decide how this is done properly." A first derivation by the main
session (one tree is one event, by the default of C6, hence a closing move before each outcome)
was challenged: "i can't judge that as i don't understand why the tree would be one event. isn't
every decision a player takes in the extensive form tree an event?" The main session explained
that a tree has no clock: successive nodes may be decisions that follow each other in time, or
simultaneous decisions written one after the other with the earlier move hidden by an information
set (the library's rock-throwing example). Asked who decides which decisions share an event, the
user chose: by default every decision node is its own event (every move a waypoint); the modeller
may declare a group of decisions simultaneous, which makes them one event.

This replaces the clause of the default of C6 "moves that land in an outcome node carry the flag;
under this reading a whole embedded tree is one event". Consequences: reading (d) of C33 is the
default; `WaypointBeforeEnd` holds under it; the embedding of `Trial/Resp/Embed.lean` keeps the
flag as an argument, and the declared simultaneous groups are that argument. For task 4.4,
"within an event" covers a declared simultaneous group, so the order dependence that C6 records
for some responsibility measures concerns declared groups only; between events the order is part
of the model.

Applied (13 December 2026): `notes/questions.md` (C6, C33); HANDOVER. Plan task 4.4 (14 December
2026).

### Ruling 54. Updating rules are candidates, studied axiomatically (questions C34 to C36, C32)

Ruled on 13 December 2026. Asked what the AI player should do after an observation to which its
model gives the probability zero, the user answered: "who says that the ai updates like that?
updating rules are not fixed by the framework, just like decision rules aren't. we study them in
the same axiomatic way as we study metrics. we need axioms and candidates and theorems for them".

So a rule by which an AI player updates its beliefs, its memory or its model is a parameter of the
AI player, like its decision rule. Bayesian conditioning (the filter of `notes/mind.md`) is one
candidate. The method of ruling 46 applies: candidate updating rules, candidate axioms on them, and
theorems on which candidates satisfy which axioms and which axioms force which rules; no axiom or
candidate is required or chosen. Consequences: questions C34 (beliefs after observations of
probability zero), C35 (a memory that does not tick) and C36 (whose model the filter runs on) are
withdrawn as questions to the user; their options become candidate axioms or readings of axioms
(defined after observations of probability zero; agreement with conditional probability where the
observation has positive probability; calibration against another model through an interpretation
map), and the results say which candidates satisfy them. The same holds for question C32 (how an
aspiration crosses unobserved events), which is part of a candidate decision rule.

Applied (13 December 2026): `notes/questions.md` (C32, C34 to C36); plan task 2.5; the agent of
tasks 2.5, 2.6 and 2.10 (phase 2) was told; HANDOVER.

### Ruling 55. Simultaneous events of the two components form one joint event (question C37)

Ruled on 13 December 2026. Asked whether, in the independent parallel evolution, events of the two
components at the same instant are ordered (one counts as just before the other) or form one joint
event in which neither component sees the other's result of that instant and goals are evaluated
after both, the user chose "(b) one joint event". This matches ruling 53 (decisions declared
simultaneous form one event) and the independence of the components.

Consequences: the product of task 2.19 carries the pending draws in its state, so that a tie is
known when the first of its events is drawn (the variant `parA` of `notes/parallel-evolution.md`,
Section 2.10, and more); the order of the components is not the rule; the comparison with the
synchronous product and the examples on ties are stated for the joint event.

Applied (13 December 2026): `notes/questions.md` (C37); the agent of task 2.19 phase 2; HANDOVER.

### Ruling 56. The main domain: discrete times with events of duration 0; primary for the framework's results

Ruled on 13 December 2026, in the user's review of the statements of part (e). Asked whether
events of duration 0 can be allowed in the discrete models, the user accepted the four
consequences listed below and asked to add the domain; asked whether it is primary, the user chose
"Primary; paper on first": it is the primary domain for the framework's own results, and the first
domain (the EMPO paper's synchronous stochastic game) stays the domain on which the paper's claims
are checked, since the paper states them there. Results that differ between the two domains are
stated on both.

**The main domain** (a name to be fixed in `NAMES.md`): event game forms with the world time in the
state, whose waits are fixed durations 0 or 1, with the goal and policy data and coverage of the
first domain (coverage replaced by weak coverage, ruling 59); the first domain is contained in it
(corrected by ruling 62: it is the part with synchronous rounds, coverage and durations 1). The
consequences, each by hand and not checked:

1. *The product is the independent parallel evolution `parA` (task 2.19, ties by ruling 55).* The
   synchronous product leads out of the domain. The user: "parA is the main form of product we use
   as it is the most realistic one". On the first domain `parA` agrees with the synchronous
   product (stated in task 2.19, not proved).
2. *"One step later" is read as "one unit of time later"*: in the strict part of (C3) and in every
   delay axiom. A sketch: if capability depends only on the law of the time at which a goal is
   reached, a chance event of duration 0 must commute with a wait, which forces f ∘ F to be
   affine in the form of Proposition 1, C(s) = f⁻¹(a·E f(C(s′)) + b) at a step of duration 1. The
   paper's form (f the identity, a = γ_h) satisfies it.
3. *The values of capabilities fill [0, 1]* (a chance event of duration 0 reaches a goal with any
   probability), so the gap between γ_h and 1 is gone. Proposition 1 then works on an interval.
   The reading (I6n) then conflicts with (I2a); the user: (I6n) is "just for bookkeeping anyway, not
   meant as a serious axiom".
4. *The levels T and L weight by time*: a state that lasts no time contributes nothing. The user:
   "T and L must weight by time *anyway* to fulfill the time-refinement axioms we will have".
   Decision 2 of the plan already aggregates long-term power as a time integral in continuous
   time. The refinement axiom of ruling 30 does not force this by itself (the response of a part
   absorbs its inner states); an axiom that a refinement of time (inserting an event of duration 0
   that changes nothing else, or splitting a wait) leaves the metrics unchanged is added as a
   candidate.

What it gains: (I7-Z), the parallel evolution with a component decided at once, becomes available in
the discrete setting, and with separability it gives equation (2) without a delay axiom (Proposition
Z2 of the private review of weaker forms; whether its proof carries over unchanged is to be
checked).

Applied (13 December 2026): plan (the principle on domains, task 2.1 (b), new task 2.20); HANDOVER.

*Corrected (14 December 2026) by ruling 82: the framework's results are stated on the general
domain, which allows duration 0; the domain above is not the primary one.*

### Ruling 57. The discount rule is part of the object

Ruled on 13 December 2026, in the user's review of the statements of part (c). The general objects
took the metric's discount rule (`DiscountRule`) as an input beside the world model, the record and
the policies. The user: "the discount rule is part of the metric so i don't understand why you
mention it separately". It was an input only because a rule is written in terms of each model's own
players and states, and an object is one function for all models. Asked whether to make it part of
the object, the user chose "Fold into object": each general object has a component that gives, for
each model, its discount rule, and the object no longer takes a rule as an input. "The same rates in
all models of one modeller" (ruling 20 (ii)) becomes a property of that component. On the first
domain nothing changes: the discount factors are already parameters of the candidate inside the
object.

Applied (13 December 2026): plan task 2.1 (c) (noted; the trial file `Trial/Power/Objects.lean`
and the statements of part (e) follow in phase 2 of part (e)).
Applied (14 December 2026): a field `rule : RuleFamily K` (one rule for each world model) in the
nine general objects of `Trial/Power/Objects.lean`, whose values take no rule; the same rates as
`RuleFamily.SameAlong`, along a correspondence of players and states; the objects of the first
domain unchanged (`notes/model-design.md`, Section 8.1a).

### Ruling 58. The weight of a counted player is in the modeller's record

Ruled on 13 December 2026, in the same review. In coarse models a player may stand for a group of
humans (task 2.13), so the aggregates over humans need weights, and axioms that deal with them; the
user: "only for the latter [what we ultimately want, not the paper's reading] we need weights and
axioms dealing with them". Asked where a counted player's weight lives, the user chose "In the
record": a weight per counted player in the modeller's record of the other players (`HumanModel`),
default 1, which the coarse model supplies (how many humans a player stands for); the general
objects of the levels P, T and L read it; the weighted axioms are written for the general layer
only; the objects and axioms of the first domain stay unweighted, as in the paper.

Applied (13 December 2026): plan task 2.1 (c) (noted; `Trial/Models/Humans.lean`, the objects and
the weighted axioms follow in phase 2 of part (e)).
Applied (14 December 2026): a field `weight` of `HumanModel` (every builder gives 1; the predicate
`UnitWeights`), positivity as the hypothesis `PosWeights`; `IsSync` and `IsMain` ask unit weights;
the explicit weights of `Weighted.lean` linked to the record's (`notes/model-design.md`, Section
6.8).

### Ruling 59. Weak coverage on the main domain; goal persistence as an axiom

Ruled on 13 December 2026, in the user's review of part (d). The delay leads out of the first domain
because the new state lies in no goal. The user: "maybe we should think again closely whether we
really need coverage or whether some weaker form of it would suffice to avoid infinities and avoid
this issue?" Coverage does two things: it keeps individual power finite (I = −∞ exactly when every
capability of the human is 0), and it is the paper's (G1). Asked whether to use a weaker condition
on the main domain, the user said "yes. and make goal persistence also an axiom."

(a) *Weak coverage* (WC) replaces coverage on the main domain (ruling 56): at every state every
counted human has at least one goal with positive capability; at terminal states this is coverage.
The domain is then one of admissible pairs of a model and a robot policy. The first domain keeps
coverage, as the paper's (G1). By hand, not checked: WC is exactly what keeps I finite; it is
closed under the delay, adding a goal and adding a human (who satisfies it); it is not closed under
products for goals that are not persistent; under it the printed delay axioms have instances; the
conflicts of (I7) and (P8) with the levels below remain, since a larger domain adds instances.

(b) *Goal persistence* (GP) is a named axiom, a predicate on models and not a clause of a domain:
along every play, once a goal's target is reached the play stays in it. Statements are made with and
without it (ruling 46). By hand, not checked: under (GP), WC is closed under the synchronous product
and `parA`.

Applied (13 December 2026): the agent of task 2.20 (phase 1, the specification); plan task 2.20.

### Ruling 60. General results are offered to Mathlib (question B8)

Ruled on 13 December 2026. Asked whether general, game-free results (lemmas on finite distributions
over ordered fields, rank-based linear systems) are offered to Mathlib, to `GameTheory.Math`, or
stay here, the user chose the default: "Offer to Mathlib", in one batch of module files (plan rule
13a); nothing to GameTheory unless its maintainer asks (B7).

Applied (13 December 2026): `notes/questions.md` (B8).

### Ruling 61. "Legal" becomes "IsPolicy" (question D3)

Ruled on 13 December 2026, in the user's review of the Class D questions. The user: "what i don't
get is the legality thing. how could a policy be illegal? why do we have a concept of legal vs
illegal actions suddenly?" The predicate only says that a weighted list is a genuine policy: weight
only on the actions of the menu, and a probability where the menu is not empty; it is a predicate
because a policy is typed as a plain weighted list over one global action type. Asked whether to
rename it, the user chose `IsPolicy`. The names `Profile.Legal`, `legalB`, `exists_legal`,
`StatePolicy.Legal`, `LegalAtDraws`, `InfoPolicy.LegalOn` and the related ones are renamed in the
one core batch at Checkpoint 2 (with `NAMES.md`); "legal" is not used for it in new text.

Applied (13 December 2026): `NAMES.md` (noted).
Applied (14 December 2026): task 2.18, in the core, the trial files and the documents; every
rename is listed in `NAMES.md`, Section 5.4.

### Ruling 62. Time refinement in the instant reading (question QM2); no round clauses (QM1)

Ruled on 13 December 2026, on the questions of the specification of task 2.20
(`notes/tick-domain.md`).

(a) QM2. Inserting an instant at which nothing happens changes no metric; splitting a wait into two
with a state in between cannot leave power unchanged if T reads P only at the states where events
start, since in the middle of a wait the goals are nearer. Asked which form the candidate axiom of
time refinement takes, the user chose "Instant reading": T reads P at every instant, with the time
already waited a part of the state (as `parA` keeps it), so that the state inserted by a split is
the state one unit into the wait; the axiom covers insertion and splitting. This is the reading of
decision 2 (long-term power as an integral over time). That the split is then invariant is by hand,
not checked.

(b) QM1. Asked whether every event of the main domain is a synchronous round, the user asked
whether this is a technicality. Largely it is: no value of a metric changes; what changes is which
models are admitted (without the round clauses also models in which the players do not all see the
state when an event starts or do not move in the fixed order, and the products by `parA`, whose
joint events are two rounds in a row). The working default of the note stands: no round clauses.
Ruling 56's "the first domain is its part without events of duration 0" is corrected to "the first
domain is contained in it": it is the part with synchronous rounds, coverage and durations 1.

Applied (13 December 2026): `notes/tick-domain.md` (QM1, QM2); ruling 56 (wording); plan task 2.20.

### Ruling 63. The robot-policy basis of C and of L are candidates (question D9)

Ruled on 13 December 2026, in the user's review of the Class D questions. D9 proposed two separate
parameters: the policy model of the AI players under which power is evaluated, and the policy that
generates the path law. The user objected that L is just as hypothetical as P, and that two
unconditional robot policies as inputs make no sense; then: "we should define several candidates
for C that differ in what robot policy the robot or analyst uses as a basis for its computation
(passive, the one the robot actually plans to use, adversarial, or switching to passive/adversarial
with some per-time probability, etc.). likewise, we should define several candidates for
L-as-a-function-of-P that differ in what robot policy is used for the time-and-uncertainty
aggregation of P."

(a) Capability. A candidate C carries a robot-policy basis: the behaviour of the AI players under
which the robot or the analyst computes the humans' capabilities. Candidates: passive, planned (the
policy the robot plans to use; the paper's), adversarial, switching (the planned policy, left for
the passive or the adversarial one with a given probability per unit of time), and others. Each
basis gives a separate candidate (ruling 46); the basis is part of the object, as the discount rule
is (ruling 57), not a free input. Since the objects of part (e) read the planned policy `πr`, a
basis is a map from the planned policy to the policy evaluated (constant for passive), or a worst
case over policies (adversarial).

(b) Aggregation. A candidate L, as a function of P, carries a robot-policy basis for the
aggregation of P over time and uncertainty, with the same candidates.

(c) The paper's form is "planned" in both. Decision 13's sentence "Two parameters are kept apart:
the policy model under which power is evaluated, and the policy that generates the path law" is
replaced by (a) and (b). The candidate theorem of D9 now reads: with a basis of C that does not read
the planned policy (passive, adversarial), the planned basis in L, ρ = 1 and β_r = ∞, committing in
advance gains nothing (P is then a fixed function of the state, and the robot faces an ordinary
Markov decision problem); task 3.6.

(d) Not ruled; the specification proposes defaults for each: what "passive" is (a designated
behaviour of the AI players, a datum of the model or of the metric); adversarial in C as one worst
case per human and goal, or one adversarial behaviour against all at once; the adversary's
information (the AI players' information states, or the state); switching once and for good, or
afresh at each step; with "planned" in C or L the planned policy depends on the metrics, so one
joint backward induction computes both (unique under the tie rule, D10); whether the basis is set
for all AI players together or for each; in a modeller's model it concerns the open policies of the
modeller's own movers (rulings 9, 17).

Applied (13 December 2026): plan decision 13 and Section 5.6; question D9.

### Ruling 64. The tie rule weights by action volume (question D10)

Ruled on 13 December 2026, in the user's review of the Class D questions. The default of D10 (the
tie rule is a parameter of the decision rule, never of the core; for β_r = ∞ the named default is
the uniform distribution on the actions of largest value) is kept, with the user's change: "keep,
with "uniform" replaced by "weighted by action volume" in the weighted case". In models with
weighted actions (step G6 of the path of generalisation) the default puts on each best action a
probability proportional to its volume; without weights this is the uniform distribution. It is
still the limit of the rule if the softmax rule weights each action by its volume, π(a) ∝ w_a 2^(β
Q(a)); the unweighted rule is the case w ≡ 1.

Applied (13 December 2026): plan decision 13 (amendment of Checkpoint 0) and Section 5.6; question
D10.

### Ruling 65. Optima on information states (question D11)

Ruled on 13 December 2026, in the user's review of the Class D questions. D11 proposed that the
theorems on the steerability overseer, the aspiration-driven AI player and brackets of optimal
values assume that the optimiser observes the state, as the sources do. The user chose instead to
restate every such result on information states from the start. The optimum ranges over the
optimiser's policies on its information states; the sources' state-wise results are the special
case in which the optimiser's information map determines the state; where a result does not carry
over, the state-wise value is stated as a bound (a ceiling for maxima). Since optima under imperfect
information range over whole policies and are not taken state by state, the proofs of the sources
do not carry over as they stand; each result is worked out anew (for instance through the
optimiser's beliefs about the state, with recall as in D8), and the work reports which results hold
on information states and which hold only in the special case.

Applied (13 December 2026): plan Sections 5.3 and 5.6 and the aspiration strand; question D11.

### Ruling 66. The drafts are current but not fixed (question D16)

Ruled on 13 December 2026, in the user's review of the Class D questions. Asked whether the copies
of the design document (29 November 2026), the trajectory-power note and the nested-model drafts
(`paper2.tex`) are current, the user answered: "they are current, but not set in stone. they were
just first drafts. now we'll do all that properly. that's part of the purpose of this lean project".
The copies are the current versions. The default of D16 is amended: a difference between the plan
and a draft is not by that fact an error of the plan. It is recorded and settled on its merits;
where the formalisation finds a draft wrong or improvable, the formalisation's version stands and
the finding is reported, as for the paper's claims.

Applied (13 December 2026): plan Section 8 (the rule on copies); question D16.

### Ruling 67. The trajectory-power note: F(w) and the value of information (question D17)

Ruled on 13 December 2026, in the user's review of the Class D questions. Asked whether the
uninformed correction F(w) and the note's section on the value of information (its Section 9) are
formalised, the user chose both (the default was F(w) only). F(w) is a definition over ℝ, with F(w)
= 1 for w ≤ 1; the section on the value of information is formalised at Stage 3 with the rest of the
note's material, its statements specified first and checked like the others.

Applied (13 December 2026): plan Section 5.5 (after F(w)); question D17.

### Ruling 68. Realisability by a group: (u) in the analyst's finest model, (j) elsewhere (question D23)

Ruled on 13 December 2026, in the user's review of the Class D questions. Asked which reading of
realisability the wording of plan Section 5.1 takes when a coarse player stands for a group, (u)
(each member acts on its own information and the message actions available to it) or (j) (a joint
behaviour that reads the tuple of the members' information states and so pools their information),
the user answered: "what i want is that the analyst's finest model only has (u) but that a coarse
model and also a robot's finest model allows (j) because the communication acts might simply not be
resolved by those models."

So the reading depends on the model, not on whether a player is believed or one of the modeller's
own movers: in the analyst's finest model, where communication is resolved into message actions,
only (u) is admitted; in a coarse model, and in the finest model of a robot (or of any modeller
other than the analyst), (j) is admitted as well, since such a model need not resolve the members'
communication. Not ruled, for the specification: when a (j)-behaviour of a coarse model counts as
justified by the analyst's finest model (presumably when the members realise it there under (u) with
message actions), and the bounds that hold when it is not (the "one-sided bounds" of Section 5.1).
The trial's statements under both readings (`notes/two-level-models.md`) stand unchanged.

Applied (13 December 2026): plan Section 5.1; `notes/two-level-models.md` (H2); question D23.

### Ruling 69. The bases of ruling 63: passive, adversarial, switching

Ruled on 13 December 2026, on the points that ruling 63 (d) left to the specification. The user:
"'passive' should be represented by an arbitrary reference policy. 'adversarial' for C should mean
per goal, 'adversarial' for L should mean minimizing L. 'switching' should represent the 'turning
permanently defunct/evil' idea, so it happens at most once and there is no switching back" (inner
quotation marks changed to single ones).

(a) Passive: a reference policy of the AI players, arbitrary, a parameter of the basis (the
candidate is one for each reference policy); "doing nothing" is one choice of it, not a datum the
framework fixes.

(b) Adversarial in C: a worst case per human and goal, C_h^adv(s, g) = min over the AI players'
policies of C_h(s, g) under that policy; different goals may have different minimisers.

(c) Adversarial in L: at each state s, L^adv(s) is the minimum over the AI players' policies of L(s)
computed with that policy as the basis of the aggregation; one minimiser for the whole aggregation
from s, not a minimum taken separately at each later state.

(d) Switching: from the planned policy to a fixed alternative (the reference policy of (a),
"defunct", or an adversarial one, "evil") at most once and permanently, with a given probability per
unit of time of switching while not yet switched; whether the switch has happened is part of the
state of the computation. The switch probability and the alternative are parameters of the basis; on
the main domain the probability is per unit of time, so an event of duration 0 carries no switch
(ruling 56).

Still open for the specification: whose information the minimising policies of (b) and (c) read (by
ruling 65 the AI players' information states, unless the specification shows a reason otherwise),
and what "adversarial" means for the alternative in (d) (the minimiser of (b) per goal, or of (c)).

Applied (13 December 2026): question D9; the phase-2 briefs of part (e) and task 2.20.

### Ruling 70. The rescaled scales, reading A with 1/η on T (question B1)

Ruled on 13 December 2026, in the user's answers to the questions needed at Stage 3. Asked which
scale the framework's main definitions use, the user chose "Rescaled, A + T": the factors 1/ζ in
front of I_h, 1/ξ in front of P, 1/η in front of T and the corresponding factor in front of L, each
level built on the rescaled level below (reading A). Each rescaled quantity is the paper's divided
by a fixed positive constant once ξ and η change their numerical meaning (ξ = ζ ξ₀, η = ζ ξ₀ η₀ in
terms of the paper's values ξ₀, η₀), so no ordering changes; a common delay γ of all goals shifts
every level by ld γ, and a certain trajectory has L = T. The default of B1 holds for the rest: ξ, η
and ρ keep their letters, with the changed meaning recorded in `NAMES.md`; the paper's symbols keep
the paper's meaning and the rescaled quantities carry a distinguishing mark (plan rule 5) until
point (iv) is settled; theorems give the conversion; the exact layer is stated on the quantities
without logarithms, with natural-number exponents, and covers both scales.

Which robot policy goes with the rescaled L is question B2.

Applied (13 December 2026): plan Section 3.3 and decision 7 (pointers); question B1.

### Ruling 71. The robot's policy on the rescaled scale is derived from axioms (question B2)

Ruled on 13 December 2026, in the user's answers to the questions needed at Stage 3. Asked which
form the robot's power-law policy takes once L is rescaled (ruling 70): (a) the paper's formula
applied literally to the rescaled L, (b) the paper's policy with β_r measured on the scale of the
rescaled L, or (c) the paper's policy with the paper's β_r, the user answered: "don't fix it, rather
derive it from suitable axioms".

So, as for metrics (ruling 46) and updating rules (ruling 54), the decision rule of the AI players
is studied axiomatically: (a), (b) and (c) are candidates (in the exact layer (b) and (c) are one
definition with the exponent as a parameter; (a) is a different family), with candidate axioms on
decision rules and theorems on which candidates satisfy which axioms and which axioms force which
form. Candidate axioms to be specified include, for example, invariance of the chosen policy under a
rescaling of L together with its parameter, dependence on an action only through the law of L at its
successors, and a choice axiom of Luce's kind; none is required. Until the theorems exist, the trial
and the examples state which candidate they use.

Applied (13 December 2026): plan task 3.2; question B2.

### Ruling 72. Corollary 1 for any initial level of individual power (question C2)

Ruled on 13 December 2026, in the user's answers to the questions needed at Stage 3. Asked whether,
on the rescaled scale of ruling 70, the "last bit" of Corollary 1 is a binary choice (bound k ≤
2^(ξ/ζ) − 1) or one rescaled unit (bound k ≤ 2^ξ − 1), the user answered: "generalize it into a
corollary about any initial level of I". The corollary is stated for an arbitrary initial level x of
the individual power: reducing one person's power from x to 0 cannot be made up by raising the
powers of k others, each at x, to any values. By hand, the bound is k ≤ 2^(ξx) − 1 on either scale
with ξ in that scale's meaning (from k · 2^(−ξx) ≤ 1 − 2^(−ξx)); the two readings of the question
are the cases x = 1/ζ and x = 1 on the rescaled scale, and the paper's statement the case x = 1 on
its own. The log-free form is stated with 2^(−ξx) as the quantity; "bit" is kept for a binary
choice.

Applied (13 December 2026): plan task 3.7; question C2.

### Ruling 73. The examples of the dynamic-consistency note with η = 1 (question C3)

Ruled on 13 December 2026, in the user's answers to the questions needed at Stage 3. The default of
C3 (which examples, at which stage) is kept, except the scale: the user chose "Use η = 1", so the
examples are recomputed with η = 1 on the rescaled scale rather than with the note's η = 2. Their
values are then in general irrational: the examples are stated over ℝ, with closed forms or
certified bounds in place of the exact rationals, and the exact variant of Tree 1 recomputed in
Stage 0 (1237/950 against 47/36) is recomputed. The notes themselves are not rewritten; the project
records the conversion.

Applied (13 December 2026): plan task 3.7 and the design examples (pointer); question C3.

### Ruling 74. Questions E1, E3 and E4 on the EMPO paper

Ruled on 13 December 2026, in the user's answers to the questions needed at Stage 3.

(a) E1. Proposition 10's per-step term: the user chose "Typo: 2^(αy)". The term is −2^(αy) with α =
−ξη and y the individual power in bits, as equations (3) and (7) give. The proof's later
approximations build on y^α and are to be redone; whether Proposition 10 holds as stated with the
corrected term is to be checked, and it is not called the paper's result before that. Proposition 10
may now be scheduled in task 3.7, after its cyclic form is treated (question B3, ruling 50) and
question E5.

(b) E3. Proposition 9's proof: "Check later". The default stands: Proposition 9 stays out of task
3.7 until the user fixes its reading; the framework never states that the power-law policy maximises
L; Tree 1 of the dynamic-consistency note becomes a design counterexample, over ℝ with η = 1 (ruling
73).

(c) E4. The hedge against corruption: the user chose "Switching only". The hedge is the switching
basis of rulings 63 and 69 (from the planned policy to an adversarial alternative, "evil", or to the
reference policy, "defunct", at most once and for good, with a probability per unit of time).
Neither the sign-flip of the paper's sentence nor the note's flip of the two terms of equation (7)
is defined in the framework; the finding about the literal reading (a corrupted future counted at
the reciprocal of its cost) stays a finding of Class E.

Applied (13 December 2026): plan Section 5.6, decision 13, tasks 3.6 and 3.7, Stage 3 checkpoint;
questions E1, E3, E4.

### Ruling 75. The open points of part (e) phase 2: least values, switching, weights, durations

Ruled on 14 December 2026, on the questions without a working default that part (e) phase 2 left
(plan task 2.1 (e), Result; `notes/robot-policy-bases.md`, Section 8).

(a) Least values. The theorems of Stage 3 state adversarial bases with the predicate "v is the least
value" (form (i)); the infimum over ℝ is its instance where it exists (proved:
`adversarialInf_isAdversarial`); the least value over a finite list of policies only where a model
supplies one.

(b) Switching during a random wait. The switch is drawn jointly with the wait, like a competing
clock: the weight of a move with neither a switch nor the end of the discount is the discount weight
at the rate ω + λ, E e^(−(ω+λ)d), exact for every law of waits.

(c) W1. For groups whose members complement each other, the plain split and the split with a law for
the parts' values are both candidate axioms (ruling 46); theorems state which they use.

(d) W2. The transfer axiom (P6a) and the limited trade-off (P7a) compare entries of equal weight
only, for now; versions for unequal weights are added if a result needs them.

(e) D1. (T3) for durations compares a shared entry at the same clock time (the entries before it of
equal total duration).

(f) D2. Duration enters L only through T: L reads the law of T, and the time weighting happens once,
in T.

Applied (14 December 2026): plan task 2.1 (e); `notes/robot-policy-bases.md`, Section 8.

### Ruling 76. Two additions enter the core before the freeze (question K1 of Checkpoint 2)

Ruled on 14 December 2026, at Checkpoint 2. Asked where two results of the Stage 2 tests should go
(the constructor `GameSig.withMemoryFor` of `Trial/Aspiration/Rule.lean`, which gives memory to a
given set of movers only, since `GameSig.withMemory` cannot be well formed with a chance draw and
more than one memory; and the remedy of L15 of `Trial/Examples/EvalRemedy.lean`, a listing of the
reachable states that the kernel evaluates and a table on a binary trie that agrees with
`tableValue`), with the options beside the core, into the core now, or after the freeze, the user
chose "Into the core now": the second core batch is amended with both, `reachableStates` becomes
the kernel-evaluable listing (its lemmas keep their statements), and every file is checked again
through the gate before the freeze.

Applied (14 December 2026; `notes/model-design.md`, Section 2.15): `GameSig.withMemoryFor` with
its lemma and `Move.forgetMem` in `SafeAgents/Core/Fin.lean` (the trial copy removed); in
`SafeAgents/Core/Eval.lean` the trie and `tableValueT` with `tableValueT_eq` (`tableValue` stays the
specification) and the listing by rank `rankSearch` in place of `reachNew`, `reachAux`, `reach`,
`reachSorted`; `reachableStates` is the listing by rank, kernel-evaluable, with optional key and
depth; `mem_reachableStates`, `closedB_reachableStates` and `Staged.table_eq_reachable` keep their
statements (now for every key and `d`, implicit arguments), `reachableStates_nodup` is new,
`closedB_of_closedL` replaces `closedB_of_sorted`. No `sorry` and no axiom added; through the gate
(1599 constants in `SafeAgents.*`, 2232 in the audited trial modules);
`Trial/Examples/EvalRemedy.lean` keeps the grid checks.

### Ruling 77. The trials of tasks 2.4 and 2.11 before the freeze (question K2 of Checkpoint 2)

Ruled on 14 December 2026, at Checkpoint 2. The user had put off the trials of tasks 2.4, 2.7, 2.11
and 2.15 ("Not now"). Asked whether to freeze without them, although halves of the tests of L1 and
L3 (task 2.4) and of L4 (task 2.11) belong to them, the user chose "Only 2.4 and 2.11 first": the
trials of tasks 2.4 (assistance games) and 2.11 (the measurable layer) are made before the freeze;
those of tasks 2.7 and 2.15 stay put off, and the note of Checkpoint 2 says so.

### Ruling 78. The representation of domains: the type (question 13; K3 of Checkpoint 2)

Ruled on 14 December 2026, at Checkpoint 2. The criterion of question 13 (less code beyond the
statements; on a tie, the predicate) gave the type on the first domain (12 December). On the main
domain, whose files use the predicate `IsMain` for most parts and the type `MainModel` for the
operations that add states, two counts disagreed (one about a tie, an independent one the type
smaller in every variant; on the two parts written both ways the type smaller as well), and
neither total compares like with like. Asked which, the user chose "Keep the type": the type is the
representation of domains, as recorded; the note of Checkpoint 2 states both counts and that the
main-domain files mix the two.

### Ruling 79. L9 stays open until Stage 5 (question K4 of Checkpoint 2)

Ruled on 14 December 2026, at Checkpoint 2. L9 (what "the posterior" means after a history of
probability zero) is needed only where a theorem compares an updating rule with the posterior
(task 5.2, the reduction of an assistance game to a POMDP); by ruling 54 it is no choice of how an
AI player updates. The user agreed to leave it open until Stage 5: the note of Checkpoint 2 lists
the four options, and the trial files keep the product form ("is a posterior", which says nothing
at probability zero) meanwhile.

### Ruling 80. The review of part (e) stands for its compiled form (question K7 of Checkpoint 2)

Ruled on 14 December 2026, at Checkpoint 2. Shown the three statements whose scope rulings 57 and
58 changed after the review of 13 December (`IsSync` and `IsMain` ask unit weights; (P8-Z) on the
general layer asks unit weights in both records; the adversarial basis asks the rule of the object
it is a basis of), the user chose "All three fine". The review of part (e) stands for the compiled
form; the note of Checkpoint 2 lists the three.

### Ruling 81. The first domain inside the domain of results: proved before the freeze (question K8 of Checkpoint 2)

Ruled on 14 December 2026, at Checkpoint 2. Shown that Lean proves the inclusion of the first
domain in the domain of ruling 56 only for members with a time horizon (`IsSync.toMain`), the user
chose: "prove it before the freeze". The inclusion is proved for all members of the first domain,
not only after their time is put into the state, before Checkpoint 2 is frozen. Its target domain
is changed by ruling 82: the domain on which the framework's results are stated.

### Ruling 82. The framework's results are stated on the general domain, which allows duration 0 (correction of ruling 56)

Ruled on 14 December 2026, at Checkpoint 2, when asked for names of the two domains. Told that the
domain of ruling 56 has integer times and fixed durations 0 or 1, the user: "then we had a
misunderstanding. all framework results must be stated in the *general* domain. i had meant that
that domain must allow for duration zero!"

(a) *The domain of results.* All results of the framework are stated on the general domain: event
game forms whose durations are real numbers with laws of any type (rulings 38 and 48), duration 0
included, with their goal and policy data. The question of ruling 56 ("can events of duration 0
be allowed in the discrete models") was read as being about the discrete models; the user meant
the general domain. The core already allows duration 0 (`WaitPiece.fixed 0`, `NoWait`); the core
does not change.

(b) *The domain of ruling 56* (integer times, fixed durations 0 or 1; `IsMain`, task 2.20) is not
the primary domain. What becomes of it is open (the next question of Checkpoint 2), and so is the
scope of what was ruled for it: weak coverage and goal persistence (ruling 59), the instant reading
of time refinement (ruling 62), and consequences 2 to 4 of ruling 56 ("one step later" read in
time, values filling [0, 1], T and L weighted by time).

(c) *The first domain* stays the domain on which the paper's claims are checked; results that
differ are stated on both domains.

### Ruling 83. The domain of ruling 56 is generalised; the domains are named SemiMarkov, Tick and Round

Ruled on 14 December 2026, at Checkpoint 2.

(a) *Generalised.* Asked what becomes of the domain of ruling 56 under ruling 82, the user chose
"Generalise it": its predicate keeps the goal and policy data and weak coverage, drops the integer
times and the rule of durations 0 or 1, and becomes the general domain of ruling 82; a statement
that needs durations 0 or 1 keeps it as a hypothesis. Specification first, then the trial files.

(b) *Names.* The user: "so the names then should be "SemiMarkov" domain, "Tick" domain, and
"Round" domain."

- The **SemiMarkov domain**: the general domain of ruling 82 (real durations of any law, duration
  0 included). New.
- The **Tick domain**: its part with integer times and durations 0 or 1; the domain of ruling 56,
  until now called "the main domain".
- The **Round domain**: the EMPO paper's synchronous rounds of duration 1; until now called "the
  first domain".

Round ⊂ Tick ⊂ SemiMarkov (the first inclusion is ruling 62, to be proved in general under ruling
81). *Corrected by ruling 84: Round ⊂ Tick holds for the members with a time in
the state; every member is in the SemiMarkov domain and its copy by round count in the Tick
domain.* The Lean names follow (a proposal of the main session, not the user's words): `IsRound` and
`RoundModel` (were `IsSync`, `SyncModel`), `IsTick` and `TickModel` (were `IsMain`, `MainModel`),
`IsSemiMarkov` and `SemiMarkovModel` (new). Older texts keep the old names; a dated line says what
they meant.

Applied (14 December 2026): the trial files and current documents renamed: `IsSync` → `IsRound`,
`IsMain` → `IsTick` and related names (474 declarations; `SyncRounds` → `RoundClauses`), files
`Trial/Power/Round.lean`, `Tick{Domain,Model,Readings,Examples}.lean`,
`Trial/Parallel/TickProduct.lean`, `notes/tick-domain.md`; prose "first domain" → Round domain,
"main domain" → Tick domain (plan Section 1.6: the primary domain is the SemiMarkov domain);
`NAMES.md` Section 5.4; the synchronous product keeps `syncProd`. No statement changed; `sorry`
count 123 unchanged. The rulings above keep the old names.

### Ruling 84. The inclusions of the Round domain, and the copying by round count

Ruled on 14 December 2026, at Checkpoint 2 (question 1 of `notes/semi-markov-domain.md`). Some
members of the Round domain have no time in the state (a state reached after one round and after
two), so they are not in the Tick domain (example (S1) of that note). Told what is lost (only the
statements that need durations 0 or 1 miss such members; every framework result is stated on the
SemiMarkov domain), the user chose "Also prove the copying now":

(a) every member of the Round domain is in the SemiMarkov domain (the inclusion of ruling 81);
(b) Round ⊂ Tick for the members with a time in the state;
(c) before the freeze, the copying of the states by round count (state × number of rounds so far)
is stated and proved: the copy of a member of the Round domain is in the Tick domain, and the
metrics are unchanged by the copying, so that every statement on the Tick domain reaches every
member of the Round domain.

This corrects the parenthesis of ruling 83 (b) ("the first inclusion is ruling 62, to be proved in
general under ruling 81").

Applied (14 December 2026; `notes/semi-markov-domain.md`, Section 11): (a) `IsRound.toSemiMarkov`,
`isRound_iff_semiMarkov`; (b) `IsRound.toTick'` (a time function in place of `HasHorizon`); (c)
`Trial/Power/RoundCopy.lean`: `IsRound.roundCopy_isTick` (time = round count), invariance of the
linear values, GAC, sequence capabilities, capabilities and the path law at every count, and of the
concrete readings of P, T (both readings) and L under `CopyOK` (the rank law and aim policies on
the menus, a hypothesis); for the abstract objects the candidate axiom `AxiomRoundCopy`, under
which `RoundCopy.reaches` carries every statement on the Tick domain to the Round domain. No
`sorry` in these (checked: their axioms are `propext`, `Classical.choice`, `Quot.sound`).

### Ruling 85. The SemiMarkov domain: laws of any type in the record, positive weights, both readings of T

Ruled on 14 December 2026, at Checkpoint 2 (questions 2 to 4 of `notes/semi-markov-domain.md`).

(a) *Laws of any type in the record* ("Generic now"): the modeller's record (`WorldModel`,
`HumanModel`, the capabilities) is made generic in the type of laws of waiting times, with the
finite family as the default (rulings 48 (a) and 82 (a)); the objects of part (e) keep the finite
family until a class of discount weights on laws exists.

(b) *Positive weights*: the SemiMarkov domain asks positive weights of the counted players
(ruling 58), not unit weights; statements that are unweighted, as in the paper, take unit weights
as a hypothesis. The Round and Tick domains keep unit weights.

(c) *Both readings of T as candidates*: the per-event reading (each event's start-state power
counts for its duration; equal to the paper's (4) on the Round domain; changed by splitting a
wait) and the instant reading (power integrated at every instant, ruling 62; unchanged by
splitting; on the Round domain not (4) up to a constant) are both candidate metrics, and every
axiom says for which reading it is stated (ruling 46).

Applied (14 December 2026): (a) `WorldModel S X K D` and the functions of `HumanModel` generic in
`D` (default `WaitLaw K`); (b) `IsSemiMarkov` asks positive weights, the unweighted readings take
unit weights as a hypothesis; (c) the readings of T and L with the suffixes `Ev` and `Inst`.
`Trial/Power/SemiMarkov{Domain,Model,Readings,Examples}.lean`,
`Trial/Parallel/SemiMarkovProduct.lean`; 16 new `sorry` (139 in all), statements of phase 2 not yet
proved. The weak coverage of `TickSit.par` corrected (`TickSit.ParAdm`; scope of `AxiomI7Z`,
`AxiomP8Z`, `AxiomT8w`, `AxiomL5w` changed).

### Ruling 86. Assistance games: discounts on laws, both beliefs as candidates, the test bars

Ruled on 14 December 2026, at Checkpoint 2 (questions AG1 to AG3 of `notes/assistance-games.md`).

(a) *AG1, the human's own discount*: any weight per law of a wait ("Any weight on laws");
"exponential" is a named property (`ExpAt`, `LaplaceAt`) that a statement asks where it needs it.

(b) *AG3, the belief when goals discount differently*: both the tilted belief (valued from the
start; time-consistent) and the posterior (valued from each state; time-inconsistent) are
candidate updating rules (ruling 54); the plan says which result uses which (task 5.3).

(c) *AG2, the bars of the L1 and L3 half-tests*: delegated by the user ("i delegate this decision
to you as it sounds like a mere technicalit[y]"); the main session takes the bars of the note
(Sections 4.5 and 5.3: L1 refuted by F1 to F4; L3 refuted if more than three statements need
case splits on the constructors of the action type or the splitting of memory-carrying actions).

Applied 14 December 2026: `Trial/CIRL/Utility.lean`, `Belief.lean` and `Kitchen.lean`; results in
`notes/assistance-games.md`, Sections 4.4 to 6.5 and 9; the halves of the tests of L1 and L3 are
passed by these bars.

### Ruling 87. The measurable layer: a law of the wait per move (question MS1)

Ruled on 14 December 2026, at Checkpoint 2 (question MS1 of `notes/measurable-layer.md`). On the
measurable layer the law of a wait may depend on the action and on the landing: each whole move
carries its own law, as on the finite layer (ruling 20). The pre-event kernel κ and the occupation
kernel of ruling 34 are derived, and exist for the finest models (where the wait is fixed before
the action); ruling 34's description of continuous dynamics through κ is read in that sense.
Plan Section 5.1, task 7.1 and the row `Core/Measurable` of Section 7.3, which describe the layer
by κ only, are to be reworded accordingly.

Applied (14 December 2026; task 2.11, phase 2; `notes/measurable-layer.md`, Sections 10 and 11):
`Trial/Measurable/Form.lean`, `Embed.lean`, `Clock.lean` (no `sorry`), `Stated.lean` (10 `sorry`);
`hold` per whole move; `kappa` and `Occupation` for the forms whose wait is fixed before the action
(`HoldOnDraws`). The second half of the test of L4 is passed: none of R1 to R5 holds;
qualifications: κ only for the finest models, the embedding of values (E5) takes measurable
weights (read by the main session as a cost of the layer, not a refutation, as the note's Section
5.4 lists such costs), the path law untested (`measurable_cons` and E6 open).

### Ruling 88. No robot optimises; assistance is soft

Ruled on 14 December 2026, in a discussion of decision rules that combine the power metrics with
assistance games (soft assistance of a principal constrained by no decline in L). The user: "the
assistance does *not* optimize. none of our robots will be allowed to optimize. it's a *soft*
assistance". Also stated in the same discussion: L protects humanity from large-scale loss of
control, while the assistance serves a single principal.

Consequences for the plan (by the main session, to be checked against each task): every decision
rule of a robot in the framework is soft (for example the Boltzmann "power-law" policy, aspiration
and satisficing rules); a rule that maximises appears only as a reference point or a limit in
statements, never as the rule of a robot. A combined rule's statements that use both the power
side's and the assistance side's model of the principal (who is also counted in L) assume that the
two come from one behaviour model.

### Ruling 89. The unconditioned joint policy follows the robot's belief about the principal

Ruled on 14 December 2026, in the discussion of ruling 88. The user: "we could solve the
compatibility thing by requiring that the unconditioned pi_H is always updated so that its marginal
on the principal coincides with the robot's current beliefs about the principal's utility function
and resulting behavior"; asked to record it with the precisions below: "yes, record both".

(a) *The requirement.* In a decision rule that combines the power metrics with an assistance game,
the modeller's unconditioned joint policy π⁰_H (ruling 22) is updated with the robot's belief: its
marginal on the principal is the predictive behaviour π⁰_principal(a | s) = Σ_θ b(θ) P(a | θ, s).
The conditioned policies π_H(g) of the principal's own goals are not touched: a capability is a
counterfactual ("if they aimed at g"), not a prediction. This replaces the hypothesis "one
behaviour model" of ruling 88 for the principal's behaviour as it enters the others' capabilities.

(b) *Precisions* (by the main session):
1. *The belief is the posterior*, not the tilted belief of ruling 86 (b): the tilt is a valuation
   weight, not a probability of θ.
2. *The belief is in the state*: for π⁰ to follow it along future branches, L is computed on the
   belief form (`beliefPolicy` of `notes/assistance-games.md`, Section 4.2, is this predictive law),
   on a larger state space.
3. *Marginal or joint*: if the others' behaviour also depends on θ, the joint π⁰ is the θ-mixture of
   the conditioned joint behaviours, not only a joint with the right marginal.

(c) *Open point: the constraint sees learning* (by hand, not checked). With π⁰ following the
belief, L depends on it. Under exact Bayes updating the predictive policy is equivalent to drawing
θ first and then playing the conditioned behaviour, so every capability is linear in the belief,
C(z) = Σ_θ b_z(θ) C_θ(x), and its expectation is not moved by learning alone (the posterior is a
martingale, under the AI player's own predictive law and for rules with the martingale property,
axiom UB2 of `notes/updating-axioms.md`, not for tempered or partial updates); but P and L are nonlinear in the capabilities, so news about the principal moves the
expected L by a term of Jensen's kind. If "no decline in L" must hold at every next state, an
action that may reveal bad news about the principal can be ruled out because of the news, not of
its effect on the world: an incentive not to learn. Remedies to study: (i) the constraint in
expectation over the observation; (ii) the constraint at the belief before the observation; (iii)
the effect as a candidate axiom on the value of information, beside ruling 67.

### Ruling 90. The soft, power-constrained assistance rule

Ruled on 14 December 2026, after a discussion with the user (a first record of part of it, made
before the discussion was finished, was withdrawn the same day). The user's starting points: Stuart
Russell did not like a hard constraint on L ("i don't know why"); a hard constraint "no decline in
L" may be impossible to meet, and its discontinuity must not let human power be traded away for
the assistance of one principal. In the discussion the user ruled: "the robot should actively try
to prevent a decline in power. and passivity is not definable unambiguously enough for such an
important role"; "we need also a threshold below which Q is irrelevant and only P counts", the
threshold being on L; and, of the rule below, "this is fine now!".

(a) *The constraint is on L itself*, not relative to a passive action: declines caused by others
or by nature count, and the robot acts against them. No decision rule of a robot takes passivity as
its reference (the passive robot-policy basis among the bases of C and L, ruling 69, is not
affected).

(b) *The rule.* At a state s, with Q_A(a) the assistance value of the robot's action a for the
principal (expected utility under the robot's belief):

- ΔL(a) = E[L(s′) | s, a] − L(s);
- the target τ = min(0, (1/β) log Σ_b exp(β ΔL(b))): "no decline" where some action achieves it,
  otherwise about the best achievable change (a soft maximum, no maximisation, ruling 88);
- the shortfall d(a) = max(0, τ − ΔL(a));
- the margin m(s) = L(s) − L_crit, the weight of assistance w(s) = min(1, max(0, m(s)/h)), and the
  penalty β_L(s) = β_L · m(s₀) / max(m(s), m_min);
- π(a) ∝ exp( w(s) · β_A · Q_A(a) − β_L(s) · d(a) + (1 − w(s)) · β_P · ΔL(a) ).

Above L_crit + h it is soft assistance whose shortfalls against the target are traded at a rate of
at most ε(s) = β_A / β_L(s), which shrinks as L approaches L_crit; in the band assistance fades out
and the pull to raise L fades in; at or below L_crit the rule depends on ΔL only (Q_A is exactly
irrelevant) and raises L softly. The rule is continuous in L(s), ΔL and Q_A. Parameters: β, β_A,
β_L, β_P, L_crit, h, m_min.

(c) *Statements to make* (by the main session; by hand, not checked): the impossibility of strict
priority of L together with continuity when assistance matters among the actions that meet the
target (so some trade near the target is unavoidable, and the rule bounds its rate); that the
traded power does not reach L_crit (the barrier); candidate axioms on such rules (ruling 46), each
a statement of its own: defined at every state; continuity; Pareto monotonicity in (ΔL, Q_A); a
bounded exchange rate ε(s) ≤ ε₀; crisis priority (Q_A plays no role where L(s) ≤ L_crit);
translation invariance in L; a bounded total trade. They belong to the module `Rules/` (the
constrained assistance-game policy). The assistance values need a normalisation per θ for the
exchange rate to mean anything (the comparison of utility scales across θ).

### Ruling 91. Steerability as the secondary constraint: a cap on the unpreventable mass

Ruled on 14 December 2026, after a discussion with the user. The user: "The primary constraint is
power. The secondary constraint is steerability"; asked whether to bound steerability from below or
a measure of non-steerability from above, and objected to the main session's first answer (that the
two are equivalent as hard bounds): "assume the robot's action set can change over time, then being
able to prevent a fixed number of actions and not being able to prevent a fixed number of actions is
not the same". To the proposal below: "yes, and lexicographic", and "yes" to recording it.

(a) *A cap on what cannot be prevented.* The secondary constraint bounds from above the mass of the
robot's cells that the overseer cannot prevent: per robot the deficit
D_r = Σ_{c ∈ C(s)} (q(c)^(−1/ζ′) − 1), for the fleet the additive quantity M = Σ_r (2^(−ξ′ S_r) − 1)
of F⁰, which is 0 at full steerability. Not a floor on a count of preventable cells: where the set
C(s) of the robot's cells changes, such a floor is met by adding harmless preventable actions and
makes a robot that prevents declines keep and seek actions, and resist their removal; a cap on the
unpreventable mass gives a cell with q(c) = 1 weight 0 and no reason to keep any action. The note's
S_r = −ζ′ log₂(1 + D_r) is of this kind, so a floor on S_r is such a cap; a floor on F is not (F of
n fully steerable robots is −(log₂ n)/ξ′). This concerns the constraint; F stays the default
aggregate of the metric (question C14).

(b) *Cells that cannot be prevented at all come first, lexicographically*: the unpreventable mass is
the pair (the number of cells with q(c) = 0, D over the other cells), ordered lexicographically, so
that the constraint still tells further losses apart where S_r = −∞.

(c) *Exact zeros*: the user expects that "there will always be a small probability that an action
cannot be taken simply out of environmental dynamics, so exact zeros might not even occur". Then
the first component is 0, and a cell with q(c) ≈ ε gives S_r ≈ log₂ ε. Models can still have exact
zeros (deterministic or coarsened models, the finite examples), so (b) is part of the definition.
Noted: such q(c) credit the overseer with the environment's failures, and the values then depend
on a noise level that is not well known (halving ε lowers S_r by one bit).

Open: the exchange between L and the steerability term (strict priority of L and continuity cannot
hold together, ruling 90 (c)), and whether the steerability term gives way where L ≤ L_crit.

*Studied on 25 December 2026* (wave 12; `notes/constrained-rules.md`, Section 11): both questions
now have versions told apart by axioms (ruling 118). Three axioms exclude each other: the last of
the margin above L_crit outweighs a fixed amount of everything else; the penalty on a loss of L
stays finite; the steerability term keeps its weight at every margin. Any two can hold: with the
first two the steerability term gives way at L_crit, with the first and the third the penalty grows
at least like 1/(L − L_crit). These statements are for margins above 0: what the rule does where
L ≤ L_crit is not stated. Strict priority of L over the steerability term holds in the exponential
form only if that term has no effect at all. The version in which the steerability term
gives way is the only one with three further axioms: only the shares of the margin decide which
action is more probable; near L_crit each unit of L counts alike; away from it the margin does not
matter where all actions keep it (`Constrained.yield_iff`).

### Ruling 92. Ruling 88 concerns decision rules only (question Q1 of `notes/updating-axioms.md`)

Ruled on 14 December 2026. Asked whether ruling 88 ("no robot optimises") also constrains updating
rules, some of which are defined by an optimisation (the minimum-relative-entropy update, the
update of a probabilistic dependency graph to its best distributions; Bayes is itself the
minimum-relative-entropy update given the evidence), the user chose "Decision rules only": ruling
88 is about how a robot chooses actions; an updating rule defined by an optimum over beliefs is a
candidate like the others (ruling 54).

### Ruling 93. Zeros: lexicographic beliefs first (question Q2 of `notes/updating-axioms.md`)

Ruled on 14 December 2026. Asked which device for observations of probability zero task 2.5
formalises first, the user chose "Lexicographic beliefs": a belief is a finite list of
distributions consulted in order, each level updated by Bayes, the levels that give the
observation mass 0 dropped (`lexBayes` of the note, Section 3, UZ5). The other devices
(hypotheses UZ1 and UZ2 only, infinitesimal scalars, ranks, hypothesis testing) stay candidates;
this fixes the order of work only. L9 stays open until Stage 5 (ruling 79).

### Ruling 94. Dynamic consistency for soft rules: two readings (question Q3 of `notes/updating-axioms.md`)

Ruled on 14 December 2026. Asked which readings of dynamic consistency (UB3 of the note: a plan
best at the start stays best after every reading, a statement about best choices) the catalogue
states as candidate axioms, the user chose two: *value consistency* (the value a soft rule reads
follows one recursion with the rule's belief carried forward, so what it expects at the start is
the mean of what it computes later; the tilted update has it, the posterior fails it where the
labels discount at different rates) and *soft-plan consistency* (the soft policy computed at the
start for the continuation after a reading equals the soft policy computed after it). The
classical form for an optimising reference rule was not chosen as a candidate axiom of the
catalogue.

### Ruling 95. Belief states as dependency graphs: a memory with a meaning (question Q4 of `notes/updating-axioms.md`)

Ruled on 14 December 2026. Asked where belief states that are probabilistic dependency graphs
(Richardson and Halpern: weighted conditional distributions that may conflict, updated by adding
one and resolving) sit, the user chose "Memory with a meaning": the AI player's memory holds the
graph, and its meaning is the graph's resolved distribution, through the existing filter
construction (`Filter`, `Filter.Implements`, `notes/mind.md`), with no change of the type of
updating rules. On ordinary beliefs the resolved update is the tempered posterior
b · L^(β_K/β_b), Bayes exactly when β_K = β_b (the note's Section 6.4, by hand).

### Ruling 96. The freeze of the core interface, version 0.1 (question K6 of Checkpoint 2)

Ruled on 14 December 2026, the last question of Checkpoint 2. Shown the note
`checkpoints/CHECKPOINT-2.md` (every criterion of plan Section 7.4 met; the library `SafeAgents`
with 1599 constants, no `sorry`, standard axioms only; the trial files with 152 statements left
with `sorry`), the user chose "Approve the freeze". The core interface version 0.1 is the library
`SafeAgents` as at commit `1cf89b5` (unchanged since the amendment of ruling 76, `1f1d161`).
Trial files are not frozen. Stage 3, Phase A (the axioms first) may start.
Precision by the main session (14 December 2026): the frozen interface is that of the core,
`SafeAgents/Core/` (plan Section 7.3; changes after the freeze by the procedure of plan Section
9.3); the other folders of `SafeAgents` (`Models/`, `Power/`, `Bridges/`, `Examples/`) grow in
Stage 3 as the plan says, without changing the core.

### Ruling 97. The first part of Proposition 2 on the Round domain (point 1 of Section 11 of `notes/phase-a-gac-ip.md`)

Ruled on 15 December 2026. Shown that on the Round domain (I1) to (I4) do not give the separable
form (the lexicographic counter-model `k(m) + S(m) / (1 + S(m))` of the note's Section 4, by hand:
the capabilities that occur leave a gap below 1, so Debreu's theorem does not apply), the user
chose "Also a repaired candidate": the finding is recorded on the Round domain, the corrected
statements keep the separable form as a hypothesis (as `FirstTheoremIP4S` and
`FirstTheoremIP34E` do), and a Round candidate is stated in which (I7-S) is added to (I1) to (I4).
The candidate is open: its proof is a sketch (the note's Section 4), and whether the additive forms
for the different numbers of entries 1 glue is not checked. The counter-model fails (I7-S), so it
does not refute the candidate. On the SemiMarkov domain the first part is stated as ruling 82 (c)
asks.

Applied (15 December 2026): `FirstTheoremIP7S` (`Trial/Power/Axioms/FirstTheorems.lean`), a
statement; its proof is open. The finding is proved (15 December 2026, step T2 of Phase A):
`FindingIPLexCounter` (`Trial/Power/Axioms/Counters.lean`), as stated, standard axioms.
Proved (17 December 2026, step U14): `firstTheoremIP7S`, the claim moved to
`SafeAgents/Power/Axioms/FirstIP7S.lean`, standard axioms; (C1a) and (C6a) not used.

### Ruling 98. The conclusion of the second part of Proposition 2 on the Round domain (point 2 of Section 11 of `notes/phase-a-gac-ip.md`)

Ruled on 15 December 2026. Shown that on the Round domain the inner function of `FirstTheoremIP4S`
part 2 cannot be strictly convex on all of `[0, 1]` (the note's Section 5.2, by hand: no
capability between `γ_C` and 1 occurs, so (I5) says nothing there, and a counterexample meets
every hypothesis), the user chose "Convex where it matters": on the Round domain the conclusion
is the logarithmic form with `φ` strictly convex on `[0, c]` for every capability `c < 1` that
occurs, that is on `[0, γ_C]` (the note's Section 5.3, a proof by hand). The printed conclusion is
kept for the SemiMarkov domain, where it is expected to hold (a sketch).

Applied (15 December 2026): `FirstTheoremIP4SRound` with `RealisedCap` and
`IPLogFormConvexRealised` (`Trial/Power/Axioms/FirstTheorems.lean`), beside `FirstTheoremIP4S`.
Proved (15 December 2026, step T3 of Phase A): `firstTheoremIP4SRound : FirstTheoremIP4SRound`,
under `AdditiveOuter`, standard axioms; the three statements moved unchanged (rule 37) to
`SafeAgents/Power/Axioms/FirstIP.lean`; `FirstTheoremIP4S` stays in the trial. The counterexample
of the note's Section 5.2 is proved (15 December 2026, step T4): `FindingIP4SConvexCounter`
(`Trial/Power/Axioms/Counters.lean`), as stated, standard axioms; its last step takes one chord,
by Bernoulli's inequality, in place of the left slope at `γ_C`.

### Ruling 99. The named hypotheses in `Axiomatics/Classical` (point 3 of Section 9 of `notes/phase-a-move.md`)

Ruled on 15 December 2026. Shown that four of the named hypotheses moved into the library
(`QuasiArithRepSeq`, `QuasiArithRepLottery`, `AdditiveOuter`, `InvariantGeneratorShift`) are
implied by their sources rather than stated exactly as there, as rule 8a asks (the two
`QuasiArithRep` forms leave out the uniqueness clause, the lottery form asks `OrdConnected`, which
its source does not need, and `AdditiveOuter` follows from Cauchy's result by an elementary step),
the user chose "Keep until replaced": they stay in `Axiomatics/Classical` in this form, with
docstrings that say how each follows from its source, until Phase A replaces them by the forms the
domain delivers (plan task 2.1 (e)). `InvariantGeneratorScale`, stronger than its sources, stays in
`Trial/`.

### Ruling 100. The outer function of the sum forms on the SemiMarkov and Tick domains

Ruled on 15 December 2026. Asked why `SMIPSumForm` and `TickIPSumForm` asked `F` strictly
increasing on the whole real line, the main session found a drafting slip of the trial of 14
December (the Round form `IPSeparable` asks it on the positive reals only, as the paper does);
with it, `SMZ2` and `TickZ2`, whose conclusion is logarithmic, could hold only emptily. The user
chose "Correct the library": both definitions now ask `ContinuousOn F (Ioi 0)` and
`StrictMonoOn F (Ioi 0)` (`SafeAgents/Power/Axioms/SemiMarkovReadings.lean`,
`SafeAgents/Power/Axioms/TickReadings.lean`; gate passed). The user added a standing rule: "in
similar cases, always repair things properly immediately without asking" (`HANDOVER.md`,
Section 7).

Applied under the standing rule (15 December 2026; `notes/phase-a-gac-ip.md`, Section 12, second
round): no Q2 hypothesis in `FindingI6aPowerSM`, `FindingI6aPowerWC`, `FindingI6dPowerSM` (the
scaling step to be proved directly; rule 8a, ruling 99); level C as `SMGACPowForm` and
`TickGACPowForm` ("fixed" read as `f` a power; `f = id` is the case `s = 1`) in those three and in
`SMZ2`, `TickZ2`; the sum form at the products of (I7-Z) (`SMIPSumFormPar`, `TickIPSumFormPar`) in
`SMZ2`, `TickZ2`; `FirstTheoremIPZRel` concludes `IPPaperFormGenRel` (relevant humans only, no
`F 0 = 0`); codes (I7-Zr), (I7-Sr) proposed.

Applied under the standing rule (15 December 2026; third round, level P): `FindingP5aExpSM` and
`FindingP5aExpWC` take no named hypothesis (the translation step direct, by F3;
`InvariantGeneratorShift` is not fed by the (A-P) forms); they and `SMP8Z`, `TickP8Z` are stated
on `SMGACPowForm`/`TickGACPowForm` and formula (2) (`SMIPPaperForm`, `TickIPPaperForm`); `SMP8Z`
and `TickP8Z` take `P = Ψ(I)` at the products of (P8-Z) (`SMPPOfIPPar`, `TickPPOfIPPar`).

Applied under the standing rule (15 December 2026; the same slip as ruling 100; fourth round):
`SMPPSumForm` and `TickPPSumForm` ask `Continuous f` and `StrictMonoOn F` on the set of the sums
over the realised profiles, not `StrictMono F` on the whole line; the EMPO paper's P meets the
corrected form (`f x = −2^(−ξ x)`, `F y = −ld(−y)` on the negative sums) [by hand].

### Ruling 101. The selection of the level-C form on the SemiMarkov and Tick domains: axioms and candidates

Ruled on 15 December 2026. Asked whether "the further axioms that fix f and F" of plan task
3.8 (d) mean `f = id` only or `f` a power (the reading of the second round under ruling 100,
`SMGACPowForm`, `TickGACPowForm`), the user answered: "as everything else, we must use an
axiomatic approach here with axioms and candidates, instead of settling on one candidate only."
Shown a proposal, the user chose "Axioms, then restate": (1) candidate axioms that select `f`,
with new codes: (CD-t), a sure wait of duration `d` before a situation multiplies the capability
by a factor that depends on `d` only; (CF-t), an independent risk `1 − p` of failure at the start
multiplies it by `p`; (2) the claims that the axioms of the level C with (CD-t) give the power
form (`SMGACPowForm`, `TickGACPowForm`; by hand, `f(u v) = f(u) f(v)`) and with (CF-t) give
`f = id`, the EMPO paper's capability (by hand); (3) a verdict matrix of the candidates (`f = id`;
powers with `s ≠ 1`; `f` not a power) against (CD-t), (CF-t) and (CR); (4) the nine statements
of the levels I and P that assume `SMGACPowForm` or `TickGACPowForm` (`FindingI6aPowerSM`,
`FindingI6dPowerSM`, `SMZ2`, `FindingP5aExpSM`, `SMP8Z`, `FindingI6aPowerWC`, `TickZ2`,
`FindingP5aExpWC`, `TickP8Z`) restated with (CD-t) in place of the assumed form. All of it comes
to the user's review (rule 37) before any proof; the two forms stay as candidates.

Applied (17 December 2026, agent S3K): stated for review in `Trial/Power/LevelCSelection.lean`
with the specification `notes/phase-a-level-c-selection.md`: the operations as relations in a
situation (a sure wait, a risk of failure), realised on models by `delay` and `failRisk`; (CD-t),
(CF-t) and (CR-t) on both domains ((CR-t) follows from the level C: `FindingCRtSM`,
`FindingCRtTick`); the claims; the verdict matrix; the nine statements restated (suffix `CDt`;
they also take Q1, and Q3 on the SemiMarkov domain, by rule 8a). Found [by hand]: on the
SemiMarkov domain the level C with (CD-t) gives the power form, and with (CF-t) the form `f = id`
on both domains; on the Tick domain (CD-t) does not select the power form, because durations 0
and 1 give only `f(φ u) = a f(u)`: the log-periodic `ψ(v) = v (1 + ε sin(2π ln v / ω))` with
`ε = ω / (2 (ω + 2π))` meets the level C and (CD-t) but is no power (`FindingCDtTickNotPow`).
Points for the user in Section 6 of the note. 17 new `sorry`.

### Ruling 102. The role of every argument is documented in the docstring

Ruled on 15 December 2026. The user asked to "read the lean code and be told by inline doc what
the role of every argument to everything is", and asked for the emerging standard. Shown that
neither style guide prescribes a form (the Lean core guide: "Docstrings may assume that parameter
names in the corresponding signature are in scope. They may be referred to by name."; Mathlib:
"each field should have a docstring"), that neither mentions comments at binders, and that the
editor's hover and doc-gen4 show docstrings only, the user chose "Docstring list": every
docstring names each parameter in backticks with its role, in a list (`` * `K`: the scalars, … ``),
and says what the result is; every structure field and every constructor gets its own docstring.
New code follows it; the libraries are retrofitted, `SafeAgents` first (the frozen core included,
docstrings only, with a check that every compiled declaration is unchanged), then `Trial`;
`Responsibility`, a copy never edited, is not. The browser shows each argument's role from the
list, or else from the docstring of its type, marked as such.

Applied (15 December 2026, agent BRW2): the browser shows each declaration's whole source with
names linked from the compiler's `.ilean` references, the module file view, and "Arguments and
result" with the roles of ruling 102 (fallback: the type head's docstring, marked); docstrings are
rendered as Markdown; `scripts/check_argdocs.py` lists the parameters without an entry.

Applied (15 to 17 December 2026, agents DOC1 to DOC8, DOCFIX, DOCFIN; batches 1 to 9, `3528e4e`
to `1ed81e5`, each through the gate, and `scripts/check_doc_only.py` finding no code change):
every declaration of `SafeAgents` (the frozen core included) and `Trial` has the list and the
sentence on the result; of 27,997 arguments only the 83 of 24 generated declarations have no
entry, and no entry names an argument that does not exist.

Practice, approved by the user on 17 December 2026 ("sure"):

- The list names exactly the arguments `#check @Name` shows, in their order. A `def` takes a
  section instance only if its type or body uses it; a theorem takes every section instance whose
  variables its statement mentions, unless `omit`.
- An instance entry is written in its source spelling (`` `[NeZero (1 : K)]` ``,
  `` `[DecidablePred (· ∈ Z₁)]` ``); the browser's parser matches it to the printed form.
- Variables bound by a leading `∀` in a theorem's statement are arguments and get entries.
- Generated declarations (`ext`, `ext_iff`, derived instances) cannot carry docstrings and are
  exempt.
- An argument that `#check` shows without a name (`_`, a plain arrow) gets no list item; the prose
  says what it is and whether it is read.
- An `example` gets a docstring with the sentence on the result and no list.

### Ruling 103. A combined first theorem of IP on the Round domain (point 3 of Section 8 of `notes/phase-a-ip-findings.md`)

Ruled on 15 December 2026. The user chose S3N's recommendation (a): `FirstTheoremIPRound`, parts 1
and 4 of Proposition 2 on the Round domain from the named hypotheses Q1 and Q3 only (the readings
of the level C, (I1a) to (I4a), (I7-S) give `IPLogForm`; with (I5a) `IPLogFormConvexRealised`),
without the separable form as a hypothesis. Applied: stated in
`Trial/Power/Axioms/FirstTheorems.lean` (for review, rule 37) with
`firstTheoremIPRound_of_IP7S : FirstTheoremIP7S → FirstTheoremIPRound` (standard axioms); it is
proved once `FirstTheoremIP7S` is (U12 to U14). The user asked not to launch the next wave now.
Proved (17 December 2026, step U14): `firstTheoremIPRound`, moved with
`firstTheoremIPRound_of_IP7S` to `SafeAgents/Power/Axioms/FirstIP7S.lean`, standard axioms.

### Ruling 104. On the Tick domain the level-C form is selected by waits of a random duration (point 1 of Section 6 of `notes/phase-a-level-c-selection.md`)

Ruled on 17 December 2026. Shown that on the Tick domain sure waits of durations 0 and 1 give
(CD-t) only `f(φ u) = a f(u)`, which a log-periodic `f` meets (`FindingCDtTickNotPow`, by hand),
the user chose option (a): on the Tick domain (CD-t) is read for waits of a random duration,
independent of the rest (a chance step of duration 0 to a wait of one unit or none), the factor
depending only on the law of the wait; a new code, (CD-tr). Its factors `1 − q (1 − a)` fill
`[a, 1]`, which is meant to give the power form [a sketch]. The axiom, the claim that the level C
with (CD-tr) gives `TickGACPowForm`, its verdicts and the four Tick statements restated with it
come to the user's review (rule 37); (CD-t) stays as stated on the SemiMarkov domain. Points 2 to
4 of that Section stay open.

Applied (17 December 2026, agent S3K): `TickSit.RandWait`, `TickModel.randWait`, `AxiomCDtrTick`,
`TickFirstTheoremGACPowRand` (holds by hand given Q1 and Q3), `FindingCDtrCDtTick` ((CD-tr) gives
(CD-t) given (C1c); the converse fails), the verdicts `selC…_verdictCDtr` (the log-periodic
candidate fails (CD-tr)) and the four Tick statements restated with suffix `CDtr`; the `CDt`
versions on the Tick domain stay beside them. All in `Trial/Power/LevelCSelection.lean`,
with `sorry`, for the user's review.

Clarified on 17 December 2026, in the review of `FindingCDtrCDtTick`: "no axioms ever replace other
axioms. we have a verdict table and characterization theorems". (CD-t) and (CD-tr) both stay as
candidate axioms on the Tick domain; option (a) adds (CD-tr) and does not change the reading of
(CD-t). The wording "supersede" and "replace" was removed from the files of rulings 101 and 104.

### Ruling 105. On the SemiMarkov domain the statements are stated with (CD-t) and with (CF-t) (point 2 of Section 6 of `notes/phase-a-level-c-selection.md`)

Ruled on 17 December 2026. Asked which of (CD-t) (a sure wait of duration `d` multiplies the
capability by a factor of `d` alone; leaves every power `C = c^s`) and (CF-t) (a risk `1 − p` of
failure multiplies it by `p`; leaves `C = c` only) the five restated SemiMarkov statements take,
the user chose "Both, stated twice": each of `FindingI6aPowerSM`, `FindingI6dPowerSM`, `SMZ2`,
`FindingP5aExpSM`, `SMP8Z` is stated once with (CD-t) (suffix `CDt`, ruling 101) and once with
(CF-t) (suffix `CFt`), in `Trial/Power/LevelCSelection.lean`, for the user's review (rule 37).
Each `CFt` version follows from its original and `SMFirstTheoremGACId` [by hand], since
`SMGACIdForm` is `SMGACPowForm` with `s = 1`. Both axioms stay as candidates, as in ruling 101.

### Ruling 106. The restated statements keep Q1 and Q3 as hypotheses (point 3 of Section 6 of `notes/phase-a-level-c-selection.md`)

Ruled on 17 December 2026. Asked whether the statements restated by rulings 101, 104 and 105
keep the named hypotheses Q1 (`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`) that rule 8a
lets them take, a departure from "nothing else changes", the user chose "Keep as hypotheses".
Both are classical theorems, so the statements are no weaker mathematically; a proof of Q1 and Q3
in Lean would make them unconditional.

### Ruling 107. The waits and risks of the level-C axioms stay relations, as the rewrites of the responsibility library are (point 4 of Section 6 of `notes/phase-a-level-c-selection.md`)

Ruled on 17 December 2026. (CD-t), (CF-t) and (CD-tr) read a wait or a risk as a relation inside
one situation (`SureWait`, `FailRisk`, `RandWait`: `x₀` leads to `x` through it); the model
operations `delay`, `failRisk` and `randWait` realise the relations. The responsibility library
describes its transformations in the same way (`Responsibility/Transform/Ctx.lean`, module
docstring): a local rewrite `L t t'` is an inductive relation whose constructors carry the
changed subtrees, applied in context by `Ctx`, and an axiom is `RF.InvariantUnder`
(`Responsibility/Axioms/Basic.lean`), the value at a new position equal to that at its image;
(IST) relates a node that leads surely to `t` with `t`, as `SureWait` relates `x₀` with `x`. The
user chose to keep the relations, for the reason "consistent methodology is important". No
restatement.

### Ruling 108. Claims are proved or disproved, not put to the user for approval (plan rule 37)

Ruled on 17 December 2026. Asked to approve the verdicts against (CD-tr), the user answered: "I
don't really understand what you mean by "approving a statement". it's your job to either prove
or disprove all kinds of statements, not mine!" So claims, findings, verdicts and first
theorems are proved or disproved, and a wrong one is reported with its counterexample; they are
not put to the user for approval. What goes to the user, as read here [inferred]: what a
definition or a reading of an axiom means (as for (CD-tr)), modelling choices, and decisions on
priorities and resources.

### Ruling 109. Nobody adopts a metric: the theory reports its variants, society chooses (plan decision 16)

Ruled on 17 December 2026. On the reading that the user would choose the axioms and the metric at
the end, the user: "i don't choose anything. we are forming a theory and eventually discuss the
pros and cons of various versions in a paper. society chooses from those variants." So no
formula is adopted as the metric, by the user or otherwise; the results are the candidate axioms,
the verdict table, the characterisations and impossibility theorems, and the paper's discussion
of the variants. Plan decision 16 and Section 7 (task 3.8) are reworded; questions to the user
stay those of ruling 108. The user added: "sometimes we might focus on certain versions i
personally find promising. that's not a choice but a focus": a focus directs the work (which
statements are proved first, which variants are worked out further) and drops no variant.

### Ruling 110. (T8b) and (L5b) read on pairs with a common horizon, as further candidates (point 1 of Section 8 of `notes/phase-a-ptl-findings.md`)

Ruled on 17 December 2026. `FindingT8bForms` is false as stated (Section 4.3 of the note;
counter-model checked against `SameHorizon`, `HasHorizon` and `prod_hasHorizon`): (P8a) makes
`P` additive only on pairs of models with a common horizon, (T8b) asks `T` to add at every pair
of terminal states. It is recorded as false, and the two repaired claims of the note stand beside
it: (a) with (C2a), (C3w), (I1a) and (P1a) added; (b) with `P` additive at every pair of terminal
states. The user chose to add, as further candidate axioms beside (T8b) and (L5b), their readings
on pairs of models with a common horizon (`SameHorizon`, as in (P8a)); the verdict table reports
which forms and which of the paper's objects meet each reading. *Proved* (17 December 2026,
`SafeAgents/Power/Axioms/T8b.lean`): `not_findingT8bForms`; the repaired claims (a)
`FindingT8bFormsCIP` and (b) `FindingT8bFormsPAdd`; every form of Proposition 5 meets (T8b-h)
under (P8a), every form of Proposition 6 meets (L5b-h) under (T8b-h), and so do the paper's
objects (`PaperT8bh`): the readings with a common horizon separate no form.

### Ruling 111. Level P: the sum form is proved first (point 2 of Section 8 of `notes/phase-a-ptl-findings.md`)

Ruled on 17 December 2026. Both candidate forms of the aggregate over several humans are stated
side by side (ruling 109): the sum form `−κ ld ∑_h 2^(−ξ I_h)` (the EMPO paper's; (P4a) with
(P5-SC)) and the mean form ((P1b) with (P5-S) and (P6a) or (P7a)). The user's focus: Lean proves
the sum form first; the mean form follows and reuses its steps. *State* (17 December 2026): the
one-human theorem `FirstTheoremPOne` is proved with its necessity and independence
(`SafeAgents/Power/Axioms/FirstP.lean`); the many-human claims `FirstTheoremPRoundSum` and
`FirstTheoremPRoundMean` are stated, with their necessity and the independence of the sum form's
axioms proved (`FirstPRound.lean`). Then (wave 7): `FirstTheoremPRoundSum` is proved
(`FirstPRoundSum.lean`); `FirstTheoremPRoundMean` is false as stated (ruling 108;
`not_firstTheoremPRoundMean_of`, under Q1 and Q3): (P7a) asks only for some `x₁ < x₂`, and with
`x₁ < 0`, where no power is realised, it holds emptily, so the arithmetic mean meets every
hypothesis and is not of the log-mean form. Beside it (ruling 112): the reading (P7a) with
`0 ≤ x₁` (`AxiomP7aNonneg`) and the repaired claim `FirstTheoremPRoundMeanNonneg`, proved
(`FirstPRoundMean.lean`).

### Ruling 112. Variants that make sense are added without asking; only what is hard to reverse goes to the user

Ruled on 17 December 2026. The user: "generally, whenever you can either add a variant that you
think makes sense, just add it without asking. only ask me things that are hard to reverse". So
a further reading of an axiom, a further candidate form or a repaired statement beside a false
one is added without a question, and reported; questions go to the user only where a step is
hard to reverse (with rulings 108 and 109: claims are proved or disproved, and nothing is chosen
as the metric). Applied at once to point 3 of Section 8 of `notes/phase-a-ptl-findings.md`: the
first theorem of the level L is stated as the disjunction of the three forms of Proposition 6,
and both selecting axioms are added as candidates beside it, risk aversion (a spread of the law
of `T` that keeps its mean lowers `L`) and the analogue of (T4a) (a branch moved to very large
values of `T` changes `L` by a bounded amount); each selects the third form [by hand, Section
6.4 of the note]. Proved in Lean (`SafeAgents/Power/Axioms/LSelect.lean`, 17 December 2026), with
a repair: the forms ask only `λ ≠ 0`, and risk aversion selects the third form for `λ > 0`, which
(L2a) forces (for `λ < 0` the second form meets it and the third fails it); it excludes a form
only where a spread of the law is realised. The analogue of (T4a) holds for the third form for
every `λ ≠ 0` and excludes the other two where a branch takes realised values above every bound.
Applied also to step X8 (17 December 2026): the candidate first theorem of the level T,
`FirstTheoremTRound` (note, Section 6.3), is false as stated (ruling 108;
`not_firstTheoremTRound`, under Q1 and Q3): (T8-S) fixes the scale of `T` only on sequences with
one counted human, and a continuous strictly increasing change of scale below `−1` keeps every
other hypothesis. Beside (T8-S) stands the candidate axiom (T8-SC) (`AxiomT8SC`, as (P5-SC) for
`T`), met by both forms and failed by the counter-model, and the repaired claim
`FirstTheoremTRoundSC`, open (`Trial/Power/Axioms/FirstTRound.lean`).
Applied also to step X10 (17 December 2026): the candidate first theorem of the level L,
`FirstTheoremLRound`, and its variants with risk aversion (`FirstTheoremLRoundRA`) and with the
analogue of (T4a) (`FirstTheoremLRoundT4`) are stated as in Section 6.4 of the note, open
(`Trial/Power/Axioms/FirstLRound.lean`); the counter-model of X8 does not refute them [by hand].
Beside them stand the three claims with (T8-SC) added, which follow from `FirstTheoremTRoundSC`
(proved) and are open with it. The library theorems (`SafeAgents/Power/Axioms/FirstL.lean`,
with the lottery model of `Lottery.lean`) take the forms of `I` and `P` and the third form of
Proposition 5 for `T`, and give the three forms of Proposition 6, the third with `λ > 0` under
risk aversion and the third under the analogue of (T4a).
Then (step X10T, 17 December 2026): the hypotheses on `L` give (T8-SC) not to `T` but to
`T' = K ∘ T`, `K x = Ψ δ_x`, and where `T'` has the third form, so has `T` (`firstLT_third`,
`SafeAgents/Power/Axioms/FirstLT.lean`). So `FirstTheoremLRound`, `…RA` and `…T4` also follow
from `FirstTheoremTRoundSC` (`firstTheoremLRound_of_TRoundSC` and its variants, proved) and are
open with it.
Then (wave 8, 17 December 2026): `FirstTheoremTRoundSC` is proved (`firstTheoremTRoundSC`) and
moved verbatim to `SafeAgents/Power/Axioms/FirstTSC.lean`: (T8-SC) fixes the scale of `T` at every
number of counted humans, and it cannot be dropped (`firstTSC_indep_T8SC`,
`not_firstTheoremTRound`). So the six claims of the level L are proved (`firstTheoremLRound`,
`firstTheoremLRoundRA`, `firstTheoremLRoundT4`, `firstTheoremLRoundSC`, `…SCRA`, `…SCT4`) and
moved verbatim to `SafeAgents/Power/Axioms/FirstLRound.lean`.
Also in wave 8: the necessity of the three forms of Proposition 6 in full and that the axioms on
`L` select none of them (`SafeAgents/Power/Axioms/FirstLNec.lean`); the `θ`-model for every
`θ ∈ (0, 2)`, for the independence of (P3a) (`firstPRoundSum_indep_P3a`); with the paper's `T`,
(L2b) excludes all three forms (`PaperTL2bFormsAll`, with the models `M(n, k, j, ε)` for far atoms
above).
Applied also to plan task 3.4 (17 December 2026): beside (W2) its binary reading (equivalent,
`axiomW2_iff_binary`), the weights without (W1) (`weight_nonneg_axiomW2_iff`), the range of `p₀`
(`weightTheorem_counter_gt_one`), and integer `ζ` over ordered fields, `WeightTheoremInt`, true
exactly for Archimedean fields (`weightTheoremInt_iff_archimedean`).
Wave 9 (17 December 2026): the plan of the first theorems on the SemiMarkov domain and of step (g)
of task 3.8, by hand, `notes/phase-a-g-semimarkov.md` (21 Lean steps Y1 to Y11, J1 to J10). Its
two points for the user are settled without a ruling. Point 2 (question B4): the plan already
says which events enter a trajectory goal's event sequence is derived from axioms on the count,
not chosen, and both readings stay open until then; so both stand as candidates, and that REC
forces every chance event into the sequence for `ζ ≠ 1` (Section 5.1) is a characterisation to be
proved (step J8), with the subset reading failing REC as a finding. Point 1, where step (g) lives
in Lean, is a layout choice: the note's default (a) is taken (`RoundCountObject` on Round models
for G0 to G2, `CountObject` on the general layer from G3, linked by the restriction maps of step
Y1), which keeps decision 16 (a) visible and can be lifted to the general layer through those maps.
Task 3.5 (wave 9; `notes/goals.md`, Section 6): an actual goal is read through a map from the
states to the labels, given as an argument (point 1 (a)); a field of the world model or a product
state type would supply such a map, so (a) is the general form and needs no ruling. The theorems
that bound capability by volume moved verbatim from the trial to
`SafeAgents/Power/Axioms/GoalLanding.lean` (point 2).
Plan task 3.11 (ruling 44), parts (d) and (e), are proved (wave 9;
`SafeAgents/Power/Axioms/LimitPTL.lean`, `Trial/Power/LimitPTL.lean`); with two or more humans P is strictly superadditive wherever every
`I_h` adds, which is stronger than the plan's example. The gap of step X10 is closed: the paper's
objects meet every hypothesis of `firstL_forms_not_selected` (`firstLNecPaper_hyps`).
Plan task 3.11 (ruling 44), parts (a) to (c), are proved (wave 9;
`SafeAgents/Power/Axioms/LimitI.lean`, `Trial/Power/LimitI.lean`) on the product that the plan
describes, in which a component that has ended stays at its last state (`RoundModel.prodStay`, added
beside `RoundModel.prod`). One statement of (c) is false as stated (`limitI_swap`) and stands beside
its repair (`limitICount_prodStay_one_lt`); the identity Σ_n A¹_n A²_n needs one common height
(`limitI_chains_unequal`).
Level C on the Tick domain and on the timed part of the SemiMarkov domain (wave 9;
`SafeAgents/Power/Axioms/LevelCDead.lean`): no capability object meets (C1c), (C2a) and (C5a) there
(`not_axiomsC1cC2aC5aTick`, `not_axiomsC1cC2aC5aSM`), because `nextLaw` reads a history that ends,
by a sub-move, at a terminal state which is not a start state as staying at the state where its
event began. So the 25 claims of `Trial/Power/LevelCSelection.lean` that assume the three are proved
emptily, `SMFirstTheoremGAC` and `TickFirstTheoremGAC` hold emptily too, and `FindingCDtTickNotPow`
is false (`not_findingCDtTickNotPow`). As with the drafting slip of 15 December 2026 (the standing
rule to repair such cases at once) and under ruling 112, the main session repairs it without a
ruling, and replaces nothing: a second reading of the next start state, in which such a history
lands at the terminal state where it ends, is added beside `nextLaw`, with the step readings of
(C4-t) and (C5a) and the claims restated with it beside the old ones (agent S3QG). Two other repairs
stay possible, to be added beside if wanted: a domain clause that every event ends at a start state
(on which the two readings agree), and reading (C4-t) and (C5a) only at states whose events cannot
end so.
Result of the repair (S3QG; `SafeAgents/Power/Axioms/LevelCEnd.lean`, `LevelCEndSat.lean`): with the
next start state read at the end of the event (`nextLawEnd`), (C1c), (C2a), (C3-t), (C4-t-End) and
(C5a-End) are met on both domains (`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`, `…_SM`), by the
capability in time `E e^(−τ)`, set to 0 where a move inside an event lands; it has the forms (M4)
and (S4) with `f = id` (`levelCEndGAC_tickGACForm`, `…_smGACForm`), so the restated first theorems
(`Trial/Power/LevelCEnd.lean`, 29 claims, open) are not empty. The paper's capability, which is 1 at
a goal state where a move inside an event lands, is no witness [by hand]. The two other repairs are
not added.
The open statements of the domain trial files (wave 9, S3QB; task 3.8 (b)): 24 are proved and moved
verbatim to the library (`SafeAgents/Models/RoundImage.lean`, `Domains/TickModelImage.lean`,
`Domains/SemiMarkovModelImage.lean`, `SafeAgents/Power/Axioms/TickOps.lean`, `SemiMarkovOps.lean`,
`TickFindingsC.lean`). `gacMinOver_le_profile` is false as stated, since its minimum reads a profile
other than the one on the right (`not_gacMinOver_le_profile`); the repair with one profile on both
sides is proved beside it (`gacMinOver_le_profile_same`, `BasesMin.lean`; ruling 112). Open:
`IsRound.prod_nextWaypointAt`, expected to fail over a semiring that is not commutative.
Wave 10 (S3RE): (M3) holds with the steps read at the end of the event as with the old reading
(`findingC4aC3tEnd`, `findingC4aC3tSMEnd`, `SafeAgents/Power/Axioms/LevelCEndFind.lean`), since the
counter-situation's events end at start states; the restated claims of the levels I and P follow
from the claims on the forms and the restated first theorems (`Trial/Power/LevelCEnd.lean`); and
(T4a) excludes the normalised first form of the level T for every γ_r ∈ (0, 1)
(`FindingT4aNormFirst`, `SafeAgents/Power/Axioms/LimitT4.lean`), which closes plan task 3.11.
Wave 10 (S3RB): the readings of the levels I, P, T and L on the SemiMarkov domain and their 16 first
theorems (`SafeAgents/Power/Axioms/SMLevels.lean`, `SMLevelsT.lean`; `Trial/Power/SMLevels.lean`,
all open), with level C read at the end of the event, since the old readings admit no object.
Choices, reversible and taken without a ruling (ruling 112): the compositions (I7-S), (P5-S),
(P5-SC), (P8-S), (T8-S), (T8-SC), (L4-SC) and (L5-S) are read on the race product with a static
second component (`StaticPairSM`), as on the Round domain, beside the race readings `AxiomT8wEv` and
`AxiomL5wEv`; the restriction to the Round domain (`SafeAgents/Power/Axioms/OnRound.lean`) fixes
each human's policy to the first action of the menu; the instant reading of T reads P inside a wait
at a split with a start state at that age. `SMFirstTheoremPWeighted` with (Split) is expected to
fail [by hand]: the form plus `sin(πW)`, `W` the total weight, meets its hypotheses, since `W` is an
integer whenever all weights are 1. The repair `SMFirstTheoremPWeightedScale` adds the scaling of
the weights (`AxiomPWScaleSM`). New candidate axioms: `AxiomPWScaleSM`, `AxiomT8SEv`, `AxiomL5SEv`.
Wave 10 (S3RD): (CR-t) read in one situation follows from (C1c) on both domains, also at events that
end at a terminal state outside the start states (`findingCRtOneSM`, `findingCRtOneTick`), through
the split of the law of the hitting time at the first event
(`SafeAgents/Power/Axioms/LevelCRt.lean`). The verdicts of the candidates of level C are proved in
their positive parts, in full for `selCPaper` (both domains and (CD-tr)) and for
`selCCandPow_verdictCDtr`; the failures they assert stay open, as do the statements on the
operations. The proofs stay in `Trial/Power/LevelCSelection.lean`, since the claims name trial
definitions. Repaired there without a ruling (the standing rule): `FindingCDtTickNotPow`, false
since wave 9 but still a theorem with `sorry`, is now a `def … : Prop` beside
`not_findingCDtTickNotPow`, its statement unchanged.
Wave 10 (S3RA): the first theorems of level C with the steps read at the end of the event hold on
the timed part of the SemiMarkov domain and on the Tick domain (`smFirstTheoremGACEnd`,
`SafeAgents/Power/Axioms/SMFirstGAC.lean`; `tickFirstTheoremGACEnd`, `TickFirstGAC.lean`),
statements unchanged and moved from the trial. The named hypotheses Q1 for lotteries and Q3 are not
used: (C4-t) at the duration 0 gives the mixture rule for `f`, the inverse of the capability of a
hit now with the probability `q`, and (C4-t) at a duration `d` gives the shift, so that Lemma D in
its multiplicative form (`lemmaD_mul`, SemiMarkov) or induction over ticks (Tick) gives `a^t`. Every
law of a hitting time is realised at the root of one gadget of two levels (`SMGadget.sit`,
`TickGadget.sit`). The hypotheses stay in the statements (ruling 109).
Wave 10 (S3RC; step (g), G0): readings taken without a ruling (reversible; ruling 112): tree-shaped
means at most one predecessor per state (`RoundModel.UniqueParent`), not the core's `TreeShaped`;
Assumption T is asked for every robot policy; the count axioms (CN0) to (CN6) are read on realised
multisets, as `IPAt`, (CN5) on goals of nonzero probability, and (CN4) is split into monotonicity
and continuity. In 𝒟₀ an only child is aimed at with probability 1, since the step law is a
probability on the successors; every other family of probabilities is realised
(`FinTree.treeModel`). Finding [proved]: in these readings (CN1) follows from (CN0) and (CN2)
(`axiomCN1_of_CN2`), so the second example of Section 4.5, `(p + p²)/2`, cannot fail (CN1) while
meeting (CN2); that claim needs a reading of (CN2) on the children of one model, which is not
written yet and would stand beside this one (ruling 109). Also proved: (CN6) fails for the count
with `θ ≠ 1` (`countThetaFailsCN6`), and B4 at one chance event whose branches are leaves
(`chanceEventRecorded`): the count is the same for every merging of the branches iff `ζ = 1`. Not
yet on a graph domain G1, which is not defined.
Wave 10 (S3RF): `IsRound.prod_nextWaypointAt` is false as stated (`IsRound.not_prodNextWaypointAt`):
a path of the product multiplies the factors of both components in the order of play, the product of
the kernels all factors of the first before those of the second. The counter-model (`domRFCounter`,
`Trial/Power/OperationsProdCounter.lean`) is over the 2 × 2 matrices over `ZMod 2` with the
entrywise order, which the statement allows (`[Semiring K] [PartialOrder K]`) but which is not
compatible with the addition: over the matrices over ℕ or ℚ, non-negative weights that sum to 1 are
diagonal and commute. The statement stays, as the proposition `IsRound.ProdNextWaypointAt`
(`Trial/Power/Operations.lean`); the repair over a commutative semiring is proved
(`IsRound.prod_nextWaypointAt_comm`, `SafeAgents/Models/Domains/OperationsProd.lean`; ruling 112).
Open: whether it holds over every ordered semiring (`IsOrderedRing`), a variant beside it. With
this, 17 trial files enter the audit (`Audit/Sketch.lean`), among them `Trial/Power/Bases.lean`,
`LimitI.lean`, `LimitPTL.lean` and the files of `Trial/Power/Axioms/` on the paper's forms.
Wave 11 (S3SD): the twelve verdicts of the candidates of level C hold as stated
(`Trial/Power/LevelCSelection.lean`): where an axiom holds for `F ∘ selCPaper`, it forces a
functional equation on `F` in an admissible gadget ((CF-t): `F q = q F(1)`; (CD-t):
`F(a²) F(1) = F(a)²` at two sure waits in a row; (CD-tr): `F(m(q) Q) F(1) = F(m(q)) F(Q)`), which
the candidates other than `f = id` and the powers fail where the verdicts say. `FindingCDtrCDtTick`
is proved (`findingCDtrCDtTick`, factor `φ(1)^d`): under (C1c), (CD-tr) gives (CD-t) on the Tick
domain, and it is strictly stronger (`selCCandLogPer_verdictCDtr`); both stay as candidate axioms.
Open in that file: the ten statements on the operations (`delay`, `failRisk`, `randWait`), which
need `IsTick` carried through the operations and a simulation of the path laws.
Wave 11 (S3SC): with the steps read at the end of the event, the restated claims of level C are
settled (`Trial/Power/LevelCEnd.lean`). Under (C1c), (C2a), (C3-t), (C4-t-End), (C5a-End) the
capability at a start state is a function `G` of the mean discount `D = E a^τ` for one `a ∈ (0, 1)`
(`LevelCEndPow.sm_capv_eq`, `tick_capv_eq`), and the axioms of the selection fix `G`:
`SMFirstTheoremGACPowEnd`, `SMFirstTheoremGACIdEnd`, `FindingCRtSMEnd`, `TickFirstTheoremGACIdEnd`,
`FindingCRtTickEnd` and `TickFirstTheoremGACPowRandEnd` hold. `TickFirstTheoremGACPowEnd` is false
given Q1 for lotteries (`not_tickFirstTheoremGACPowEnd`): on the Tick domain (CD-t) sees only waits
of whole units, under which the log-periodic `ψ` after `levelCEndGAC 1` is invariant; it stays as a
`def … : Prop` beside its disproof, and its repair is the claim with (CD-tr), proved. So the
selection on the Tick domain needs (CD-tr), as wave 9 expected for the old readings. Of the 18
restated claims of levels I and P, 14 follow from the old claims on the forms alone (`…_of_form`);
the four with (CD-t) on the Tick domain stay open, their versions with (CD-tr) following. That
`SureWait`, `FailRisk` and `RandWait` read `nextLaw` does not matter for these claims, since the
gadgets' events end at start states.
Wave 11 (S3SB): sufficiency on the SemiMarkov domain. `smLdSumIP (levelCEndGAC ω) λ` meets the
readings of level I with (I7-S), and `smWLogSumPP I κ ξ` those of level P, the weighted ones, (P8-S)
and (P5-SC) (`SafeAgents/Power/Axioms/SMSuffI.lean`, `SMSuffP.lean`; the race product with a static
component in `SMSuffStatic.lean`). (P4a) for them is open: it needs
`SemiMarkovModel.domQB_addHuman_old` with the discount weights of `levelCEndGAC ω` and the laws
`SemiMarkovModel.WF`, which the hypotheses of `AxiomP4aSM` do not give. The reading of (P4a) that
assumes `M.WF` and the same of the model with the new human, `AxiomP4aSMWF`, stands beside
`AxiomP4aSM` as a variant (ruling 112; `SMLevelsWF.lean`; weaker, `axiomP4aSMWF_of_axiomP4aSM`), and
the objects meet it for `ξ > 0` (`smWLogSumPP_axiomP4aSMWF`, `SMSuffP4.lean`); plain (P4a) for them
stays open (expected [by hand]). `SMFirstTheoremPWeighted` is refuted up to (P4a)
(`Trial/Power/SMCounter.lean`): the aggregate `PPObject.sinWeight` adds `sin(π Σ_h w_h)` to the
form, which (Split) cannot see, since (Split) relates only profiles of the same total weight;
outright for any objects that meet the hypotheses and realise one human with the weights 1, 2 and
1/2 (`not_smFirstTheoremPWeighted_of_witness`). With `AxiomP4aSMWF` in its place the claim is false
outright given Q1 and Q3 (`not_smFirstTheoremPWeightedWF`, `Trial/Power/SMCounterWF.lean`).
`SMFirstTheoremPWeighted` stays as a `def … : Prop`; its repair `SMFirstTheoremPWeightedScale` (the
scaling of the weights) stays open. The expectation for `SMFirstTheoremTEv` is reversed: on this
domain the powers of one counted human fill the line, so (T8-S) asks of the outer function `Ψ` the
shift identity `Ψ(v + s ld k) = Ψ v + Ψ(s ld k)` on the whole line, which makes a continuous `Ψ`
linear (`linear_of_shift_logb`, `SMSuffT.lean`) and which the kink of X8 fails
(`not_shift_firstTKink`). X8 does not extend, and the claim is expected to hold [a sketch], unlike
`FirstTheoremTRound` on the Round domain (`not_firstTheoremTRound`). Wave 11 (S3SA): step Y6 on the
SemiMarkov domain. The readings of level I (`SMIPAt`) range over every admissible situation of the
domain, while the axioms of level C bind the capability on the timed part only (and its zeros
everywhere, (C2a)); where no time is in the state a capability can be 5 (`SMLeak.leakC`,
`SafeAgents/Power/Axioms/SMFirstIP.lean`). So `SMFirstTheoremIPSep` and `SMFirstTheoremIP` are false
under their named hypotheses (`not_smFirstTheoremIPSep`; `not_smFirstTheoremIP`, with the objects of
S3SB; `Trial/Power/SMFirstIP.lean`). They stay as `def … : Prop`; the repairs
`SMFirstTheoremIPSepC01`, `SMFirstTheoremIPC01` add (C01) (`AxiomC01SM`: the capability in `[0, 1]`
at start states on the whole domain), open (ruling 112). `SMIPSumForm` asks `F` strictly increasing
(ruling 100) but not `f`, unlike `IPSeparable` on the Round domain; so the zero power has the sum
form with `f x = −(x − x²)²`, `F z = max z 0`, `FindingI6dPowerSM` is false
(`not_findingI6dPowerSM`), and `FindingI6aPowerSM` is false given that the scaled profiles of
`levelCEndGAC 1` are realised (`not_findingI6aPowerSM_of`; the premise [by hand]). The definition
stays; the repairs `FindingI6aPowerSMMono`, `FindingI6dPowerSMMono` add
`StrictMonoOn f (Set.Icc 0 1)`, open. `TickIPSumForm` has the same shape, so the restated I6 claims
on both domains (with (CD-t), (CF-t), (CD-tr), at the end of the event) fall to the same
counter-model where they read the steps at the end of the event: `FindingI6dPowerSMCDtEnd`,
`…SMCFtEnd` are false, and `FindingI6aPowerSMCDtEnd`, `…SMCFtEnd`, `FindingI6aPowerWC`, `…WCCDtEnd`,
`…WCCDtrEnd` false given the same premise (now `SafeAgents/Power/Axioms/I6VerdictsClaim.lean`), each
with a `…Mono` repair beside it; those read at the start of the event hold emptily; `SMZ2`, `TickZ2`
and their restatements assume (I5a), which the zero power fails, and stay open. Ruling 100 is not
reopened: the sum forms stay as defined, and the repairs that ask `f` increasing stand beside the
claims (the method of rulings 107 to 112). Y7 (necessity at level P) is open; the leak does not
refute those
claims [by hand].
Wave 11 (S3SE): step (g), G0 on singleton trees, is proved (J5 to J7): the first theorems of the
count `FirstTheoremCountTree`, `FirstTheoremCountTreeN2`, the compatibility `CountCompatRound` with
its consequences `CountCompatCN5`, `CountCompatTheta`, and the examples `CountSquareIndep`,
`CountMixIndep`, `CountProdShort`
(`SafeAgents/Power/Axioms/CountTree{First,Compat,CompatTheta,Examples}.lean`; the six trial claims
moved verbatim). The note's claim that the second example of 4.5 meets (CN2) is false in the
readings on realised multisets, where (CN0) and (CN2) give (CN1) (`not_countMixIndepNote`); beside
`AxiomCN2` stands (CN2) read on the children of one model, `AxiomCN2Cut` (ruling 112), in which the
example meets (CN0), (CN2) and (CN5) and fails (CN1) (`countMixIndepCut`). J8 (G1 on graphs) is
next.

**18 December 2026, wave 11 (S3SE): step J8, G1 and B4.** G1's compatibility with the unfolding is
read as (CN1) on the domain 𝒟₁ of acyclic graphs with singleton goals (`singletonDagDomain`, 𝒟₀
without the condition of one predecessor): the root of the unfolding has the pairs `(q, V(c))` of
the state. An explicit unfolding model, with paths as states, is not stated. On 𝒟₁, (CN0) to (CN5)
give `V = V_θ` and with (CN6) N2 summed over the successors (`firstTheoremCountGraph`,
`firstTheoremCountGraphN2`, `CountGraph.lean`). B4: the count of goals as states meets (CN1) on 𝒟₁
only for `ζ = 1` (`stateGoalCountFailsREC`, `CountGraphB4.lean`). Beside `AxiomCN3` and
`AxiomCN4Cont` stand their readings on one tree model, `AxiomCN3Cut` and `AxiomCN4ContTree` (ruling
112); in these readings the note's second example of 4.5 meets (CN0), (CN2), (CN3), continuity and
(CN5) and fails (CN1) (`countMixIndepOne`, `CountTreeCutReadings.lean`).

**18 December 2026, wave 11 (S3SG): the parallel products.** Of the 4 open statements of
`Trial/Parallel/Product.lean`, `parA_rankLaw`, `parA_timeInState` and `parA_wf` are proved and moved
(`SafeAgents/Models/Domains/Parallel/ProductProof.lean`); `parA_waypointBeforeEnd` is false
(`not_parAWaypointBeforeEnd`: `EventTimes` bounds the time of a component only at the end of its
events, so inside a joint event a sub-move of the first component can go back in time and land at a
terminal state), and its repair with `TimeInState` of the first component is proved
(`parA_waypointBeforeEnd_of_timeInState`). Of the 8 of `Trial/Parallel/Clocks.lean`, `parC_rankLaw`
and `parC_rates` are proved and moved (`ClocksProof.lean`); `parC_wf` is false when the first
component has a negative rate at an instant state (`not_parCWF`), its repair with `0 ≤ Λ₁` is proved
(`parC_wf_of_rate_nonneg`); (PE1) `parC_gac_and_add_or` is false for `ω = −1`
(`not_parCGacAndAddOr`), its repair with `0 ≤ ω` is open; `parC_gac_terminal_right` and
`parC_gac_decided` are proved in the trial; `parC_gac_pair_ge` and `parC_gac_pair_eq_rate_zero` stay
open. The false claims stay as `def … : Prop` with their statements unchanged, the repairs beside
them (ruling 112).

**18 December 2026, wave 11 (S3SF): the operations of the level-C selection.** Of the ten statements
on the operations in `Trial/Power/LevelCSelection.lean`, `delay_sureWait` (both domains) is proved
as stated. `failRisk_failRisk` (both domains) and `randWait_randWait` are false: the robot's policy
may be zero at the non-terminal `s₀`, so the path law from `s₀` has mass 0 and the law of the next
start state is no point mass (counter-model `levelCOpsCex`). They become the closed claims
`FailRiskFailRisk` and `RandWaitRandWait`, statements unchanged, beside `not_failRiskFailRisk` and
`not_randWaitRandWait`; the repairs `…_adm` add admissibility and that `g` is a goal of `h`
(proved). The five statements that an operation keeps a situation admissible stay open, since
admissibility is not known to give the laws of the model (`M.WF`); with `M.WF` added the two delays
are proved (`TickModel.levelCOps_delay_sit_adm_of_wf`, `SemiMarkovModel.delay_timedSit_adm_of_wf`).

**18 December 2026, wave 11 (S3SH): the repairs with (C01) of the level I on the SemiMarkov
domain.** `SMFirstTheoremIPSepC01` is proved and needs no (I7-S): Q1 for sequences gives one
generator at the profiles with an entry 1 at each size, and (I3a) compares any two profiles in
`[0, 1]^n` with a positive entry, all of which a gadget on the timed part realises; its hypotheses
are met (`SMIPC01.exists_axiomsSepC01`), so it does not hold only emptily. It was moved verbatim to
`SafeAgents/Power/Axioms/SMIPC01Claim.lean`. Without (C01) the separable form still holds on the
realised profiles in `[0, 1]` (`SMIPC01.separable_on_unit`): the leak adds only profiles outside.
`SMFirstTheoremIPC01` stays open; with static multiples (`SMStaticMultiples`) as a further
hypothesis it is proved (`smFirstTheoremIPC01Static`). It and the five claims of step Y7, with or
without (C01), need admissible static race products (`ParAdm`), which the library does not build
yet; the (C01) variants of the five are stated beside them (`Trial/Power/SMFirstPC01.lean`, ruling
112).

**18 December 2026, wave 11 (S3SE): steps J9 and J10, G2 and G3.** G2's compatibility is read as: on
the models of 𝒟₂ whose masses all equal `p₀` the count is a count of G1, one that meets (CN0) to
(CN6) on 𝒟₁ (`AxiomG2Compat`). The first theorem of G2 takes as an axiom the shape in which the note
states (W2), N2 with a factor `W(Ψ(c))` of each successor's term (`AxiomG2Shape`), as the note does;
the split of a successor is read on realised triples (`AxiomG2Split`). Deriving the shape from count
axioms read on 𝒟₂ is open, a variant to add beside it (ruling 112). In the reading in which the root
term carries the weight of its own mass, the split with a shared future forces `ζ = 1`
(`rootWeightSplit_exponent`). G3 is read on the rule of a state, `c(d) + δ(d) Σ q^ζ x`, with `δ`
monotone or antitone as the regularity; SemiMarkov models with durations are not built. The
per-state reading of the note stands beside D-t as a variant (ruling 109); on the rule it fails the
split and the zero wait, and the two agree exactly at `d = 1`.

**18 December 2026, wave 11 (S3SG follow-up): the clock product.** `parC_gac_pair_ge` (PE1),
`parC_gac_pair_eq_rate_zero` and the repair `parC_gac_and_add_or_of_nonneg` (`0 ≤ ω`) are proved, by
one strong induction on the sum of the ranks; with `parC_gac_terminal_right` and `parC_gac_decided`
(PE2) they are moved verbatim to `SafeAgents/Power/Axioms/ParClockGac.lean`.
`Trial/Parallel/Clocks.lean` keeps only the two false claims with their disproofs, has no `sorry`
and is in the audit. `Trial/Parallel/Relations.lean`, `TickProduct.lean` and
`SemiMarkovProduct.lean` (20 open statements) are not attempted.

**18 December 2026, wave 11 (S3SE): G2 from count axioms.** Beside the first theorem of G2 with the
shape as an axiom stands the variant without it (ruling 112). On 𝒟₂ the count axioms (CN1) to (CN4)
and (CN6) are read on the triples `(Ψ(c), q_c, V(c))`, since on the pairs `(q, V(c))` they would
keep the masses out, which N2-w needs; (CN5) is read on the models with equal masses only, since on
all of 𝒟₂ N2-w fails it for `ζ ≠ 1` (`not_n2WeightCount_cn5`). In this reading the shape does not
follow: `FirstTheoremCountWeightedAx` is false (`not_firstTheoremCountWeightedAx`; the
counter-object `n2WeightPlusCount` adds `max(q − w(c), 0) V(c)`, a term the axioms leave free where
`q > w(c)`). The candidate axiom that closes the gap in count terms, the compatibility at every mass
(`AxiomG2CompatAll`), is met by N2-w and failed by the counter-object; the claim with it,
`FirstTheoremCountWeightedAll`, is open. The root term scaled by `w(s)^(1−ζ)` is not REC on the
triples for `ζ ≠ 1` (`not_scaledWeightCount_cw1`).

**18 December 2026, wave 11 (S3SH): static race products; `SMFirstTheoremIPC01` and the level P
for one human.** The race product of a form with a static one (no draws) runs the moves of the
first, so its event times are those of the first (`EventGameForm.parA_eventTimes_static`). The
gadget raced with a static situation with one state and `k` goals that hold there is admissible as
a race product (`SMIPC01.race_parAdm`) and realises `m`, `k` ones and `k • m` together, so every
capability object with the form `SMGACForm` has static multiples (`smStaticMultiples`).
`SMFirstTheoremIPC01` is therefore proved and was moved verbatim to
`SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`; without (C01) the level I has the log form on the
filled profiles (`SMIPC01.logForm_filled`). `SMFirstTheoremPOne` is proved and needs no (C01): the
gadget realises every real power `x` of its human, the static situation the power `λ ld k`, (I7-S)
adds the two in the race product, (P8-S) with (P1a) gives `F(x + λ ld k) = F(x) + F(λ ld k)` for the
aggregate `F` of one human, and (P2a) with the shift lemma on the whole line makes `F` linear
(`SMIPC01.one_linear`). It and its (C01) variant were moved verbatim to `SMFirstPOneClaim.lean`.
The other four claims of step Y7, with or without (C01), stay open: they need realisations of
profiles of several humans, and `SMFirstTheoremPSum` and the weighted claim the bystanders of
(P4a).

**18 December 2026, wave 11 (S3SE): G2 with the compatibility at every mass.**
`FirstTheoremCountWeightedAll` is proved (`firstTheoremCountWeightedAll`,
`SafeAgents/Power/Axioms/CountWeightedAll.lean`), and needs neither (CW4) nor (CW6): the
compatibility at every mass, the split, (CN0) on 𝒟₂ and (CW1) to (CW3) give N2-w on 𝒟₂
(`countWeighted_of_compatAll`). At each mass `p` G1 makes the count N2 with some `A(p), Z(p) > 0`;
two-level tree models with masses realise the triples, so the count has the local rule
`V(s) = 1 + Σ_c (A(Ψ(c)) q_c)^Z(Ψ(c)) V(c)` on 𝒟₂; the split at `q = 1, ½, ¼` makes `Z` constant,
which is the shape of G2 with `W = A^ζ`. With `n2WeightCount_compatAll` and
`not_firstTheoremCountWeightedAx`: under the split and the readings on triples, the count is N2-w
on 𝒟₂ exactly when the compatibility holds at every mass; at `p₀` alone it is not enough.

**18 December 2026, wave 11 (S3SG): the race product on the Tick and SemiMarkov domains.** Of
the 20 open statements of `Trial/Parallel/Relations.lean`, `TickProduct.lean` and
`SemiMarkovProduct.lean`, four are proved and moved verbatim to the library
(`parA_eventPersistent`, `parA_timed`, `syncProd_isTick`, `syncProd_isSemiMarkov`; the files
`TickProductProof.lean`, `SemiMarkovProductProof.lean`, `SyncProductProof.lean` in
`SafeAgents/Models/Domains/Parallel/`).
Two are false and stand as the closed claims `ParAIsTick` and `ParAIsSemiMarkov` with their
disproofs. The clause `unit` of the Tick domain fails at a state of phase `joint₂` that no start
state reaches, where the stored landing of component 1 lies two units ahead; it holds along every
history from a start state (`parA_unit_of_history`), and the repair `parA_isTick_reach` asks it
there. `IsMatching` and `ParMatched` ask `μ (κ j) = j` only for players and owners of draws, so a
chance mover of component 2 without draws can be sent back to a believed human, whose joint
policy must then keep to an empty menu; the repair `parA_isSemiMarkov_of_inverse` asks
`μ (κ j) = j` for every mover. The other 14 (laws of `parA` at common times, capabilities of pair
goals) stay open.

**18 December 2026, wave 11 (S3SH): the level P with several humans on the SemiMarkov domain.**
A gadget with `N` counted humans and two roots realises at each root any capabilities in `[0, 1]`
with a positive one per human (`SMMulti.realise_sit`); raced with a static situation with `N`
humans it realises two real profiles of one size and their shifts by `λ ld k` with unit weights
(`SMMulti.multiPair`, by (I7-S)). `SMFirstTheoremPMean` and `SMFirstTheoremPMeanNonneg` are
therefore proved, with their (C01) variants, which do not use (C01); all four were moved
verbatim to `SafeAgents/Power/Axioms/SMFirstPMeanClaim.lean`. The Round lemma
`pRound_logMean` is applied to the aggregate shifted into `[0, ∞)` (`pLine_logMean`). This
differs between the domains (ruling 82 (c)): `FirstTheoremPRoundMean` is false on the Round
domain, while here every real power is realised and (P7a) is not idle. The hypotheses of the two
claims are met together (`exists_axiomsPMean`, with the log-mean aggregate `smLogMeanPP`); for
the (C01) variants this is not shown. `SMFirstTheoremPSum` and `SMFirstTheoremPWeightedScale`
stay open: (P4a) speaks only of the situations of models `SemiMarkovModel` with a bystander added
by `addHuman`, and the gadgets are timed situations of another form. Beside the sum claim stands
`SMFirstTheoremPSumWF` with (P4a) read with the laws of the models (open; it gives the claim,
and its hypotheses are met, `exists_axiomsPSumWF`). Whether any aggregate meets plain
`AxiomP4aSM` is open: it turns on whether admissibility gives the laws of the form that
`addHuman_cap_old` uses.

**18 December 2026, wave 11 (S3SE): step Y9, the level T per event on the SemiMarkov domain.**
The analysis is proved: a function of the lists of event pairs that plays can give, with (T0-w),
the merge, (T2-w), (T3-w), (T5-w), (T6-w) and the shift by static components, has the form
`s · (−ld Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)) / η` under Q1 for sequences, with `η > 0` under
(T4a) (`firstTEv_core`, `firstTEv_core_T4a`, `SafeAgents/Power/Axioms/SMFirstTEvCore.lean`), and
the form meets these hypotheses (`firstTEvHyp_evCE`). The sketch of the note's Section 3.5 assumed
the weighted form per event; the step at the durations is new: (T3-w) between
`(x, h) (y, h) (z, 1)` and `(u, 2h) (z, 1)` makes the map of a duration `h` affine when that of
`2h` is (`evAffine_of_comp`), and dyadic induction with continuity gives the weight `[d]`.
`SMFirstTheoremTEv` and `SMFirstTheoremTEvSC` both follow from one open statement on the domain,
`SMEvRealisationClaim` (every list of a play realised with one counted human, with its shifts by
static components; `Trial/Power/SMFirstTEv.lean`). The proof uses no form of the level P, nor
(P3a), (P4a), (P5-SC), (T7-w) or (T8-SC): the two claims have one proof, and (P4a) does not block
them. The realisation needs a gadget whose plays carry prescribed durations and values of `P`.

**18 December 2026, wave 11 (S3SG round 4): a component that ends inside an event.** Ten of the
14 open statements on the race product are false as stated, all by one counter-model
(`parSGStuckCounter`, `Trial/Parallel/StuckEvent.lean`): two one-move worlds, members of the Tick
and of the timed SemiMarkov domains with persistent goals and weak coverage, whose second
component's only move is a sub-move of duration 0 to a terminal state. It wins the race, the
product is then terminal in the phase of component 2 and component 1 never moves; so the pair
goal has capability 0 while each component's goal has 1, and the law of the product at time 1 is
not the product of the laws. None of `IsTick`, `IsSemiMarkov`, `TimeInState`, `EventTimes` rules
this out. The ten stand as closed claims with their disproofs (`ParAStateAtProd`,
`ParAStatesAtProd`, `ParAGacPairGe`, `ParAGacDecided`, `ParAWeakOfPersistent`, `ParADecidedCap`,
`ParAPairGe` and the last three primed); the repairs beside them add `WaypointBeforeEnd` for both
components and are open. `parA_static_cap` (both domains), `parA_sync_round` and `parA_sync_gac`
stay open. Weak coverage at `parFreshStart`, a field of `TickSit.ParAdm`, is therefore not given
by goal persistence alone; the docstrings that said so are corrected.

**Wave 11, S3SH round 4 (18 December 2026): the log-sum claims of the level P on the SemiMarkov
domain proved.** `SMFirstTheoremPSum`, `SMFirstTheoremPWeightedScale` and their variants with
(P4a) on the well-formed models and with (C01) are proved and moved verbatim to
`SafeAgents/Power/Axioms/SMFirstPSumClaim.lean` and `SMFirstPWScaleClaim.lean`. (P4a) speaks only
of the situations of models `SemiMarkovModel`, and that suffices: the models with one terminal
state per goal (`SMLat.latModel`) are well-formed, every capability there is 1 by (C3t), so they
realise the profiles `{λ ld j : j ≥ 1}`, with bystanders added by `addHuman` (`SMLat.latAdd`).
The Round steps run at these profiles only, and (P5-SC) with the continuity of (P2a) carries the
form to every profile (`SMLat.logSumForm`). The weighted case realises every weighted profile
with positive weights by a gadget whose capabilities do not read the weights (`SMWLat.realise`),
then uses (Split), the scaling and the continuity in a weight (`SMWLat.weightedForm`). (C01) is not
used. Open: whether plain (P4a), on all models, is met together with the other hypotheses; if
not, `SMFirstTheoremPSum` and `SMFirstTheoremPWeightedScale` hold only emptily, while the
hypotheses of `SMFirstTheoremPSumWF` are met (`exists_axiomsPSumWF`).

**Wave 11, S3SE (18 December 2026): the first theorems of the level T per event proved (step
Y9).** `SMFirstTheoremTEvSC` and `SMFirstTheoremTEv` are proved and moved verbatim to
`SafeAgents/Power/Axioms/SMFirstTEvClaim.lean`. They do not go through `SMEvRealisationClaim`,
which asks the race product of a chain and a static component to be admissible at every start
state (`parStart`, the phases fresh, pend₁ and pend₂). It is expected to be false [by hand]: with a
draw that the chain does not charge, the state in phase pend₁ has no move, weak coverage then
puts the chain state in a target, and lists with a negative first value cannot be realised. It
stays open in `Trial/Power/SMFirstTEv.lean`. Beside it (ruling 112), `SMEvRealisationFresh` reads
the race product at its fresh pairs of start states (`TimedSit.parFresh`) and is proved from the
hypotheses of `SMFirstTheoremPOne` with `c₀ = κ λ` (`SMEvChain.smEvRealisationFresh`, chains of
`SMEvChain*.lean`); both claims follow (`smTEv_forms_of_realisationFresh`), with no use of (P3a),
(P4a), (P5-SC), (T7-w) or (T8-SC). So, unlike on the Round domain, the claim without (T8-SC)
holds. `SMFirstTEvCore.lean` was split into `SMFirstTEvBase`, `SMFirstTEvPair` and
`SMFirstTEvCore`, names unchanged.

**Wave 11, S3SH round 5 (18 December 2026): plain (P4a) holds for the weighted log-sum
aggregate.** The question left open in round 4 is settled: `smWLogSumPP` meets (P4a) as read
(`smWLogSumPP_axiomP4aSM`, `ξ > 0`) on every model with admissible situations, without the laws of
the models (`SafeAgents/Power/Axioms/SMSuffP4Plain.lean`). A round is compared sub-move by
sub-move: the old humans' conditional laws read the old marginal only, the new human's has mass 1
at a valid draw, and the transition and wait read the old actions only, so the old humans keep
their capabilities and powers (`SMP4.cap_old`, `SMP4.ipv_old`). Consequences: the hypotheses of
`SMFirstTheoremPSum` and `SMFirstTheoremPWeightedScale` are met together (`exists_axiomsPSum`,
`exists_axiomsPWScale`), so neither holds only emptily; and `SMFirstTheoremPWeighted` is false
under Q1 and Q3 alone (`not_smFirstTheoremPWeighted`, `Trial/Power/SMCounterP4.lean`). The
hypotheses of `SMFirstTheoremPMeanC01` and `…PMeanNonnegC01` are met by the tamed capability
(`SMPMeanC01.exists_axiomsPMeanC01`). Open: whether those of `SMFirstTheoremPSumC01` and
`…PWeightedScaleC01` are met together (plain (P4a) for the aggregate on `tameC`).

**Wave 11, S3SG round 5 (18 December 2026): two more ways the race product differs from its
components.** First, a goal label outside the human's goal set: its believed policy may charge
actions off the menu, the component weighs such a move by its own wait, the race product by the
difference of the times. So `parA_static_cap(')`, `parA_decided_cap_of_waypointEnd(')` and
`parA_pair_ge_of_waypointEnd(')` are false; they stand as closed claims with disproofs
(`Trial/Parallel/OffMenu.lean`). The repairs with the goals in the goal sets,
`parA_static_cap_of_carrier(')` and `parA_decided_cap_of_carrier(')`, are proved
(`SafeAgents/Power/Axioms/ParStaticCap.lean`, `ParDecidedCap.lean`); `parA_pair_ge_of_carrier(')` is
open (proved in wave 12). Second, `TimeInState` lets a move inside an event keep the time while it
has a wait, which the race product drops: `parA_gac_decided_of_waypointEnd` is false
(`Trial/Parallel/SubMoveWait.lean`), repaired by `parA_gac_decided_of_subNoWait` (no wait inside an
event of component 1; proved, `ParDecidedGac.lean`). Open: `parA_pair_ge_of_carrier(')`,
`parA_weak_of_persistent_of_waypointEnd(')`, `parA_stateAt_prod_of_waypointEnd`,
`parA_statesAt_prod_of_waypointEnd`, `parA_gac_pair_ge_of_waypointEnd`.

**Wave 11, S3SH round 6 (18 December 2026): the operations of the level C keep admissibility;
the (C01) sum forms are not empty.** The five statements that the delay, the risk of failure and
the wait of a random duration do not lead out of the domain are proved as stated, without the
laws `M.WF`, and moved verbatim with the operations to
`SafeAgents/Power/Axioms/LevelCOpsAdmClaim.lean` and `LevelCOpsAdmSMClaim.lean`. Admissibility
does not give `M.WF` (`TickModel.LevelCAdmGivesWF`, false: a goal label listed twice), but it
gives the three laws the image reads (`levelCAdm_laws_of_adm`). The hypotheses of
`SMFirstTheoremPSumC01` and `…PWeightedScaleC01` are met together, by the fitted capability
`SMPSumC01.fitC (levelCEndGAC 1)` (`SMSuffPSumC01.lean`). So none of the proved log-sum,
weighted and log-mean claims of the level P on the SemiMarkov domain holds only emptily.

**Wave 11, S3SE (18 December 2026): `SMEvRealisationClaim` is false; the six first theorems of
the level L per event are proved.** The realisation per event asks weak coverage of the race
product at every state of `parStart`. With a static second component, a state
`(x₁, x₂, pend₁ p)` whose draw `p` is not charged by `x₁` has no move, so `x₁` must lie in a
target; for `levelCEndGAC 1`, `smLdSumIP _ 1` and `smWLogSumPP _ 1 1` no goal holds at a start
state of negative aggregate, so the list `[(−1, 1), (−1, 1), (−1, 1)]` is not realised
(`not_smEvRealisationClaim`, under Q1 and Q3; the closed claim stays in
`Trial/Power/SMFirstTEv.lean`). The repair `SMEvRealisationFresh` was already proved. The six
claims `SMFirstTheoremLEv…` are proved as stated and moved verbatim to
`SafeAgents/Power/Axioms/SMFirstLEvClaim.lean`; no variant with fresh readings was needed, since
`StaticPairSM` in (L5-S) asks `ParAdm`, which is weak coverage at the fresh start. The proof
splits into an abstract core (`FirstLCore.lean`: (L1a), (L2a), (L3c), (L4a), every lottery
realised, `Ψ δ_0 = 0` and a shift equation give the three forms) and its use on the domain
(`SMFirstLGadget.lean`: gadgets realise every lottery on ℝ as the law of T per event, race
products with static components shift a sure law). (L4-SC) and (T8-SC) are not used. Open:
whether one object meets all hypotheses of the six claims.

**Wave 11, S3SG round 6 (18 December 2026): weak coverage of the race product under goal
persistence.** `parA_weak_of_persistent_of_waypointEnd` (Tick) and its primed form (SemiMarkov)
are proved with the statements unchanged and moved verbatim to
`SafeAgents/Power/Axioms/ParWeakCover.lean`, with helpers in `ParWeakReach.lean` and
`ParWeakSteps.lean`. A component state in its persistent goal that is not terminal has a positive
reach probability, since by `WaypointBeforeEnd` the next waypoint move hits; an invariant per
phase (`parSGPosInv`) holds at the fresh start and is kept by some charged move of the product
(`parSG_par_step`); induction on the rank gives positivity. Still open, with no counter-model:
`parA_pair_ge_of_carrier(')` (proved in wave 12; it needs a division-free form of the discounted
values, since the factor `χ` may be 0), the three `…_of_waypointEnd` of
`Trial/Parallel/Relations.lean` (they need a coupling of the race product with the pair of
independent plays; neither the off-menu nor the sub-move-wait counter-model refutes them),
`parA_sync_round` and `parA_sync_gac` (they need a simulation of joint events through the sub-moves
of a round).

**Wave 11, S3SE round 7 (18 December 2026): the level L per event is not vacuous; Y11, the step
paths.** One family of objects meets all hypotheses of the six claims `SMFirstTheoremLEv…`
together (`exists_axiomsLEvAll`, `SafeAgents/Power/Axioms/SMExistsL.lean`): C, I and P as in
`exists_axiomsPSum`, T the third form per event (`smEvTP P 1 (1/2) 1`) and L the form
`−ld E 2^(−T)` (`smEvLP T 1 1`); so no `not_…` claim is needed. For Y11 the instant readings of
(T1) to (T7) exist since wave 10, and the compositions of (T8) read only values of T, so no
reading is added. The agreement on step paths of the note's Section 3.6 is the closed claim
`SMInstStepAgreement`, proved: the integral `∫_0^∞ γ^u 2^(−η p(u)) du` is `(1 − γ)/ln(1/γ)`
times the sum per event with the last value weighted by `1/(1 − γ)`. With the weight 1 at the end,
as in the sum per event of a play, it is false (`not_smInstStepAgreementPlain`). Open: the
instant forms of T with their first theorem, and the link from `InstPath` to the step paths of
plays.

**Wave 11, S3SH round 7 (18 December 2026): the (I6a) refutations outright; the repairs with `f`
increasing.** The scaled profiles of `levelCEndGAC 1` are realised on both domains, for every I
(`SMScaled.scaledRealisedSM_levelCEndGAC`, `TickScaled.scaledRealised_levelCEndGAC`): the
profile is built afresh, on the SemiMarkov domain by a wait with a cut clock whose discount weight
exceeds 1, on the Tick domain by a gadget over coins. So the conditional refutations of (I6a)
hold outright (`not_findingI6aPowerSM` and five restatements, now in `I6VerdictsClaim.lean`).
Eight of the nine repairs with `f` strictly increasing on `[0, 1]` are proved, through a scaling
argument (F2 and F3) on gadgets with a sure or random wait (`SMPowMono*.lean`,
`TickPowMono.lean`). `FindingI6aPowerWCCDtEndMono` stays open: it does not reduce to
`FindingI6aPowerWCMono`, since `TickFirstTheoremGACPowEnd` fails, and no counter-model is known.
The zero power fails (I5a) for `levelCEndGAC 1` on both domains, so that counter-model does not
touch `SMZ2` and `TickZ2`, which stay open. The proved trial claims stay in the trial for now:
they depend on trial definitions of `Trial/Power/LevelCEnd.lean`.

**Wave 11, S3SE round 8 (18 December 2026): the instant path of a play and the instant forms of
T (step Y11).** For an admissible situation and a play with the event pairs `qs ++ [(y, 1)]`, the
instant path is the step path exactly when every age before the end is exposed by a split, every
split shows P at the last start state, and P at the end state is `y`
(`TimedSit.instPath_stepPath_iff`). The note's link with the constancy only is false
(`not_smInstPathStepClaim`: a play can end at a terminal state that is not a start state); with
P at the end state it is equivalent to the exposure of every age by some split, open; with the
exposure as well it holds. Of the two instant sums, the one with the end weight 1 equals the sum
per event on step paths, and the one with the end weight `1/(1 − γ)` is strictly smaller once a
duration is positive. So the first theorem on step plays with the end weight 1 follows from the
one per event (`smFirstTheoremTStepEnd`); with `1/(1 − γ)` it is open and holds when every step
play has the duration 0; under the instant readings both end weights are open, since the library
realises instant paths only on plays of the duration 0. At the merge the five open claims and the
equivalence moved from the library to the trial (`Trial/Power/SMInstClaims.lean`): open claims
stay in the trial until they are settled. Observation of S3SE, not a claim: `SplitOf` ties the
humans of a split to the original only through the law of the start time and admissibility, not
through their goals, so `InstPath` asks splits with other goals to agree on P, which may be
stronger than meant.

**Wave 11, S3SH round 8 (a), migration of 21 December 2026: the proved I6 closure is in the
library.** The no-`sorry` closure of the proved I6 claims moved without a change of statement to
`PaperGAC.lean`, `LevelCSelectionForms.lean`, `LevelCEndClaims.lean`, `SMFirstIPPowClaim.lean`
and `I6VerdictsClaim.lean`. Seventy-nine declarations were checked verbatim against their trial
sources; only status comments changed afterwards. The original claims and their eight proved
monotone repairs are therefore library results beside the disproofs, while
`FindingI6aPowerWCCDtEndMono` stays open in the trial (proved in wave 12). Round 8 (b), that open
claim, and (c), `SMZ2` and `TickZ2`, remain the next S3SH proof tasks.

**Wave 11, S3SG round 7 (a), migration of 21 December 2026: pair-capability bounds with waypoint
goal entry.** `parA_pair_ge_of_carrier_of_goalAtWaypoint` and its primed SemiMarkov form are
proved in `ParPairCap.lean`, beside the still-open `parA_pair_ge_of_carrier(')` (proved in wave 12).
Each repaired theorem adds `parSGGoalAtWaypoint` for component 2: `Persistent` alone lets component
2 enter its goal by a sub-move while component 1 is already in its goal, where the candidate
division-free value is not a sub-solution. This is a limitation of that proof route, not a
counter-model to the original bounds. The value `parSGPrV` uses multipliers rather than division and
is proved below the pair capability at every phase (`ParPairComp.lean`, `ParPairMoves.lean`,
`ParPairV.lean`, `ParPairDraws.lean`, `ParPairSteps.lean`, `ParPairRace.lean`). Multiplicativity is
localized to an additive time domain. On Tick it is the integer-cast domain and the factor is `γ^n`
(`parSGTickFactor`); the actual and abstract product weights agree only on the reachable closure,
where `parA_unit_of_history` bounds every duration by 0 or 1, so a separate reachable induction
(`parSG_gac_congr_reachable`) is used rather than the false global `parA_isTick`.

**Wave 11, S3SG round 7 (b), 21 December 2026: a strengthened capability repair.**
`parA_gac_pair_ge_of_waypointEnd_of_subNoWait_of_goalAtWaypoint` is proved in
`ParRelationsCap.lean` with lifted profiles. The original `parA_gac_pair_ge_of_waypointEnd`
stays open: besides the waypoint-entry issue of round 7 (a), its `TimeInState` hypothesis permits
a wait on a component sub-move that the product discards, so the new variant also assumes no
sub-move waits. The two path-law repairs stay open; the stuck terminal sub-move is excluded by
`WaypointBeforeEnd`, and no new counter-model was found, leaving a path coupling as the proof
route.

**Wave 11, S3SG round 7 (b), 21 December 2026: component history projections.**
`ParPathProj.lean` proves `parHist₁_isHistory` and `parHist₂_isHistory`: the existing projections
of a race-product history are genuine component histories. `parHistSrc₁` reads component 1's
stored landing in `jointMid` and `joint₂`, and pre-event charges determine when that is required.
These are the first reusable lemmas for the single-time path coupling; the sampling claims and
their path-law recurrence remain open.

**Wave 11, S3SG round 7 (b), 21 December 2026: path-law helper lemmas.**
`ParPathLaw.lean` proves extra-fuel stabilization for `pathLaw.toFinsupp`, the component/product
rank bounds, the empty-race characterization, and the phase-guard invariant with its fresh
witness. These address the fuel and phase bookkeeping of the marginal path-law induction. A first
terminal-characterization attempt was removed after repeated dependent-type normalization
failures; terminal handling and both sampling claims remain open.

**Wave 11, S3SG round 7 (b), 21 December 2026: terminal characterization and invariant
preservation.** The strengthened `parPathInv` requires pending and in-event stored draws to be
charged. Under that invariant, `parPathInv_pre_isEmpty` proves that the product pre-event law is
empty exactly when both tracked components are terminal. The two stored-charge projections and
`parPathInv_move` prove that every product move preserves the invariant. Preservation assumes
`G₁.TimeInState fixed t₁`, since `EventTimes` alone does not keep component 1's state time across
a sub-move, while the joint-phase guard needs that equality. `parSG_pre_joint₂_phase` identifies
the source phases of a `joint₂` pre-event draw. Both sampling claims remain open; the next step is
the marginal projected path-law induction.

**Wave 11, S3SG round 7 (b), 21 December 2026: history endpoints and projected one-step
recursion.** `parPathInv_endState_of_isHistory` extends invariant preservation to every product
history, and `parPathInv_endState_of_pathLaw_charges` applies it to every charged product path.
`parMove₁` names the optional component-1 projection of a product move, with `parHist₁_cons`
giving its list decomposition. `parSG_pathLaw_map_proj₁_succ` then proves the exact finite-list
recursion of the projected product path law: a product move prefixes either one component-1 move
or nothing. This is the algebraic basis for the remaining stuttering/marginal analysis; it does
not yet assert the full component path-law equality, and both sampling claims remain open.

**Wave 11, S3SG round 7 (b), 21 December 2026: joint path-law independence is proved.**
`parSGPathOptionFrom` represents a component path frontier with an optional already-sampled draw,
which is necessary because plain `pathLawFrom` cannot describe pending race phases. The five
non-race frontier steps and the fresh/pending race steps prove `parSGFrontier_step`; in the race,
independent expectations are rearranged draw-by-draw and left, right, and tie outcomes all reduce
to rank-fuel stabilization. `parSG_pathLaw_expect_projPair` generalizes the integrand and proves
the finite-fuel induction using invariant preservation. Its `toFinsupp` corollary,
`parSG_pathLawFrom_map_projPair`, gives the joint path-law identity, and
`parSG_pathLawFrom_map_projPair_fresh` specializes it to exactly the product of the component path
laws from fresh starts. This proves independence of complete paths, not yet the waypoint-based
`stateAt`/`statesAt` equalities; those need the separate product-time and last-waypoint analysis.

**Wave 11, S3SG round 7 (b), 21 December 2026: both sampling repairs are proved.**
`ParPathTime.lean` preserves a product sampling invariant, identifies the unique component-1
waypoint of a completed joint block, and proves that resting states are their own last waypoints.
`parHistPair_lastWaypoint_terminal` then identifies the product and component last-waypoint pairs.
Mapping the fresh joint path law through this function proves
`parSG_stateAt_prod_of_waypointEnd` and `parSG_statesAt_prod_of_waypointEnd`; the original Trial
claims are thin wrappers around them. The original statement has component but not product `WF`,
so the path-law API now takes only product `RankLaw` and `parSGMoveExistence`.
`parSG_moveLaw_isProb` and `parSG_exists_move` prove the latter from the component forms, using
`parSG_parPre_isProb_or_nil` (now public). No waiting-law well-formedness hypothesis is added.
The original capability repair remains open at that point, and round 7 (c) is proved next.

**Wave 11, S3SG round 7 (c), 22 December 2026: the synchronous round and GAC claims are proved.**
`ParSyncRound.lean` proves `parA_nextWaypointAt_fresh_of_round` by a direct pending-draw
round-block induction, and `parA_sync_round_of_round` by scaling the unit-weight waypoint kernel.
`ParRoundGac.lean` proves the next-waypoint and terminal recurrences for GAC, characterizes every
charged synchronous next-waypoint landing by round starts, equal horizons, and lower rank, then
derives `parA_sync_gac_of_round` by strong induction on the sum of component ranks. The original
Trial claims are thin wrappers. Round 7 (b) and (c) are now complete; the original capability
repair is subsequently disproved by a sub-move discount greater than 1.

**Wave 11, S3SG round 7 (b), 22 December 2026: the original capability repair is false.**
`Trial/Parallel/OriginalCap.lean` defines `ParAGacPairGeOfWaypointEnd` with exactly the original
assumptions and proves `not_ParAGacPairGeOfWaypointEnd`. The counter-model has one sub-move with
the well-formed wait `WaitPiece.cut 2 1 (1/2)`, followed by a zero-duration waypoint; component 2
is terminal and already in its goal. At rate 1 the discarded sub-move discount is
`4/3 − (2/3)e⁻¹ > 1`, while product GAC is at most 1. Persistence does close the former
`henter` branch and sub-move weights in `[0,1]` are safe; the original assumptions impose no such
upper bound. The strengthened theorem with no sub-move waits and waypoint goal entry remains
proved. Round 7 is now fully settled under the current definitions. The counterexample does not
address a stronger unit-discount domain: `badWait` would be excluded there (the claim is proved on
it in wave 12). Whether `WF` should require discounts in `[0,1]` remains a model-design question.

### Ruling 113. Commit and push at least every 15 minutes during work, with HANDOVER current

Ruled on 19 December 2026. The user: "new rule: at least every 15 minutes during work you MUST
commit and push the current state with an up to date HANDOVER.md". So, while any work runs
(the main session or its agents), at most 15 minutes pass between pushes, and each push carries
a `HANDOVER.md` that says what runs, where its unfinished work lies and what comes next. Read
with the rules before it: work that has passed `scripts/gate.sh` and both checks goes to the
public branch; work in progress that has not goes, at the same interval, to the private
`drafts/task-*/` (`wip/roundN/`, `PROGRESS.md`), and HANDOVER names the private commit. A push
of HANDOVER alone, without a change of the library, is enough when nothing has passed the gate.

### Ruling 114. One branch: `main`; work only in `main`

Ruled on 19 December 2026. The user, on finding that two sessions had worked for a week on separate
branches (`ccr-bf0cd22b-nf1891` and `claude/focused-albattani-qeqytd`): "do a careful merge of this
and the other session's branch into main. [...] from now on you will only work in main directly." So
both repositories have one working branch, `main`; every session commits and pushes to `main`
directly, starts no branch of its own, and before work fetches `main` and merges what another
session pushed. The merge itself is recorded in `notes/branch-merge-2026-12-19.md`. Ruling 113 (push
at least every 15 minutes) applies to `main`.

### Ruling 115. How the user is asked: a clear, self-contained question with pros and cons and a recommendation

Ruled on 25 December 2026. The user, after a mention of "the freeze question" that did not say what
the question was: "always ask a clear self contained question with pros and cons and a
recommendation". So a question to the user explains in plain words what is asked and why, uses no
working title or label of the plan without its meaning, and gives for each option what speaks for
it and what against it, with one recommendation and its reason. As before, questions come one at a
time, in a question box with answer buttons, and only on what is hard to reverse (ruling 112);
nothing that can go on waits for the answer.

Only the main session asks. The same day, when the app showed a helper session as waiting for an
answer: "are subsessions supposed to ask me questions??" They are not: agents and helper sessions
report open points to the main session as statements, with the default that they used.

### Ruling 116. Decision 1 is frozen where the count is characterised (question B4)

Ruled on 25 December 2026. Asked which events should count as the steps of a person's goal, as a
settled part of the library, with the state of the proofs and the pros and cons of three options
(settle where proved, settle everywhere, leave open), the user chose "Settle where proved
(Recommended)".

So decision 1 (every event is a waypoint, whoever causes it; sub-moves never are) is frozen for
goals whose steps are single states, on the domains on which the axioms (CN0) to (CN6) force it:
trees and acyclic graphs, also with weighted states (library); rounds of fixed lengths; hidden
states, with the recursion asked of the world states; several kinds of events, each of which counts
where it occurs alone (trial, with definitions for review). Everywhere else it stays a hypothesis
that is named where it is used: goals that are sets of states, robots that act one after the other,
random waits, and what else `checkpoints/CHECKPOINT-3.md`, Section 4, lists as not covered. The
count on observed states stays a candidate beside it. No Lean file changes.

### Ruling 117. Questions one by one, only on what the main session cannot decide; a paper draft after steerability

Ruled on 25 December 2026. The user's words: "and ask me one by one about things you can't
decide on your own". The main session reads this as follows, and has told the user so: it
settles the meaning of the remaining trial definitions itself where one reading is clearly
meant, lists them with the choice made, and the user can object; it asks, one question at a time
and in the form of ruling 115, only where it cannot decide. For the definitions that wait for
the user's review (plan rule 37), this replaces the review of each single one before it moves to
the library.

The first question was whether one agent should now turn the results on people's power into a
readable paper draft (axioms, verdict table, which axioms force which formula, what the EMPO
paper's statements need), kept private. The user chose "Yes, but after steerability". So the
draft starts when the steerability part of Stage 4 (task 4.5 in the scope of rulings 51 and 52)
is finished.

### Ruling 118. The robot's rule: versions side by side, told apart by axioms; what a rating reads

Ruled on 25 December 2026, in a discussion that began with a question of the main session: should
the main formula for the robot's rating of an action count how long the action takes
(`metricQMove`) or not (`metricQ`)? The user's words, in this order: "shouldn't that follow from how
the existing formalization handles durations?"; "as worlds are acyclic, no circular dependency can
arise I believe"; "but the robot's action at s does not depend on P(s) but only on L(s') for future
states s'?"; "or is the circularity appearing in the case where the robot's policy is not softmax L
but is a complicated choice constrained by no decline in L? because then indeed L(s) is the
reference value for that constraint..."; "and remember, we are not settling on any one policy but
instead characterize different versions via different axioms, as always".

(a) *No version of the robot's rule is singled out*, as for the metrics (rulings 46 and 109). Each
version is defined beside the others, with a verdict on every axiom and theorems on which axioms
force it. This holds for the rule of ruling 90 too.

(b) *The soft rule on long-term power* rates an action by what comes after the choice,
`Q_r(s, a) = −(1/η) log₂ E[V_L(s′) | a]`. It reads neither `P(s)` nor the duration of the move from
`s`, so in an acyclic world it is computed backwards and nothing is circular. Durations follow from
the design: in the finest models the wait is fixed before the choice (`plan.md`, Section 5.1, ruling
87), so the time that the chosen action takes is the wait in the state after the choice, and `L(s′)`
counts it. In a coarse model the duration of a move may depend on the action (ruling 20 (i)). There
an action of the robot that runs for a while must be a state of its own ("a is under way");
otherwise the rating does not tell one minute from one hour.

(c) *The version that counts the move itself* (`metricQMove`) has the powerlessness during the move
and the discount under the expectation. `P(s)` depends on how the robot chooses at `s`, so the rule
is an equation at every state, and it can have several solutions in an acyclic model. Example: `ζ =
η = 2`, `β_r = 8`; a quick action with the value 0.3; a slow one with the discount 1/2, 20 goals and
the value 0.2 after it. The probability `p` of the slow action solves `p = slow⁻⁴/(slow⁻⁴ + quick⁻⁴)`
with `quick = 0.3`, `slow = 1/(2V) + 0.1`, `V = 1 + 5p² + (1 − p)²`, for `p = 1/2`, `p ≈ 0.41` and
`p ≈ 0.73` (by hand and in exact arithmetic).

(d) *The rule constrained by "no decline in L"* (ruling 90) reads `L(s)` twice, as the reference of
`ΔL(a) = E[L(s′) | s, a] − L(s)` and in the margin `m(s) = L(s) − L_crit`. `L(s)` depends on how the
robot chooses at `s`, so this rule is an equation at `s` as well. First findings of the main session
(by hand and numerically, to be proved):
1. A solution exists at every state, because the rule is continuous in the one number `L(s)` and
   `L(s)` stays between two bounds (intermediate value theorem). It need not be unique.
2. *Harm that the robot is certain to do is already part of `L(s)`.* Example: the discount 1/2 per
   step, `ζ = η = 2`, `L = −(1/2) log₂ V_L`. The robot keeps a door open (three states with the
   count 4 and the powerlessness 1/4) or locks it (one state with the count 4/3 and the
   powerlessness 3/4), and the principal wants it locked. Ruling 90's rule with natural
   exponentials, `w = 1`, `β_A (Q_A(lock) − Q_A(keep)) = 4`, `β = 5`, `L_crit = −1`, `h = 1`,
   `β_L = 20` and the number 1 in the place of `m(s₀)`, so with the penalty `20/(L(s) + 1)`: the
   probabilities 0.023, 0.422 and 0.982 of locking all solve the equation. In the last case `L` is
   0.209 before and 0.208 after locking: hardly a decline.
3. The penalty is scaled by the margin `m(s₀)` at the start state. This depends on all later
   choices, which read the penalty: a circle between states, also in an acyclic world. A fixed
   number in the place of `m(s₀)` removes it.

First versions of the reference, with first verdicts (by hand):

| Reference | exactly one solution | does not depend on the choice at `s` | is the long-term power that people have at `s` |
|---|---|---|---|
| `L(s)` under the rule itself | no | no | yes |
| `L(s)` as if the robot chose at `s` softly for `L` alone | yes | yes | no |
| a soft maximum of `E[L(s′)]` over the actions | yes | yes | no |
| a level that is part of the state, set earlier | yes | yes | no |

The last two properties exclude each other wherever `L(s)` depends on the choice at `s`.

(e) *Work*: a package on constrained rules (the rule family of ruling 90 with the reference as a
parameter, the axioms of ruling 90 (c) and those above, verdicts, characterisations, the example of
the door). The published note on the candidate metric states the condition on coarse models and the
two equations; `notes/hierarchy-metric.md`, Section 2.

*Applied (25 December 2026, first round; `Trial/Rules/`, `notes/constrained-rules.md`):* the versions
of (d) are defined in Lean, with a proved verdict of each on fourteen axioms. Finding 1 of (d) is
proved for the EMPO paper's metric with `ρ = 1` in every model of the Round domain
(`round_own_exists`). For finding 2 at least three solutions are proved, abstractly
(`door_three_solutions`) and in a finite Round model (`round_three_solutions`). That a reference which
does not depend on the choice at `s` cannot be the level that people have there is a theorem for any
determined rule (`exclusion`), and no version of the family has both the true level and a continuous
selection (`not_K4_K6`). Left: whole models, the two versions that read the start state,
characterisations.

### Ruling 119. The code base recommends nothing on normative grounds

Ruled on 25 December 2026, after the main session had called one version of the robot's rule "not
recommended" and had taken this back. The user: "yes. we must not make recommendations in the code
base on normative grounds, at most technical ones. normative recommendations are reserved for
papers. the only way normativity may enter the code base is by me lightly curating which axioms and
candidates to study in the first place."

Read as follows.
* *The code base* is everything in this repository: the Lean files and their docstrings, the notes,
  the plan, the registers and the checkpoint notes. No sentence in it recommends an axiom, a metric,
  a rule or the value of a parameter, or advises against one, because of what is good, safe or fair.
  What a version does is stated as a fact: which axioms it satisfies, which axioms force it, what it
  yields in an example, what it costs.
* *Technical recommendations* are allowed and are named as such: what can be computed or proved,
  which data a definition has to read, which form fits the library, which hypothesis is needed. A
  working default is a technical device and says nothing about which version is better.
* *Normative recommendations* belong in papers.
* *What is studied* is curated by the user. The registers record this as a focus (ruling 109), not
  as an argument for a version.

This extends rulings 46 and 109 and plan rule 41. A search of the repository on the same day found
no other recommendation on normative grounds that is still in force; the remaining ones are
technical, or records of questions that the user has answered.

### Ruling 120. The pool of candidate axioms in Lean, in the reading that fits the note's metrics

Ruled on 25 December 2026. The user asked when the collected candidate axioms will be formalised "in
a way compatible to the weighted case", and ruled for this work: "when formalizing those axioms,
prefer readings that are more likely fulfilled by the candidate metrics from the recently published
note". This is a choice of what is studied (ruling 119), made by the user.

Read as follows.
* Every axiom that speaks of several humans is stated for populations: players with the number of
  humans that each stands for.
* Where the sentence of an axiom allows several readings, the one is formalised that the metrics of
  the published note are more likely to meet, as long as it is a reading of that sentence and still
  excludes some metric. The docstring names the reading. If it is proved that a stricter reading
  fails for these metrics, the docstring says so.
* The verdicts are proved either way; an axiom that the note's metrics fail in every reading stays
  in the pool with that verdict.

### Ruling 121. The comparison with metrics of channel capacity starts, and it is made on models

Ruled on 25 December 2026, after the user had read the paper draft on the power metrics: "i think it
is now time to also compare our candidates for I_h with klyubin-style channel capacity-based
"empowerment" metrics E in an axiomatic way. go about that! the challenge is that E is not based on
goal attainment capabilities but on mdps directly...".

Read as follows.
* This starts step (h) of plan task 3.8.
* The axioms are stated for metrics that read a model itself: which law of the outcome belongs to
  each plan of the person, and operations on models. No axiom of the comparison needs a goal. That
  a metric reads a model only through the capabilities for goals is itself an axiom with a verdict.
* For this comparison the trial may define the channel capacity. Its name stays
  `KlyubinEmpowerment` (in Lean `klyubinEmpowerment`), never just "empowerment". The framework's own
  definitions still use nothing of it (plan Section 2.4).
* Both kinds of metric are compared by axioms, as in rulings 118 and 119: neither is called better.

**Wave 11, S3SE round 9 (22 December 2026): split exposure and the end-state instant-path claim
proved.** `SafeAgents/Power/Axioms/SMSplitExposure.lean` constructs an admissible unit-weight
split at any absolute time `T`. It doubles old ranks, gives midpoint states odd intermediate
ranks, refines events containing sub-moves as a whole, and projects away the deterministic second
half of each cut waypoint. The split preserves the path law and start-time law (`SplitOf`). For
any age before the end of a play, the directly lifted play has either an old boundary start state
or a constructed midpoint at that age; monotonicity makes every later start state strictly later.
Thus `SMSplitExposure.smSplitExposure` proves `SMSplitExposure`, and
`SMSplitExposure.smInstPathStepEndClaim` follows by `smInstPathStepEndClaim_iff`. Both claim
statements and the equivalence moved from the trial without a change of statement. The three
first-theorem claims in `Trial/Power/SMInstClaims.lean` remain open: exposure removes their split
obstruction, but does not by itself derive their trajectory-value forms. The construction uses a
universal unit-weight goal record because `SplitOf` does not couple split humans' goals to the
original ones. It therefore proves the current existential claim, not a stronger intended claim
with such a coupling; strengthening `SplitOf` would require a new construction.

**CIRL utility path law (22 December 2026): proved with commutative scalars.**
`Trial/CIRL/Utility.lean` now proves `utilValue_eq_pathLaw`: the utility value is the expectation
of `histSum` under `pathLawFrom`. The proof strengthens the fuel statement to every `n` with
`G.rank x ≤ n` and inducts on `n`, so destinations use the remaining fuel directly and no
extra-fuel stabilization lemma is needed. The original `Semiring` assumption was repaired to
`CommSemiring`: the Fubini step moves utility discounts through path-law probabilities and is not
valid in a general noncommutative semiring. A trivial semiring is handled by `Subsingleton.elim`;
the nontrivial case uses the rank law and path-law probability. Only standard axioms remain.

**Module-size review (22 December 2026): import-chain splits, no public API changes.** The
large path-time, synchronous-round, and split-exposure modules were split at existing proof
boundaries. `ParPathTime.lean`, `ParSyncRound.lean`, and `SMSplitExposure.lean` remain as root
import shims, so downstream imports and fully qualified names are unchanged. Every resulting
file is below 900 lines. The derived `SplitState` equality instance was replaced by a documented
explicit `.decEq` and instance with the same name and signature; the focused audit now has no
missing or malformed argument entries.

**Wave 12, S3TK round 1 (24 December 2026): Q3 proved.**
`SafeAgents/Axiomatics/ClassicalProofs.lean` proves the named hypothesis Q3 as
`additiveOuter_holds : AdditiveOuter`, through the linearity of a strictly increasing additive
function on the line (`additive_strictMono_linear`); the multiple of `log₂` is `G e · log 2`. The
definition stays in `Classical.lean` (rule 8a), and no theorem loses its argument: corollaries
without it stand beside the originals (ruling 112). `SafeAgents/Power/Axioms/UncondQ3.lean` has
five: `logMeanForm_uncond`, `logSumForm_uncond`, `weightedForm_uncond`, `separable_of_C01_uncond`
and `firstTheoremPRoundSum_uncond`; Q1 remains an argument of each, for sequences and, in the first
four, also for lotteries. Q2 (`InvariantGeneratorShift`, and the trial's `InvariantGeneratorScale`)
is not started in Lean. For the user: whether theorems should later drop the argument for Q3 or
keep both forms (default: both).

**Wave 12, S3TI rounds 1 and 2 (24 December 2026): Proposition 2 on the Round domain, both verbatim
claims disproved.** `Trial/Power/Axioms/FirstIPVerdict.lean` proves `not_firstTheoremIP` from Q1, Q2
(`InvariantGeneratorScale`) and Q3, and `not_firstTheoremIP4S` from Q3. The hypotheses are needed
only because each claim is an implication from them. For `FirstTheoremIP` the first part
(separability) fails for the lexicographic power `lexIP`; for `FirstTheoremIP4S` the second part
(strict convexity on all of `[0, 1]`) fails for `convexCounterIP`; both are read at the EMPO paper's
capability `paperC (1/2)`, which meets (C1a) to (C6a), and the forms `…_of` hold for any capability
that does. With Q3 proved (`FirstIPVerdictUncond.lean`), `not_firstTheoremIP4S'` has no hypothesis
and `not_firstTheoremIP'` keeps Q1 and Q2. The repairs were proved before: `FirstTheoremIP7S`
(ruling 97) and `FirstTheoremIP4SRound` (ruling 98). `FirstTheoremIPZRel` stays open and is expected
to hold [by hand]; `FirstIPVerdictZ.lean` proves its last step (`ipPaperFormGenRel_of_forms`) and
lists the others: the capabilities of carried goals, the outer function from parallel evolutions
with static members, and the inner function.

**Wave 12, S3TF round 1 (24 December 2026): a split of waits coupled with the humans' goals.**
`Trial/Power/SMSplitGoal.lean` states `TimedSit.GoalSplitOf` beside `TimedSit.SplitOf` (ruling 112):
the split also carries the counted humans, the relevant humans at the old states, the weights, the
goals with their volumes, and the targets at the old states. The exposure and the instant path are
read with it. Read verbatim, the two claims `SMGoalSplitExposure` and `SMGoalInstPathStepEndClaim`
are false: the exposure asks a split with unit weights and the coupling keeps the weights, so the
counter-model `SMSplitGoal.sit2`, the chain of one link of duration 1 with the weight 2, has no such
split. The repairs restricted to situations with unit weights, `SMGoalSplitExposureUnit` and
`SMGoalInstPathStepEndClaimUnit`, are stated and open. For the user: whether the relation should
also fix the goals at the new states, which it leaves free, and whether the split should be allowed
other weights than 1 in place of the restriction. The library's `SMSplitExposure`, proved in wave
11, is not affected.

**Wave 12, S3TH round 1 (24 December 2026): step (g), G5, random waits on the rule of a state.** In
`Trial/Power/CountRand.lean` a random wait is a finite family of pairs (probability, duration). The
event rule is the mean of D-t over the wait; the capability rule has the kernel `(q E a^D)^ζ`. With
the compatibility at sure waits (`AxiomG5Sure`), `AxiomG5Chance` characterises the event rule and
`AxiomG5Cap` the capability rule, for `0 < a < 1`; the latter forces the immediate term
`(1 − (E a^D)^ζ)/(1 − a^ζ)`, which the note had left open. The rules agree at `ζ = 1`, and the three
axioms together force `ζ = 1` (`g5_exponent_one`). The mixed variant `capMeanRule` fails (Cap) for
`ζ ≠ 1`. `CountRandCap.lean`: (Cap) read through `E a^(ζD)` characterises the event rule, for
`0 < a < 1` and `ζ > 0`. `CountRandSplit.lean`: both rules meet the split of a random wait, so it
does not separate them. All theorems are proved; the axioms stand side by side (ruling 109), and
which of them is the reading of a random wait is for the user. Open: models with random waits, and
the aim probability `q` under several robots on a model.

**Wave 12, S4D round 1 (24 December 2026): the recall predicates (plan task 4.3).**
`Trial/Resp/Recall.lean` defines for an event game form, from a start state, `CompleteInformation`
of a group, `PerfectGroupRecall` at decision points (the strength of the core's `PerfectRecall`),
and `PerfectGroupRecallAll` and `PerfectRecallAll` at all histories. Proved: all histories imply
decision points; a group of one member has the recall of that member; complete information implies
perfect group recall at decision points, and either of these implies no absent-mindedness.
`RecallCheck.lean` has a Boolean check, sound under the rank law, and the toy as a separating
example: its human has perfect recall at its decision points, but neither complete information nor
perfect recall at all histories. Readings for review: a move of the group is any move owned by a
member, forced moves included; the strength at all histories reads the information map at the
pre-event state of the next move, whoever moves; a group's records must agree as soon as one member
cannot tell the two states apart. No bridge to `GTree.PerfectGroupRecall` is stated. Task 4.4 is not
started.

**Wave 12, S4A (24 December 2026): the round trip gives the tree back up to renaming, proved.**
`RoundTripProof.roundTrip_renaming` (`Trial/Resp/EmbedRoundTrip.lean`, tools in
`EmbedRenaming.lean`) proves the open statement of `Trial/Resp/Embed.lean` verbatim: for a tree
without branches of probability zero and without unary nodes, and every profile, the unfolding of
its image is a renaming of the tree. The well-formedness of the tree is not used. With
`roundTrip_needs` the two hypotheses of question D7 are necessary and sufficient. The statement with
`sorry` stays in `Embed.lean`, since `Trial/Resp/Examples.lean` uses it; replacing it by the theorem
is left for a later step (done on 25 December).

**Wave 12, S9A round 1 (24 December 2026): the splits of an aspiration exist.**
`Trial/Aspiration/SetValuedSplit.lean` proves four statements that `SetValued.lean` had left with
`sorry`, unchanged: `convexHull_subset_mix` (also without a hypothesis on the sets,
`convexHull_subset_mix_of_any`), `SetSpec.exists_drawSplit`, `SetSpec.exists_actSplit` and
`SetSpec.exists_landSplit`, by merging the points of the entries that list the same point.
`SetValued.lean` has no `sorry` left and enters the audit. Lemma 1 of the aspiration paper,
`SetSpec.feas_eq_convexHull_pure`, moved unchanged to `SetValuedLemma1.lean` and is open, as are
`feas_eq_values_hist` and `exists_rule` in `Rule.lean`.

**Wave 12, S9A round 1, completed (25 December 2026): the guarantee of the aspiration rule; what
`exists_rule` says and what it does not.** `feas_eq_values_hist` and `guarantee`
(`Trial/Aspiration/RuleGuarantee.lean`) and `exists_rule` (`RuleExists.lean`) are proved, statements
unchanged. The last is true for an unintended reason: it asks only that the value of the rule lies
in the aspiration, so labels that are sets can code the histories (`exists_rule_of_meets`). The
intended statement, a rule that keeps its aspirations inside a self-supporting family, is
`ExistsPropagatingRule` (`RulePropagates.lean`, with `AspRule.Reached`, `AspRule.PropagatesFrom`
and the stage-by-stage reading `AspRule.PropagatesAt`), and it is false: `not_existsPropagatingRule`
(`RuleCounter.lean`; the player guesses a coin whose result the pre-event state does not show, and
the set-valued recursion chooses separately after each result). Two repairs are proved in the strong
reading (ruling 112): with the hypothesis that the pre-event state of a move determines its source
(`exists_rule_of_sourceDetermined`; it holds where every event is drawn at the source itself,
`sourceDetermined_of_pre_self`), and for every form if the label also stores the source
(`exists_rule_sourceLabel`; the memory of a rule is not part of the information states, question
D11). Open: Lemma 1 (proved since, below). For the user: which repair states what the paper
means, and whether `exists_rule` keeps its name.

**Wave 12, S9B round 1 (24 December 2026): the occupation measure and linear metrics.**
`Trial/Mind/InferenceOcc.lean` proves general facts for the linear value of a fixed procedure: a
linear metric with weight 1, factor 1 and continuation 0 is the occupation measure paired with the
mean contribution of the next move, the flow equation of the occupation measure, its non-negativity
and its support. The two statements of `InferenceOpen.lean` stay open. A finding [by hand]:
`sophFixed_eq_linear` as stated fails at the horizon `n = G.rank x₀` if the start memory `b₀` lists
entries that cancel, because the hypothesis on successors reads the list and the one on beliefs the
measure; the proposed repair, a bound on the ranks of the states that `b₀` charges, is not yet
stated in Lean.

**Wave 12, S9B round 1, continued (25 December 2026): `sophFixed_eq_linear` is false; three repairs
proved.** `not_sophFixedEqLinear` (`Trial/Mind/InferenceCounter.lean`) refutes the closed claim
`SophFixedEqLinear`, a verbatim copy of the statement in `InferenceOpen.lean`: in the model
`Phantom` the start memory lists one state with the weights 1 and −1, the two hypotheses on the rule
hold, and at the horizon of the claim the linear value is 2 and the sophisticated value 7/4. The
cause is the finding of 24 December: one hypothesis reads the list, the other the measure. The
repairs stand side by side in `InferenceFixed.lean` (ruling 112), all proved for every updating rule
whose memories are beliefs given the memory: `sophFixed_eq_linear_of_rank_le` (every state that the
start memory lists has a rank at most the horizon; the counter-model shows that the bound cannot be
raised by one), `sophFixed_eq_linear_of_support` ("believes only successors" read on the measures)
and `sophFixed_eq_linear_of_nonNeg` (a non-negative start memory). So the sophisticated value of a
fixed procedure is its linear value on the form with a mind under each of them, no longer only by
hand. Open: `sophFixed_eq_linear_bayes` (proved since, below). For the user: which repair becomes
the statement.

**Wave 12, S7A round 1 (24 December 2026): four statements of the measurable layer proved.** Under
their names and unchanged: `restLaw_expWait` and `raceKernel_eq_race`
(`Trial/Measurable/ProofsClock.lean`), `measurable_cons` (`ProofsCons.lean`), so that the path law
of a kernel form is not the junk value 0, and `WaitLaw.isProbabilityMeasure_toMeasure`
(`ProofsFamily.lean`). They left `Stated.lean`, which has 6 `sorry` instead of 10: the laws of
probability of the move law, the weighted step law and the path law, the measurability of values,
the path law of the embedding (E6), and the Laplace weight of the finite family.

**Wave 12, S6A round 1 (24 December 2026): the weighted macro form.**
`Trial/Levels/HierarchyWeight.lean` proves `macroForm_weight`, a statement that stood with `sorry`
in `Hierarchy.lean`: for a weight of laws that is multiplicative under concatenation and linear
under mixtures, and non-negative fine weights and cell weights, the weighted closed kernel of the
macro form is the mixture of the lumped exit kernels of the weighted fine kernel. The hypothesis
`hnone` (weight 1 at no wait) is not used. *Completed* (25 December 2026): `macroForm_wf`
(`Trial/Levels/HierarchyWF.lean`), the well-formedness of the macro form, is proved as well, with
the hypothesis `hlive` of the statement; both theorems have left `Hierarchy.lean` under their
original names, and no `sorry` is left in `Trial/Levels/`.

**Wave 12, S3BG round 1 (24 December 2026): count-level quantities on a Round model, for review.**
`Trial/Examples/PowerCount.lean` defines the quantities of the chain without logarithms, with
natural exponents and over any field: `countPower` (`X_h`, the sum of the powers of the capabilities
over the goals), `countAggregate` (`Y`, the sum over the humans of `X_h^(−a)`) and `countLongTerm`
(`W`, the expected discounted sum of `Y^b`, for `ρ = 1`), with the capability as a parameter.
Proved: they read the capability at the listed goals only. They are meant for a worked example over
ℚ (Checkpoint 3), which is not written yet. The logarithmic scales (question B1) are not touched.

**Wave 12, S3BA round 1 (24 December 2026): task 3.1, the embedding theorem at level C.**
`SafeAgents/Power/EmbeddingGAC.lean` proves that the framework's capability, on the image of a
well-formed Round model and at the starts of rounds, obeys the EMPO paper's equation (1)
(`RoundModel.embedded_cap_step`), over every ordered field, with `γ_h` the weight of the duration 1
and for every weight that is 1 at no wait; at a terminal state the value is 1 in the goal and 0
outside it. For the paper's object `paperGAC`, restricted to the Round domain, the equation holds
with `γ_h = χ_h(1)`, one pair of rate and factor for all humans (`paperGAC_onRound_step`), and for
`0 < χ_h(1) < 1` it has the form of Proposition 1 with `f = id` and `F = γ_h · id`
(`paperGAC_onRound_gacFormWith`, `paperGAC_onRound_gacForm`). No form is selected. Open: the rank
from the paper's acyclicity, the agreement with `paperC`, and the levels I, P and L.

**Wave 12, S3BB round 1 (24 December 2026): task 3.2 (b), lemmas for the weighted trajectory
count.** The count itself is not defined yet. `SafeAgents/Power/TrajCountSeq.lean`: with boundary
values 0 the capability of a waypoint sequence is, by its first leg, the expectation under the
kernel to the next waypoint (`EventGameForm.seqCap_cons_zero`), and a product at a one-state cell
(`EventGameForm.seqCap_cons_point`). `SafeAgents/Power/TrajCountPaths.lean`: for a listed kernel
that lowers the rank the solution of `V = 1 + K V` is the sum of the path weights
(`linSolve_one_eq_sum_pathWeight`); `listsUpTo` and `pathWeight` are devices of that proof. Open:
the count kernel, the count with its recursion, the agreement theorem, its special case on trees,
and the statement of which axioms the count satisfies.

**Wave 12, S3BC round 1 (24 December 2026): task 3.2, the Bellman equation of level L for `ρ = 1`,
and part (a).** `SafeAgents/Power/LPBellman.lean` proves on the Round domain, for the positive sum
`W(s) = E ∑_u γ^u c(s_u)` over every ordered commutative semiring, `W(s) = c(s) + γ E W(s′)`, with
the second term absent at terminal states (`RoundModel.lpBellman_restLaw`). The paper's recursion
(7) is a corollary over `ℝ` for the third forms of Propositions 5 and 6 with scale factors `lamT`
and `lamL`, under `ρ · lamT = 1` and `κ · lamL = 1` (`RoundModel.lpBellman_paper_form`,
`RoundModel.lpBellman_paper_signed`); this covers the paper's scale and the rescaled one (ruling
70). `Trial/Power/IPPointwise.lean` states the count-level individual power with a natural exponent
(`listPowSum`, `RoundGACObject.powerCount`, for review) and proves its laws and those of its scaled
logarithm. The note is `notes/phase-b-ip-lp.md`. Open: that `W` is the solution `linSolve` of the
linear core, the general layer, the instance for `paperT` and `paperL`, the candidates of ruling 71,
and individual power for any goal set.

**Wave 12, S3BD round 1 (24 December 2026): task 3.3, relabelling of signatures, forms and state
policies.** `SafeAgents/Power/RelabelLinear.lean` proves that the solution of the linear core, the
law of one move, every linear metric of the core and GAC are carried along maps of event types,
actions and states that carry the laws up to denotation; the maps need not be bijections
(`linSolve_map`, `EventGameForm.moveLaw_toFinsupp_map`, `linValue_map`, `gac_map`).
`Trial/Power/Relabel.lean` states relabelling as a relation along bijections (ruling 107):
`GameSig.Relabelling`, `EventGameForm.RelabelledAlong`, `StatePolicy.RelabelledAlong`, for review;
the relations are closed under identity, inverse and composition, and linear metrics and GAC are
invariant. Choices for review: the weighted lists agree entry by entry, not only in what they
denote; the rank is carried; menus are carried as lists in their order; the laws of the waits are
kept; the information states are renamed by a bijection of their own. Open: goal labels, records and
world models, sequence goals, the capability read from the record, and the metrics above GAC.

**Wave 12, S3BE round 1 (24 December 2026): task 3.6 (decision 13), comparison lemmas.**
`SafeAgents/Power/PolicyModelCompare.lean`: a mean over least points is at most every mean of a
larger function (`FinDist.expect_le_of_least`); two staged recursions on one form whose stages carry
three relations forward have related values, also with different types of values
(`EventGameForm.Staged.value_rel`); the case of the order is a comparison principle
(`EventGameForm.Staged.value_le_value`). Open: the definitions of policy model, decision rule and
tie rule, the uniqueness of the joint backward induction, the candidate theorem and the
counterexample for the actual policy on those definitions. The candidate theorem is expected to hold
[by hand] in the form in which power is evaluated under policy models that read the capability
components only.

**Wave 12, S3TG round 1 (24 December 2026): step (g), G3 on models with durations.**
`Trial/Power/CountSM.lean` states G3 on SemiMarkov models in which the round from a state takes a
fixed time (`SemiMarkovModel.ofDur`), in the reading on realised data, on 𝒟₃ (`durDagDomain`) and on
its part with terminal waits 1 (`durDagDomainT`). `CountSMFirst.lean` proves on either domain: the
compatibility with G1, the shape `c(d) + δ(d) Σ q^ζ' V` with `δ > 0` monotone or antitone, and the
split of a wait give N2 with some `a, ζ > 0` at unit waits and the functions of D-t
(`firstTheoremCountSMT`, `firstTheoremCountSM`); for `a = 1` the first function is `d` if it is
monotone. The tools are in the library (`CountSMChain.lean`). Open in Lean: that the exponent `ζ'`
of the shape is the `ζ` of N2, D-t and the per-state count as counts on models, and G4. For the
user: the wait of a terminal state (which of the two domains is meant), the split read on realised
data and not as a relation between models (ruling 107), and the shape as a premise.

**Wave 12, S3BA round 2 (24 December 2026): task 3.1, point (a) and the agreement with `paperC`.**
`Trial/Power/Embedding.lean` states the EMPO paper's condition on the data alone, without a rank:
`RoundForm.Next`, `RoundForm.Acyclic`, `RoundForm.PaperLaws`, for review. On a finite state space
a form with these laws has a rank with which it obeys the laws of the Round domain
(`RoundForm.PaperLaws.exists_rank`), and conversely. The capability does not read the rank
(`RoundModel.embedded_cap_rank`, `SafeAgents/Power/EmbeddingRank.lean`), since equation (1) has one
solution. No second structure without a rank is added; acyclicity is asked of all transitions under
the menus, not only of those a policy charges. `paperGAC` restricted to the Round domain is `paperC`
with `γ_h = χ_h(1)` (`paperGAC_onRound_eq_paperC`). Open: the levels I, P and L (proved in rounds 3
and 4).

**Wave 12, S3TD round 1 (24 December 2026): (I6n) against (I2a), repaired forms proved.** Under
rulings 108 and 112, (M7) of `notes/tick-domain.md` is proved on the Tick and the SemiMarkov domain
in two forms: with the three profiles with an entry 0 that its argument reads also assumed realised
(`findingI6nI2aSMZero`, `findingI6nI2aTickZero`), and for every capability of the power form, with
no profile assumed (`findingI6nI2aSMPow`, `findingI6nI2aTickPow`). (I1a) and the scaled profiles are
not needed. The original claims `FindingI6nI2aSM` and `FindingI6nI2aTick` stay open in the trial;
they are false as stated [by hand] only, by a capability cut down to the few profiles that they
assume. `FindingP5aExpSM` and `FindingP5aExpWC` are open. For the user: the four new claims, which
stand in the library with their proofs.

**Wave 12, S3TB round 1 (24 December 2026): `FindingI6aPowerWCCDtEndMono` proved.** The claim moved
unchanged to `SafeAgents/Power/Axioms/I6aMonoClaim.lean`, and `Trial/Power/I6Verdicts.lean` is
deleted. (I6a) on states does not ask for a wait, so the scaled profile is realised afresh in a
gadget with a side branch. On the Tick domain the level C read at the end of the event, the sum form
with `f` strictly increasing and (I6a) force a power (`I6aMono.power_of_levelC`); (CD-t), Q1 for
lotteries and `ScaledRealised` are not needed. That some objects meet the hypotheses, here and for
`FindingI6aPowerWCMono` and `FindingI6aPowerWCCDtrEndMono`, was open in this round and is proved in
round 2 (25 December 2026, below). For the user: `AxiomI6aTick` compares any two states of a
situation with proportional capabilities, also where neither is a wait before the other.

**Wave 12, S3TK round 2 (24 December 2026): Q2 for shifts proved.** `invariantGeneratorShift_holds`
(`SafeAgents/Axiomatics/ClassicalProofsShift.lean`) proves the named hypothesis
`InvariantGeneratorShift`, whose statement is unchanged; the continuity of `f` is not used. So Q2 in
this form and Q3 are theorems, Q1 is not, and neither is the trial's `InvariantGeneratorScale`
(proved in round 3). The statements keep Q2 and Q3 as named arguments. The corollaries without Q3
are the five of round 1; none without Q2 is written (five in round 3), though the first theorems of
the level L take it. For the user: whether a variant of Q2 without the continuity should stand
beside it, and whether both forms of the theorems are kept (default: yes).

**Wave 12, S3TI, a doubt about `FirstTheoremIPZRel` (24 December 2026).** The statement stays open
and is no longer expected to hold without a change [by hand]: `coverageDomain` asks nothing of the
record's own policies, so capabilities outside `[0, 1]` seem possible. Repairs to consider: ask that
these policies are well formed, as `IsSemiMarkov` does, or draw the conclusion only where the
capabilities lie in `[0, 1]`. Neither is stated in Lean (the first in round 3), and no counter-model
is written. (Settled in round 4: the statement holds emptily.)

**Wave 12, S3TH round 2 (24 December 2026): step (g), G6, the weight of an action.** On the kernel
of one contribution, `AxiomG6ActSplit θ ζ W` (`Trial/Power/CountAct.lean`, for review) splits an
action by volume, a copy being reached with the share of its volume to the power `θ`. A weight that
is not negative meets it exactly if it is `c v^(1 − θζ)` on `(0, 1]` (`actSplit_iff`). At `θ = 1`
(the tie rule of ruling 64) the axiom is (W2) in the volume, and with (W2) in the mass and the
normalisation it forces the kernel `(v p / p₀)^(1 − ζ) q^ζ` (`actKernel_forced`; `weightTheorem_two`
in the library). For the user: `θ = 1` or `θ = 0`, where a human can aim at a copy. Open: models
with weighted actions, random waits with them, weights on humans at the level P, several robots.

**Wave 12, S3TF round 2 (24 December 2026): the repairs of the goal-coupled split side by side.**
`Trial/Power/SMSplitGoalUnit.lean` states the readings once for any split condition and adds
`TimedSit.GoalSplitOfStrict`, in which no goal holds at a new state; six variants of the two claims
(ruling 112) are stated, and none of them, nor the two of round 1, is decided. `SMSplitGoalSit.lean`
builds the split with the record of the humans pulled back (`SMSplitGoal.gsit`) and proves that it
is a strict goal-coupled split. The four variants of the exposure follow from two open claims:
`SMSplitGoal.AimSitWorld`, which is technical (proved in round 3), and
`SMSplitGoal.GoalSplitCoverage`, the weak coverage of that split. For the user: no goal at the new
states, and start states only at the old starts and the midpoints of the waits that are cut.

**Wave 12, S3BG round 1, completed (24 December 2026): the worked example over ℚ.**
`Trial/Examples/PowerRound.lean` is a model of the Round domain with two humans, one robot, three
rounds, chance moves and three goals per human. Proved by the kernel: the capability at all 48
values, read from the library's definition (`cap_val`); `countPower` for `ζ = 1, 2`,
`countAggregate` and `countLongTerm` for small natural exponents, each at all eight states; and the
Bellman equation of the positive sum at the first state (`countLongTerm_bellman_s0`). Open: that the
model has the laws of the Round domain (`model.WF`; proved in round 2). For Checkpoint 3 the example
is at count level only and stays in the trial until its definitions are reviewed.

**Wave 12, S7A round 1, completed (24 December 2026): seven of ten statements of the measurable
layer proved.** `Trial/Measurable/ProofsLaws.lean` adds, under their names and unchanged,
`KernelForm.isProbabilityMeasure_moveLaw`, `KernelForm.stepAt_le_one` and
`KernelForm.pathLaw_isProb`. `Stated.lean` has 3 `sorry` left (proved in round 2):
`measurable_linValue`, `pathLaw_toKernelForm` (E6) and `WaitLaw.laplaceWeight_toMeasure`.

**Wave 12, S4D round 2, in progress (24 December 2026): task 4.4, the swap of two sub-moves.**
`Trial/Models/Reorder.lean` states, as a relation between two models with their policies and weights
(ruling 107), that two adjacent sub-moves of one event are exchanged at a state, neither mover
seeing the other's action (`EventGameForm.IsSwapAt`, for review), and proves that the kernel of the
waypoint chain at that state is the same (`IsSwapAt.nextWaypointAt_eq`). The whole chain, the linear
metrics and the correspondence of profiles are not in this file. No invariance is claimed for
responsibility (ruling 53).

**Wave 12, S3TE round 1 (25 December 2026): (PE1) for persistent goals proved on the Tick and the
SemiMarkov domain.** `parA_pair_ge_of_carrier` (`SafeAgents/Power/Axioms/ParPrimeTick.lean`) and
`parA_pair_ge_of_carrier'` (`ParPrimeSemiMarkov.lean`) are proved with their statements unchanged
and have left `Trial/Parallel/`, where no `sorry` is left. If every play of both components ends
with a waypoint move and the persistent goals lie in the goal sets of a counted human, the
capability of the pair goal at a fresh state with equal times is at least the product of the
capabilities. The hypothesis of wave 11 that component 2's goal is entered from outside only by a
waypoint move (`parSGGoalAtWaypoint`) is not needed: it was used in one case only, where component 1
is in its goal, and there the value inside component 2's event is at most 1 (`ParPrimeDraws.lean`,
`ParPrimeCap.lean`). For the user: whether that predicate and the two theorems with it
(`parA_pair_ge_of_carrier_of_goalAtWaypoint(')`, `ParPairCap.lean`), now special cases, are kept.

**Wave 12, S3TE round 2 (25 December 2026): the original pair-capability claim where no wait has a
discount above 1.** `ParAGacPairGeOfWaypointEnd` is false (wave 11), by a sub-move whose wait has a
discount above 1. The variant beside it (ruling 112) assumes for both components that the discount
of the wait of every move is at most 1 (`EventGameForm.UnitDiscount`, for review) and is proved,
`parAGacPairGeOfWaypointEndOfUnitDiscount` (`Trial/Parallel/UnitDiscount.lean`). It follows from the
library theorem `parA_gac_pair_ge_of_waypointEnd_of_subUnit`
(`SafeAgents/Power/Axioms/ParUnitCap.lean`), which asks the bound at the sub-moves only; the
capability of a reach goal is monotone in the weights of the moves (`parSG_gac_mono_weight`,
`ParUnitMono.lean`). The counter-model of the original claim is outside the new domain at rate 1
(`not_unitDiscount_parOriginalCapCounter`). For the user: whether the domain is meant for one
discount (`UnitDiscount`, used here) or for the standard discount at every rate
(`EventGameForm.UnitDiscountAll`); and whether the theorem of `ParRelationsCap.lean` (no waits on
sub-moves, goals entered at waypoints), now a special case [by hand], is kept.

**Wave 12, S3TK round 3 (25 December 2026): Q2 for factors proved; only Q1 is left.**
`invariantGeneratorScale_holds` (`SafeAgents/Axiomatics/ClassicalProofsScale.lean`) proves the
trial's `InvariantGeneratorScale`, its statement unchanged and written out; the continuity of `f` is
not used. So Q1 (`QuasiArithRepSeq` for lists, `QuasiArithRepLottery` for lotteries) is the only one
of the representation results without a proof in the library. The statements keep their named
arguments (rule 8a). `SafeAgents/Power/Axioms/UncondQ2.lean` restates five theorems of the level L
without Q2; `firstL_generator_uncond` has no named hypothesis left, the other four keep Q1 for
lotteries. `¬ FirstTheoremIP` needs Q1 only: `not_firstTheoremIP'` still has Q2 as an argument,
which the new theorem supplies; no corollary without the argument is written. For the user: whether
the definition `InvariantGeneratorScale` moves from the trial to the library, now that it is a
theorem.

**Wave 12, S3TI round 3 (25 December 2026): a repair of `FirstTheoremIPZRel`, stated only.**
`coverageRecDomain` (`Trial/Power/Axioms/FirstIPVerdictZRec.lean`, for review) adds the laws of the
modeller's record (`HumanModel.WF`) to `coverageDomain`, and `FirstTheoremIPZRelRec` is the
statement of `FirstTheoremIPZRel` on it (ruling 112). Both statements are open (proved in round 4,
but they hold emptily). The doubt about the original is not tested in Lean: no member of
`coverageDomain` with a capability outside `[0, 1]` is built. For the user: `HumanModel.WF` asks
more than well-formed policies, namely that the relevant humans are believed players and are listed
once. Not checked: that the race product of two members of the new domain is in it.

**Wave 12, S3TF round 3 (25 December 2026): the repairs of the goal-coupled split follow from one
open claim.** `Trial/Power/SMSplitGoalCover.lean` proves the technical claim
`SMSplitGoal.AimSitWorld` (`SMSplitGoal.aimSitWorld`) and, for every class of situations and every
split condition, that the exposure gives the path claim (`SplitExposureBy.instPathStepEnd`); round 2
had the converse. So the two repairs of round 1 and the six variants of round 2 all follow from
`SMSplitGoal.GoalSplitCoverage`, the weak coverage of the strict goal-coupled split (`…_of_cover`).
That claim is open in Lean and holds [by hand], so none of the eight is decided (all are proved in
round 4).

**Wave 12, S3TH round 3 (25 December 2026): step (g), G6, volumes of actions on a model of one
state.** `actCount θ ζ p₀` (`Trial/Power/CountActModel.lean`, for review) is the count at a state
whose actions have volumes and whose goals, an action and then a state, have discounted aim
probabilities (`ActModel`). Splitting an action into two copies, each aimed at with the share of its
volume to the power `θ`, leaves it unchanged for every `θ`, for positive volumes and positive aim
probabilities of the action that is split (`actCount_splitAct`). `θ = 1`, the tie rule of ruling 64,
and `θ = 0`, where a human can aim at a copy, stand side by side (ruling 112); none is chosen. With
several robots the aim probability is the mean over their mixed actions (`jointAim`, for review) and
lies in `[0, 1]` (`jointAim_mem`); the count does not take it yet.

**Wave 12, S3TH round 4 (25 December 2026): the same on trees.** `actTreeCount θ`
(`Trial/Power/CountActTree.lean`, for review) is the count on trees of any depth whose actions have
volumes (`ActTreeN`). A split of the first action of the root leaves it unchanged, again for
positive aim probabilities (`actTreeCount_split`). A state with one action of volume 1 whose
successors all have the mass `p₀ ≠ 0` has the count of the rule N2 on its pairs of an aim
probability and a count (`actTreeCount_unit`). Open: the split of any action at any depth and the
link to the models of the library (both done in round 5, below), aim probabilities 0, random waits,
several robots in the count.

**Wave 12, S3BB round 2 (25 December 2026): task 3.2 (b), the weighted trajectory count on finite
models.** `HumanModel.trajCount` (`Trial/Power/TrajCount.lean`, for review) is defined by its count
kernel, which reads the record under Assumption T (ruling 19), and satisfies `V = 1 + K_h V`
(`HumanModel.trajCount_eq`). The agreement theorem is proved for natural exponents `ζ ≥ 1` over
every linearly ordered field: with boundary values 0 the count is the integral, over the finest
trajectory goal set, of the contributions `μ (C/μ)^ζ` of its goals
(`HumanModel.trajCount_hasIntegral`, `TrajCountAgree.lean`; with volume 1,
`HumanModel.trajCount_hasIntegral_unweighted`). It asks the rank law and policies on the menus, and
that the aims of the record are the states. Note: `notes/phase-b-trajectory-count.md`. Open: real
exponents, the case of all trajectories of a tree, the link to the counts of step (g), and which of
the paper's axioms the count satisfies. For the user: the contribution of a step as a parameter of
the count; and that aims are states, so that the count is no `CountObject` of step (g).

**Wave 12, S3BH round 1 (25 December 2026): a candidate metric on a hierarchy of models, trial
definitions.** `Trial/Power/Compound.lean` renders the public note "A candidate power metric for a
hierarchy of models" (21 December 2026) up to its count; nothing is adopted (ruling 109). `WayModel`
is what the count reads of one model, `Hierarchy` a tree of models with entry and exit laws, and
`Hierarchy.count` the count on the chains of current states. Proved, if hand-overs and moves lower a
rank: the count is the unique solution of its equations and meets the note's equation
(`Hierarchy.count_handover`, `CompoundRec.lean`). A hierarchy of one model has the count of that
model, and with the reading `RoundModel.wayModel` of a Round model it is the weighted count N2-w
(`RoundModel.single_count_eq_n2Weight`, `CompoundSingle.lean`). For `ζ > 1`, among the splits of a
waypoint's volume into positive parts that add up to it, a hand-over changes nothing exactly for the
split in proportion to its probabilities (`handoverNeutral_iff`, `CompoundSplit.lean`); this is a
statement about the term of a waypoint and is not derived from an axiom on counts. No hierarchy of
two or more models is built in Lean, so the rank laws are shown to be met for one model only. For
the user, readings without a ruling: the durations are in the model and the discount is a parameter
of the metric; the state in which a move lands is part of the waypoint; a hand-over is a step of the
linear system with the constant 0; the rank of the hierarchy is a datum. Open: the levels above the
count, the note's axioms (H1) to (H4) and (GR) with their verdicts, a rank derived from the ranks of
the models. Note: `notes/hierarchy-metric.md`.

**Wave 12, S3BA round 3 (25 December 2026): task 3.1, the levels I and P.**
`SafeAgents/Power/EmbeddingIP.lean` proves per form that an object of the general layer has the same
form on the Round domain: the sum form of individual power (`IPObject.onRound_sumForm`), the form of
the EMPO paper's equation (2) (`IPObject.onRound_paperForm`), and the aggregate over the counted
humans (`PPObject.onRound_outerSum`). The library's candidates are instances: `smLdSumIP_onRound`,
and for the level P the log-sum (`smWLogSumPP_onRound`, with `κ = 1` the paper's equation (3)) and
the log-mean (`smLogMeanPP_onRound`) side by side (ruling 111). No form is selected (ruling 109).
The general layer names no individual power with an exponent `ζ ≠ 1`, so equation (2) is covered as
a form only. Open: the level L at `ρ = 1`. Not checked: point (b) of the task for the image of a
product model, and the continuation values of the sum of the level L. (All three proved in round 4.)

**Wave 12, S3BC round 2 (25 December 2026): task 3.2, individual power of any goal set, and the
long-term sum in the linear core.** On the Round domain the positive sum of the level L is the
solution of the linear core (`RoundModel.lpBellman_eq_linSolve`,
`SafeAgents/Power/LPBellmanLin.lean`), and equation (7) of the EMPO paper holds for the paper's own
objects at `ρ = 1` (`paperLP_bellman`, `Trial/Power/LPBellman.lean`; the file also names the sum,
`RoundModel.longCost`, and the robot's action cost, `RoundModel.actionCost`). For a goal set with
volumes the count of individual power is the integral of the contributions `μ (C/μ)^z` of its goals,
a relation that reads the capability at one state only (`GoalSet.IsPowerCount`,
`Trial/Power/IPPointwiseGen.lean`); for a listed goal set with volume 1 it is the paper's sum. Over
ℝ individual power is the scaled logarithm of a positive count (`GoalSet.IsIndividualPower`,
`IPPointwiseLog.lean`). For a general `ρ` there is only a definition, for natural `ρ`
(`RoundModel.longCostPow`; ruling 41). The definitions are for review. For the user: these
contributions as the reading of equation (2) for goals with volumes; no value where the count is 0.
Open: volumes with a real exponent, the sum of the level L on the general layer, the candidate
decision rules of ruling 71. Note: `notes/phase-b-ip-lp.md`.

**Wave 12, S3BG round 2 (25 December 2026): the worked example has the laws of its domain; the
paper's quantities without logarithms.** `PowerRound.model_wf` (`Trial/Examples/PowerRoundWF.lean`)
proves the laws of the Round domain for the model of `PowerRound.lean`, and `PowerRound.game_wf`
those of its image. For `ζ = ξ = η = 1`, `Trial/Examples/PowerRoundPaper.lean` proves by the kernel
the EMPO paper's equation (7) without logarithms at all eight states (`paper_eq7`) and, at the first
state, the robot's action values (`countAction_s0`) and the power-law policy of equation (5) with
`β_r = 1` (`powerLawWeight_s0`). Two limits: the paper asks `ζ > 1`, so these results at `ζ = 1` lie
outside its range; and while the humans follow their joint law the robot's action changes the law of
the next state at no state of this model, so its two actions have the same value and the policy is
the even mixture. A round with `ζ = 2` follows. For Checkpoint 3 the review of the definitions, now
with `PowerCount.countAction` and `PowerCount.powerLawWeight`, and the move to `Examples/` remain.

**Wave 12, S3BG round 3 (25 December 2026): the worked example with a robot policy that solves
equation (5).** `PowerPolicy.model` (`Trial/Examples/PowerPolicyModel.lean`) is the model of
`PowerRound.lean` with another transition kernel, in which the robot's action changes the law of the
next state, at `ζ = 2`, `ξ = η = ρ = β_r = 1` and discounts 1/2, all in the paper's range. Proved in
`Trial/Examples/PowerPolicy.lean`, by the kernel over ℚ: at every state that is not terminal the
policy `πr` gives each action its power-law weight (5), with `L` and the capabilities taken under
`πr` itself (`policy_solves`); the action values, the 48 capabilities, the levels I, P and L at all
eight states, and equation (7) (`bellman_eq7`). Both examples lie in the Round domain
(`model_inRoundDomain`, `PowerRound.model_inRoundDomain`), from `model.WF` alone. By hand only: the
backward recursion has no other solution. Not covered: the level T for one trajectory, the
trajectory count, `ρ ≠ 1`, `β_r ≠ 1` and the logarithmic quantities. For the user: the parameters,
chosen without a ruling, and the review of the count-level definitions.

**Wave 12, S3TB round 2 (25 December 2026): the monotone findings on (I6a) are not empty; the same
finding on the SemiMarkov domain from the level C alone.** The hypotheses of
`FindingI6aPowerWCMono`, `FindingI6aPowerWCCDtEndMono` and `FindingI6aPowerWCCDtrEndMono` on the
objects and functions are met together (`I6aMono.exists_tick_hypotheses`), and so are those of
`FindingI6aPowerSMMono`, `FindingI6aPowerSMCDtEndMono` and `FindingI6aPowerSMCFtEndMono`
(`I6aMono.exists_sm_hypotheses`; `SafeAgents/Power/Axioms/I6aMonoWitness.lean`): by `levelCEndGAC 1`
with the sum of `α C^n` over the goals, for every `α > 0` and natural `n ≥ 1`. So the conclusion
`f x = α x^ζ` fixes neither `α` nor `ζ`. On the timed part of the SemiMarkov domain, as on the Tick
domain in round 1, the level C read at the end of the event, the sum form with `f` strictly
increasing and (I6a) force a power (`I6aMonoSM.power_of_levelC`, `I6aMonoSM.lean`), with no
selection axiom and no named hypothesis. The witness `I6aMono.powSumIP` is a device of the proof,
not a proposed metric. For the user, as in round 1: (I6a) is read on any two states of a situation
with proportional capabilities; under a reading that asks for a wait between them these proofs do
not apply.

**Wave 12, S7A round 2 (25 December 2026): all ten statements of the measurable layer proved.** The
last three are proved under their names, with the statements unchanged:
`KernelForm.measurable_linValue` (`Trial/Measurable/ProofsValue.lean`; the measurability of the
policy and the two bounds are not used, `KernelForm.measurable_linValue_of_rank` is without them),
`EventGameForm.pathLaw_toKernelForm`, E6 (`ProofsPath.lean`), and `WaitLaw.laplaceWeight_toMeasure`
(`ProofsLaplace.lean`). `Stated.lean` holds only the definitions of the finite family of laws as
measures and has no `sorry`. For the user: a new name for that file, and whether the unused
hypotheses leave the first statement.

**Wave 12, S4A, completed (25 December 2026): `roundTrip_renaming` under its final name.** The
theorem is `roundTrip_renaming` in `Trial/Resp/EmbedRoundTrip.lean`; the copy with `sorry` has left
`Trial/Resp/Embed.lean`, and `Trial/Resp/Examples.lean` uses the theorem. No `sorry` is left in
`Trial/Resp/`. Open in task 4.1: that the unfolding keeps likelihoods and the probabilities of
reaching a node.

**Wave 12, S4D round 2, completed (25 December 2026): what the swap of two sub-moves covers.** The
relation `EventGameForm.IsSwapAt` is between two models on the same states, each with its own middle
states; the first of the two sub-moves is hidden and leads to one middle state for each action; of
the weights only the product must agree; the correspondence of the policies is a hypothesis. Open in
task 4.4: that hypothesis derived from the two profiles, any number of hidden sub-moves in any
order, the whole chain, and the linear metrics.

**Wave 12, S3TK round 4 (25 December 2026): Q1 proved; every named hypothesis is a theorem.**
`quasiArithRepLottery_holds` (`SafeAgents/Axiomatics/ClassicalProofsLottery.lean`) proves Q1 for
lotteries: each lottery on an interval `[a, b]` is calibrated against the mixtures of its two ends,
and the scales of two intervals agree. `quasiArithRepSeq_holds` (`ClassicalProofsSeq.lean`, with
`ClassicalProofsSeqCount.lean`, `ClassicalProofsSeqStep.lean` and `ClassicalProofsSeqLimit.lean`)
proves Q1 for sequences, Debreu's additive representation for one interval and at least three
coordinates, by an elementary argument: a third coordinate makes steps of different coordinates
comparable, small steps are counted, and the counts, divided by that of a fixed interval, converge
along an ultrafilter to an additive length, as in the construction of Haar measure. Both use
`exists_outer_of_le_iff` (`ClassicalProofsOuter.lean`). The definition `InvariantGeneratorScale`
moved from the trial to the library, beside its proof, statement unchanged. By rule 8a the
statements keep Q1, Q2 and Q3 as arguments; `SafeAgents/Power/Axioms/UncondQ1.lean` has the main
theorem of each level without any of them: `firstTheoremGAC_uncond` and
`smFirstTheoremGACEnd_uncond` (C), `firstTheoremIPRound_uncond` (I), `smFirstTheoremPSum_uncond`
(P), `smFirstTheoremTEv_uncond` (T) and `smFirstTheoremLEv_uncond` (L). `FirstTheoremIP` is false
without a hypothesis (`not_firstTheoremIP_uncond`, trial). For the user: whether the arguments are
now removed everywhere, a mechanical change.

**Wave 12, S5A round 1 (25 December 2026): exact beliefs, tasks 5.1 and 5.2.** The seven statements
that `Trial/Mind/Belief.lean` had left open, and the three that rested on them, are proved with the
statements unchanged. The filter theorem: the filter from the start state is the fibre of the
occupation measure at the readings (`fwd_eq_fibre`, `BeliefOcc.lean`) and the mass of the complete
histories that show the readings (`fwd_eq_viewMass`, `BeliefPath.lean`, with `occ_eq_pathLaw`). A
Bayes filter is the belief given the memory (`Filter.exact`), so the normalised filter is the
posterior given the readings (`Filter.history_exact`, `BeliefExact.lean`); only the rank law and a
policy on the menus are used, and the memory need not tick. Where the sensor shows the AI player its
own play, its own policy factors out of the filter (`fwd_factor`), so the posterior does not depend
on it (`posterior_update`, `BeliefFactor.lean`). With the view as the memory the AI player has
perfect recall (`perfectRecall_of_recordsView`, `BeliefRecall.lean`). New for task 5.1
(`BeliefMarkov.lean`, `memAfter` and `pathLawHist` for review): two pasts with the same end and the
same memory leave the same law of the later moves (`pathLawHist_eq_of_memAfter_eq`), over any
semiring of weights. No `sorry` is left in the files of task 2.5. For the user: the review of the
definitions of `Belief.lean` before a move to the library, and whether convention L9 is now
fixed.

**Wave 12, S5B round 1 (25 December 2026): assistance games, task 5.3.** Both statements that
`Trial/CIRL/Belief.lean` had left open are proved, unchanged. `beliefValue_eq_mean`
(`BeliefMean.lean`): if the filter follows the tilted rule, the value of the belief form is the mean
of the values of the labels over the normalised memory, for non-negative data. `cirlStep_exact`
(`BeliefPost.lean`): under the posterior rule every memory is a posterior of the label given the
memory. In the second statement the AI player's movers do not read the memory, so it does not cover
the game; `cirlStep_exact_rule` does, for every rule of the AI player on its memory (`cirlPolicy`),
and `cirlStep_exact_of` for every policy with `PlaysLabel` (both definitions for review). The
example of task 5.3 is the kitchen, for every number of rounds and every rule on beliefs
(`reduction_all`, `reduction_rounds`, `posterior_rounds`, `KitchenBelief.lean`), so a model meets
the hypotheses. Question AG3 is untouched: the value is carried by the tilted belief, exactness
holds for the posterior. Memories are compared as lists: two lists of one measure are two memories.
For the user: whether the plan cites `cirlStep_exact_rule` for the game. Not begun: the best value
over rules on histories against a backward induction on (state, tilted belief).

**Wave 12, S4B round 1 (25 December 2026): steerability by behaviour cells, 11 of the 14 open
statements proved.** All as stated, none disproved (`Trial/Steer/StrategicProps.lean`, with the list
lemmas in `StrategicLists.lean`): Proposition 2(a) over ℝ, 2(b) (S_r falls in ζ′) with the bounds
(8), equation (16), Propositions 7(c) and 9(a); `prop9a_setting` no longer rests on an open
statement. Not needed: `1 ≤ θ` in `prop2b_count` (`prevCount_mul_le_pow`). Open in `Strategic.lean`:
`prop8a_prod`, `prop7b_transfer`, `prop7b_two`. For the user: `freeRobot K k` never satisfies
`StratSetting.WF`, since no cell holds at an outcome `ω ≥ k` [by hand], so `prop7b_prod` and
`prop8a_prod` do not apply to it; the proposal is Proposition 8(a) for non-empty strategies,
non-negative weights and a positive attainment sum [by hand].

**Wave 12, S4C round 1 (25 December 2026): steerability over prevention goals, 10 of the 14 open
statements proved.** All as stated: Proposition 3(a) to (e) on the layered model at count level
and over ℝ, so R_e bounds the steerability from below as the note says (`prop3d_real`); R_0 is the
number of goals (`prevRec_zero_eq_card`); the exact capability satisfies the note's recursions (11)
and (12) where the successor does not depend on the robot's action or that action is a function of
the state (`capExact_eq_capNote`, `capExactGreedy_eq_capGreedy`; question C11). Not needed: `q > 0`
in `prop3b`, and the restriction on the exponent in `N̂_e ≤ R_e` for integer exponents
(`goalSum_le_prevRec`). The files are `Trial/Steer/SequentialProp3.lean`, `SequentialCount.lean`,
`SequentialReal.lean` and `SequentialExact.lean`. Open in `SequentialOpen.lean`: the agreement with
the image in the core and that the optimum is attained; by hand all four look true.

**Wave 12, S3TD round 2 (25 December 2026): `FindingI6nI2aSM` and `FindingI6nI2aTick` are false.**
`not_FindingI6nI2aSM` and `not_FindingI6nI2aTick` (`Trial/Power/I6nI2aNot.lean`), as expected by
hand in round 1. The claims say that (I6n), the reading of (I6) in which the scaling acts on the
entries below 1 only, conflicts with (I2a); their argument reads the profiles `{1, 1, 0}`, `{1, 0,
0}` and `{1, 0}`, which they do not ask to be realised. In the counter-model
(`SafeAgents/Power/Axioms/I6nI2aThin.lean`, `I6nI2aThinModel.lean`) the capability agrees with
`levelCEndGAC 1` where the profile of the human has the shape `{a, b, …, b}` and is 0 elsewhere, and
the power is the largest capability; it is a device of the proof, not a proposed metric. The two
repairs of round 1 are proved and are not met by it: the three profiles as hypotheses, or a
capability of the power form. So the finding (M7) holds in the repaired forms only. In work: the
claims `FindingP5aExpSM` and `FindingP5aExpWC`.

**Wave 12, S3BD round 2 (25 December 2026): task 3.3, invariance of all levels under relabelling.**
Invariance is stated as one candidate axiom per level on the abstract objects, for review. At each
level above C it follows from the level below and the axiom that names what the level depends on
((I1a), (P1a), (T1a) or (T1-w), (L1a)); at level C from the form of the first theorem (Round) or
from (C1c) (SemiMarkov). So every object that meets these axioms is invariant, on the Round domain
(`roundAxiomRelabel_chain`) and on the timed part of the SemiMarkov domain (`smAxiomRelabel_chain`),
with states, event types, actions, information states and goal labels renamed; on the general layer
the paper's GAC and the library's forms of the levels I to L are, with no law of the models asked
(`paperForms_axiomRelabel`). The count on trees with singleton goals is invariant from (CN1). The
files are `Trial/Power/Relabel*.lean` and `SafeAgents/Power/RelabelSeq.lean`. For the user: the laws
and lists correspond entry by entry and in order, and the rank is carried; the invariance of the
rule family is a property of its own (`RuleFamily.RelabelInvariant`); on the Round domain the humans
are not permuted; on the SemiMarkov domain times are kept, not shifted, and the levels P, T and L
have unit weights.

**Wave 12, S3BE round 2 (25 December 2026): task 3.6, power under a policy model of the AI
players.** The definitions of decision 13 are stated for review in `Trial/Power/PolicyModel*.lean`,
with the note `notes/phase-b-policy-model.md`: a decision rule is a total single-valued map with a
tie rule (EM-6); a policy model may read the capability components and the aggregate; capability is
evaluated under one model for each aim, the aggregate under the model that acts on the path. For ρ =
1 the joint backward induction has exactly one solution (`jointStaged_existsUnique`, question D10).
The candidate theorem is proved: if the models under which capability is evaluated read no metric,
or the capability components only, the rule of least aggregate cost does at least as well at every
state as every other policy model on the path (`bindingGainsNothing`), also with a possible change
to another policy (`bindingGainsNothing_change`). It is false if capability is evaluated under the
policy that acts: on Tree 1 a bound policy has the aggregate cost 1237/950, the rule 47/36
(`not_bindingGainsNothingActual`); likewise with a possible change
(`not_bindingGainsNothingChange`). A commitment is a status that restricts the menus: it gains
nothing if capability is evaluated under the same such models, but it can gain under the adversarial
basis, because it binds the adversary too (`not_commitmentGainsNothingAdversary`). Open: ρ ≠ 1; AI
players that do not observe the state (ruling 65); rules with a memory update; the agreement of the
two forms of the switching basis and with `RoundModel.withSwitch` (settled in the second part and in
round 3, the values excepted); that uniqueness fails for a set-valued rule is [by hand].

**Wave 12, S3BB round 3 (25 December 2026): task 3.2 (b), real exponents, trees and `2^(I_h) =
V_h`.** The agreement theorem of round 2 holds over ℝ for every real `ζ > 0`
(`HumanModel.trajCount_isPowerCountReal`, `Trial/Power/TrajCountReal.lean`). The special case of the
plan is proved as a statement on the state goals `{s}`: where the waypoints form a tree from the
start, all volumes on it are 1 and Assumption T holds below the start, the integral of `C({s})^ζ`
over the state goals is the count (`HumanModel.trajCount_tree`, `…_real`). For a scale factor that
is not 0 the individual power read from the goal set exists and gives `2^(I_h) = V_h`, on such a
tree for the state goals and on every finite model for the trajectory goals
(`HumanModel.two_rpow_individualPower_tree`, `…_trajectory`, `Trial/Power/TrajCountPower.lean`).
Limits: the closed policy is asked to be a policy for the aim of every state, not only for those of
positive importance; no model that meets all the tree hypotheses together is checked in Lean. Open:
the link to `n2Count` and `n2WeightCount` of the Round domain, and with it which of the paper's
axioms the count satisfies.

**Wave 12, S3TG round 2 (25 December 2026): step (g), G3 on models with durations is complete.**
Under the premises of round 1 (the compatibility with G1, the shape with `δ > 0` monotone or
antitone, the split of a wait) the exponent of the shape is the `ζ` of N2, and the count is D-t on
every model with durations and terminal waits 1 (`firstTheoremCountSMFull`,
`Trial/Power/CountSMUnique.lean`; for `a = 1` the count with `c(d) = d` and `δ = 1`, if `c` is
monotone). The premises can be met: for `a ≠ 1` D-t meets them, REC with the wait and (R0) on 𝒟₃
(`dtCount_axioms`, `CountSMReadings.lean`). The per-state count meets the compatibility and the
shape and fails the split of a wait and (R0) for all `a`, `ζ` (`not_perStateCount_split`,
`not_perStateCount_zero`). The premises that carry weight are the shape and the monotony of `δ`. The
counts are definitions for review (`CountSMCounts.lean`). Open in step (g): G4, and G5 and G6 on
models and with several robots.

**Wave 12, S3TF round 4 (25 December 2026): the repairs of the goal-coupled split hold.** The weak
coverage `SMSplitGoal.GoalSplitCoverage` is proved (`SMSplitGoal.goalSplitCoverage`,
`Trial/Power/SMSplitGoalGac.lean`): on the split of the waits a reach goal has at an old state the
capability that it has in the original, and at the midpoint of a cut move the one at the destination
of the move. So all eight repairs of rounds 1 and 2 are theorems without a hypothesis
(`Trial/Power/SMSplitGoalVerdict.lean`): the exposure and the path claim, for unit weights and for
any weights, with goals allowed at the new states (`TimedSit.GoalSplitOf`) or not
(`TimedSit.GoalSplitOfStrict`). The two claims read verbatim stay false. For the user: which of the
two couplings the text uses, and whether unit weights are asked at all; no verdict depends on
either.

**Wave 12, S4A, the correctness of the unfolding (25 December 2026): task 4.1 proved in the
trial.** For a well-formed model and a profile of the closed movers that is a policy, the tree
`treeView` and the closed model have the same probabilities. The closed model resolves ambiguity per
history, as the responsibility library does (question B6): `pathLawH`, `HistRes` and `closedLike`
(`Trial/Resp/UnfoldClosed.lean`), for review; for a resolution per state it is the core's path law
(`closedLike_const`). Proved: the library's likelihood of every outcome set, for every pure profile
and every group, is the probability in the closed model under the corresponding resolution
(`like_treeView`); every resolution of the tree corresponds to one of the model
(`range_like_treeView`), so the library's least and greatest likelihoods over the resolutions are
those of the closed model; and the probability of reaching a node of the tree is that of the
histories which begin with one partial history (`nodeProb_treeView`). The label condition is not
needed for these statements.

**Wave 12, S4D round 3 (25 December 2026): task 4.4, reorderings of hidden sub-moves.** A reordering
is a finite chain of swaps of two adjacent sub-moves, stated as a relation between models in play
(`PlayedForm.IsReordering`, `Trial/Models/ReorderClosure.lean`; ruling 107), for review; it is an
equivalence. Proved: along it the waypoint chain (one composed kernel per event) and the joint law
of the first waypoints are the same, and for models whose events are simultaneous moves of a group
every permutation of the order within the events is a reordering, whatever profile is played, if the
two orders differ at finitely many states (`GroupEvents.isModelReordering`, `ReorderPerm.lean`).
Finding: the plan's "linear metrics" is too wide. A linear metric of the library may pay for a
hidden sub-move, and then the order matters (`PlayedForm.not_LinValueReorderInvariant`,
`ReorderMetrics.lean`). The invariance holds for the linear metrics that read the model at its
waypoints only (`EventGameForm.waypointValue`), and so for GAC (`PlayedForm.IsReordering.gac_eq`)
and for the capability of every goal, waypoint sequences included
(`PlayedForm.IsModelReordering.capability_eq`, `ReorderGoals.lean`). Not covered: chance between two
sub-moves, believed joint policies (one swap covers both since the completed round, below). No
invariance is claimed for responsibility (ruling 53).

**Wave 12, S6A round 2 (25 December 2026): task 6.2, the macro model is exact for policies over its
options.** Task 2.9 had the exactness of the macro model for a linear metric with one option used at
every coarse state (`linValueRepl_macro`). Now a policy over options is allowed: at each coarse
decision an option is chosen or drawn and followed until its exit. Its behaviour is a policy of a
fine form in which the choice of the option is a move and the running option a component of the
state (`EventGameForm.optionForm`, `MacroSpec.behaviour`, `Trial/Levels/HierarchyOptions.lean`), for
review. Proved: at every retained state the coarse model with the inputs computed from the fine
model has the value of this behaviour (`linValueRepl_macro_options`, `HierarchyOptionsExact.lean`),
for every linear metric, under the rank laws of the two forms and the condition that the inputs,
which are means over a cell, agree with the fine data at each retained state (`InputsAgree`). That a
model meets these hypotheses is not checked in Lean. Open: the hypotheses on the example
`BldgExample`; the form in which the option is drawn at the landing, without an extra move (both
settled in the completed round, below); the exact aggregation of the trajectory count and the
one-sided bounds of the same task.

**Wave 12, S3TI round 4 (25 December 2026): the coverage domain is closed under the parallel
product.** `coverageDomain_par` (`SafeAgents/Power/Axioms/FirstIPRelPar.lean`): the parallel product
of two members of `coverageDomain`, with the product record and the product profile, is a member,
for a matching of the movers and event times of both components. It is a step of the proof of
`FirstTheoremIPZRel`, which stays open like its repair `FirstTheoremIPZRelRec` (both settled in the
paragraph on the completed round, below); for the domain of the repair the closure is not stated,
and the laws of the product record need own movers matched with own movers (`HumanModel.par_wf`).

**Wave 12, S3BA round 4 (25 December 2026): task 3.1, the levels T and L; the embedding theorem is
proved at every level.** The start states of the events along a path of the image have the law of
the EMPO paper's trajectories, for every policy of the robot and every joint law of the humans,
correlated ones included (`RoundModel.embedded_path_expect`, `RoundModel.embedded_path_law`,
`SafeAgents/Power/EmbeddingPath.lean`). With the time aggregated per event the library's candidates
have the paper's forms on the Round domain: the level T (`smEvTP_onRound_tpOfSeq`, for `γ ≠ 1`), the
level L for every `ρ`, with equation (4) (`smEvLP_onRound_paper`, for `0 ≤ γ ≠ 1`), and for
`ρ λ_T = 1` and `κ λ_L = 1` equation (7) (`smEvLP_onRound_bellman`, `smEvLP_onRound_signed`,
`EmbeddingLP.lean`). Point (d): over ℝ, for `0 < γ < 1` and with the last state counted for one unit
of time, the time integral is `(1 − γ)/ln(1/γ)` times the form per event (`smEvLP_onRound_integral`,
`EmbeddingOcc.lean`); over an ordered field the same holds for the sum `EventGameForm.occSum`
(`RoundModel.occSum_onRound_expect`, `Trial/Power/EmbeddingOcc.lean`), a definition for review. If
the last state is held for ever, the two forms are not proportional [by hand]. Point (b): one
independent policy per human, of which only that of `h` reads the goal of `h`, gives `PaperSetting`
on the image (`RoundModel.toHumanModel_paperSetting_of_product`, `EmbeddingPaperSetting.lean`).
Open: the converse of point (b); the candidates of the level T read per instant of time, restricted
to the Round domain. Equation (2) with `ζ ≠ 1` is covered as a form only, since the general layer
names no such object. For the user: the terminal value of the time integral, and whether to name an
individual power with an exponent `ζ`. Note: `notes/phase-b-embedding.md`.

**Wave 12, S3BD round 2, second part (25 December 2026): task 3.3 is proved, with the trajectory
count and the Tick domain.** The weighted trajectory count of the general layer is the same on
relabelled models, for every contribution function and every reference mass, and with the discounts
of every invariant rule family (`HumanModel.RelabelledAlong.trajCount_eq`,
`HumanModel.RelabelledAlong.trajCount_rule_eq`, `Trial/Power/RelabelTraj.lean`; from
`EventGameForm.nextWaypointAt_map`, `SafeAgents/Power/RelabelWaypoint.lean`). On the Round domain a
count that obeys (CN1) on acyclic graphs, or (CW1) with masses, is invariant, and so are the
library's formulas for the counts (`RelabelCountW.lean`). On the Tick domain the candidate axioms
`TickAxiomRelabelC` to `TickAxiomRelabelL` hold for every object that satisfies (C1c), (I1a), (P1a),
(T1-w) and (L1a) on the SemiMarkov domain (`tickAxiomRelabel_chain`, `RelabelTick.lean`); the level
L has this way only. Relabelling of world models, records and profiles is an equivalence relation
(`RelabelModelsClosure.lean`), and along given bijections each has exactly one relabelled one
(`RelabelUnique.lean`), so the relation of ruling 107 loses nothing against an operation. The axiom
excludes something: an object that reads the name of a state violates it
(`not_axiomRelabelC_nameReader`, `RelabelReader.lean`). Open, beyond the sentence of the plan: an
abstract count object on the SemiMarkov and Tick domains, and a permutation of the humans on the
Round domain (the general layer renames them).

**Wave 12, S3BE round 2, second part, and round 3 (25 December 2026): task 3.6, the forms of the
switching basis agree.** The switching basis has two forms in Lean: the flag as an index of the
recursion (`switchStaged`) and the flag in the states (`EventGameForm.withSwitchFlag`, for review).
They give the same capability if the models read the capability components only and the change is
independent of the discounting given the move, which is exact for waits of fixed length
(`switchValue_eq_flagForm`, `Trial/Power/PolicyModelFlagForm.lean`); the aggregates are not
compared, and for random waits there is no flagged form. On the Round domain (ruling 74 (c)) the
form of `RoundModel.withSwitch M p` is the flagged form of `M` up to a relabelling of the states, if
the change is drawn once per round, at the landing by chance (`roundStay`,
`RoundModel.withSwitch_toGame`); after any list of moves the state and the flag have the same law on
both (`RoundModel.withSwitch_lawAfter`, `Trial/Power/PolicyModelRoundSwitch.lean`). With a draw at
every move the claim is false (`not_switchAtEveryMoveAgrees`): without humans and for `p = 1/2` the
flag is set after a round with probability 3/4 in place of 1/2. The players of the Round model
observe the flag, those of the flagged form do not. Open: the corollary for the values,
`switchValue` on the form of `M` against the capability on `RoundModel.withSwitch M p` under
`RoundModel.switchPolicy`; a flagged form for random waits.

**Wave 12, S3BI round 1 (25 December 2026): axioms on the robot's decision rule (task 3.2, ruling
71, question B2); findings, not rulings.** A decision rule reads one datum per available action. The
candidate axioms are stated for review, and none is required (`Trial/Power/DecisionAxioms.lean`): an
action enters through its cost only (D1); neither names nor order matter (D2); every action has a
positive probability (D3); Luce's choice axiom (D4); a common factor (D5) or a common summand (D5′)
of the costs changes nothing; a lower cost never gets less (D6); a family in the parameter `β` is
unchanged if the costs are raised to a power and `β` is divided by it (D7). Proved for rules on
costs, if there are at least three actions: (D2), (D3) and (D4) hold exactly for Luce's form
(`luceForm_iff`); with (D5) and (D6) exactly for the power law (`powerForm_iff`), with (D5′) and
(D6) exactly for the exponential rule (`expForm_iff`), with (D5) and (D5′) exactly for the uniform
rule (`uniformForm_iff`; `DecisionForms.lean`, `DecisionFormsCost.lean`). For two actions all four
are false (`DecisionVerdictsTwo.lean`). Read on the laws of `L` at the successors, the same axioms
with (D6) for the cost `E 2^(−κL)` hold exactly for the powers of this cost (`lawForm_iff`,
`DecisionFormsLaw.lean`): for `κ = ηρ` these are the forms (b) and (c) of question B2, for `κ = 1`
the form (a). The forms (b) and (c) stand side by side: if `β` is measured in the unit of `L`, a
change of this unit leaves exactly the form (b) (`policyFormB_family`), if `β` is a number, exactly
the form (c) (`policyFormC_family`). The form (a) can give, for `κ ≠ 1`, the higher probability to
the action with the lower long-term power (`policyFormA_reversal`, `DecisionVerdictsLaw.lean`); for
`κ = 1` the three are one rule (`policyForms_one`). No form is chosen: that is left to society, and
for the examples to the user's focus (rulings 108, 109). Open: an axiom that says which cost of a
law is read, which (D6) presupposes; the rules without (D3); the limit for `β → ∞`. Note:
`notes/phase-b-decision-rules.md`.

**Wave 12, S3BF round 1 (25 December 2026): task 3.7, two results of the EMPO paper in corrected
form.** Corollary 1 is proved for any initial level `x > 0` of individual power (ruling 72): on the
log-sum form of the level P, the paper's, a loss from `x` to 0 is not made up by gains of `k` others
at the level `x` if `k ≤ 2^(ξ x) − 1` (`paperCorollary1`, `Trial/Power/PaperResultsCor1.lean`), and
the same on the log-mean form (`paperCorollary1Mean`). The case `x = 1` is the paper's wording,
`x = 1/ζ` a binary choice on the rescaled scale (`paperCorollary1_one`, `paperCorollary1_binary`).
Under the axioms of the first theorem of the level P on the Round domain the bound is exact, for a
loss from `x` to any lower level `x₀ ≥ 0`: `k ≤ 2^(ξ (x − x₀)) − 1` (`paperCorollary1Sharp`, with Q1
and Q3 as arguments). Of Proposition 7, the optimal size of a menu, the function of the size `t` is
treated, `t (γ b/(b + t − 1))^ζ`, with the factor `γ` of question E8 (`menuSum`,
`SafeAgents/Power/PaperResultsMenu.lean`): for `ζ > 1` and `b > 1` its peak over the reals is
`(b − 1)/(ζ − 1)`, and if this lies between 1 and `N`, an optimal size among `1, …, N` is the peak
rounded down or up (`MenuOptimal.eq_floor_or_ceil`); for `ζ ≤ 1` no menu is too large. Finding: the
reading "the nearest integer" is false (`not_menuNearestInteger`,
`Trial/Power/PaperResultsMenuNearest.lean`: for `ζ = 2` and `b = 49/20` the peak is 1.45, but two
options are better than one). What holds: an optimal size `k` is less than 1/2 below the peak if
`k + 1` is allowed (`MenuOptimal.peak_lt_add_half`, `PaperResultsMenuRound.lean`), so the nearest
integer or the one above it is optimal. Not written: the model of the proposition, a robot that
chooses the menu and a Boltzmann-rational human; that its sum over the goals is this function is [by
hand]. The definitions `LossNotMadeUp`, `LossForm`, `menuSum` and `MenuOptimal` are for review.

**Wave 12, S3TA round 1 (25 December 2026): the level T under the instant reading;
`SMFirstTheoremTStep` holds only because its plays have the duration 0.** The path of P along a play
asks that all admissible splits of waits with unit weights agree, and a split (`TimedSit.SplitOf`)
is tied to the situation by the times, the start states and the law of the start states under the
plain behaviour; the counted humans and their goals are free. Two splits that exchange the record
only (`TimedSit.reSit`) therefore give P two values at every age, and under (C2a), (C3-t), (I2a) and
(P2a) no play of a positive duration has an instant path (`TimedSit.not_instPath_of_pos`,
`SafeAgents/Power/Axioms/SMInstTZero.lean`). So `SMFirstTheoremTStep`, the first theorem on step
plays with the end weight `1/(1 − γ)`, is proved (`smFirstTheoremTStep`; the claim moved to the
library with its proof), but only because under its axioms every step play has the duration 0
(`smStepZero_of_axioms`): it says nothing about plays of a positive duration. Its hypotheses are
those of `SMFirstTheoremTStepEnd`, so the same is true of that theorem, proved in wave 11.
`SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd` stay open. Their plays have the duration 0 as
well (`smInstZero_of_axioms`, `SMInstTEnd.lean`); there all four instant forms say
`T = κ P(end state)` with one `κ > 0` (`smTPInstForms_iff`), and the instant axioms say that T is a
strictly increasing and continuous function of P at the end state (`axiomT1Inst_iff`,
`axiomT2Inst_iff`), the others adding nothing. Not proved: that this function is linear. An instant
reading that says something about plays of a positive duration needs a split that also carries the
counted humans and their goals (ruling 112; `TimedSit.GoalSplitOf`, trial); no axiom of the level T
is stated with it yet.

**Wave 12, S3TI round 4, completed (25 December 2026): Proposition 2 on the general layer: the claim
and its first repair hold emptily, a repair with content is proved.** `FirstTheoremIPZRel` and
`FirstTheoremIPZRelRec` are proved (`firstTheoremIPZRel`, `firstTheoremIPZRelRec`,
`Trial/Power/Axioms/FirstIPVerdictZEmpty.lean`), but only because no individual power meets their
hypotheses together: for the paper's capability the separable form excludes (I7-Zr) and (I7-Sr)
(`FindingIPZRelEmpty`, `FindingIPZRelRecEmpty`). These axioms allow every matching of the movers,
and the product forgets that a mover is own if it is matched with a believed one, so two components
with different capabilities can have the same product. The doubt of 24 December is settled: on
`coverageDomain` every real number is a capability (`coverageDomain_cap_any`), and on
`coverageRecDomain` some capability lies outside `[0, 1]` (`not_coverageRecDomain_cap_mem`,
`FirstIPVerdictZCap.lean`), since a cut clock may state a wrong survival probability. The repair
(ruling 112), for review in `FirstIPVerdictZFaithful.lean`: (I7-Zf) and (I7-Sf) ask additivity only
for components that the product represents faithfully (`ParFaithful`: own movers matched with own
movers, no wait inside an event, a waypoint move at the end of every play); (I6-Dr) asks (I6-D) for
relevant humans only, since for the other movers it contradicts the separable form
(`FindingI6DGenEmpty`, `FirstIPVerdictZWait.lean`); the domain `coverageExactDomain` also asks exact
cut clocks. On it `FirstTheoremIPZFaithful` is proved without a named hypothesis
(`firstTheoremIPZFaithful`, `FirstIPVerdictZMain.lean`); the paper's individual power meets its
hypotheses (`firstTheoremIPZFaithful_nonempty`), and for the separable form each of the two sets of
axioms is equivalent to formula (2) for relevant humans (`paperForm_iff`,
`FirstIPVerdictZSat.lean`). For the user: the three conditions of `ParFaithful`, and the exact
clocks.

**Wave 12, S4A round 2, completed, and task 4.2 begun (25 December 2026): the unfolding against the
core's path law, and the library's theorems on models.** The library's likelihood from a node of the
unfolded tree is the conditional probability of the event in the closed model, given the partial
history of the node, where the node is reached with positive probability (`likeAt_treeView_eq_div`,
`Trial/Resp/UnfoldAt.lean`). Question B6: per history and per state differ. In a model where chance
draws one of two moves into one state, some event has the likelihood 1 under a resolution of the
tree and 1/2 under every resolution per state (`not_PerDrawAttains`, `UnfoldPerState.lean`); on
tree-shaped models the two agree (`range_like_treeView_treeShaped`, `UnfoldCore.lean`), and without
ambiguity the likelihoods are those of the core's path law (`like_treeView_of_no_ambiguity`), of one
profile of all movers (`closeProfile`, `UnfoldProfile.lean`, for review). Task 4.2 applies the
theorems of the responsibility library to unfolded models, each statement naming its measure, and
none is chosen (question C4). Proved, for models in which no label of an opened mover recurs: a
measure with one of four axioms of the library satisfies the statement of the axiom on every
unfolded model (`view_GSM`, `view_BIL`, `view_FIU`, `view_MBF`, `Apply.lean`); a group none of whose
members makes a decision move in a play bears no backward responsibility for it, under each of the
variants 0 to 4 of the responsibility paper (`viewRb_eq_zero_of_no_decision`, `ApplyPlay.lean`); for
the variants 2 and 4 every group has a pure profile under which the plays for which it bears
backward responsibility have probability 0, whatever the others do and however ambiguity is resolved
(`avoidable_quwods`, `avoidable_odquwns`, `ApplySafe.lean`). In work: further theorems of the
library for the same variants.

**Wave 12, S4D round 3, completed (25 December 2026): task 4.4, the swap in its general form.** The
swap of two hidden sub-moves is now the relation `EventGameForm.IsHiddenSwapAt`
(`Trial/Models/ReorderSwap.lean`, for review): the composed landing law of the pair, given the two
actions, and the joint law of the two actions are the same in both orders. So the first sub-move may
land at random, a hidden chance move can be one of the two, and a correlated joint policy is
allowed; `EventGameForm.IsSwapAt` of round 2 is a special case
(`EventGameForm.IsSwapAt.isHiddenSwapAt`). For profiles the correspondence of the policies follows
from the information states (`EventGameForm.IsHiddenSwapAt.lift`, `ReorderClosure.lean`). The
members of a simultaneous event may be players and chance (`GroupEvents`, `ReorderPerm.lean`); any
two orders have the same waypoint chain, the same metrics that read the model at its waypoints only
and the same GAC, without a bound on the number of states at which they differ
(`GroupEvents.waypointChain_eq`, `GroupEvents.waypointValue_eq`, `GroupEvents.gac_eq`). The time box
of the task is used up. Open: a permutation of three or more sub-moves as a chain of swaps in models
that are not of the form `GroupEvents.game`; that the rounds of the library are of this form; an
example with a correlated joint policy; the comparison with GameTheory.

**Wave 12, S6A round 2, completed (25 December 2026): task 6.2, the macro model on an example, on
average, and with the option as a memory.** The hypotheses of the exactness theorem
`linValueRepl_macro_options` hold on `BldgExample`, for a policy over options that changes its
option and draws one, and for a metric that collects inside the stretches: the coarse value at the
start and the value of the induced behaviour, from both positions in the room, are 5/64
(`BldgExample.mixed_exact`, `BldgExample.mixed_value`, `Trial/Levels/HierarchyOptionsEx.lean`);
three sufficient conditions for the inputs to agree are in `HierarchyOptionsCells.lean`. A policy
that forgets the running option and draws anew in every round has the value 7/64
(`BldgExample.anew_value`), so the running option must be a part of the state. Where the fine data
differ within a cell, the coarse value is the mean of the fine values over the weights of the cell,
if every option keeps these weights (`CellsKept`, `linValueRepl_macro_mean`,
`HierarchyOptionsMean.lean`); with discounting this is the case on the same example, where the two
fine values differ (`BldgExample.mixed_disc_mean`, `BldgExample.mixed_disc_value`,
`HierarchyOptionsExMean.lean`). A second reading of the behaviour stands beside the first (ruling
112): the running option is a memory that the landing writes, without an extra move
(`EventGameForm.optionMemory`, `HierarchyOptionsMem.lean`); the draw of an option is then a part of
the landing law and no move of the deciding player, and the exactness theorem holds as well
(`linValueRepl_macro_optionMemory`). For review: `CellsKept`, `EventGameForm.augmentLaw`,
`EventGameForm.optionMemory`, `MacroSpec.followOption`. Open: the exact aggregation of the
trajectory count and the one-sided bounds of the same task.

**Wave 12, S9A round 1, second completion (25 December 2026): Lemma 1 of the aspiration paper.**
`SetSpec.feas_eq_convexHull_pure` is proved, statement unchanged
(`Trial/Aspiration/SetValuedLemma1.lean`): where the pre-event state of a move determines its source
(`SourceDetermined`) and the factors are not negative, the feasibility set of a state is the convex
hull of the values of the pure state policies. Under the same hypotheses it is the set of the values
of the randomised state policies (`SetSpec.feas_eq_values_markov`), so neither the history nor a
memory is needed to reach a feasible value. Both hypotheses are needed: with either dropped, the
equality fails in a small form over ℚ that meets all the others
(`HiddenCoin.feas_ne_convexHull_pure`, `SignedFactor.feas_ne_convexHull_pure`,
`SetValuedCounter.lean`). The repairs of the claim on propagating rules now have a common form
(`RuleRepair.lean`): one rule with aspiration sets as labels keeps every non-empty aspiration of a
self-supporting family of convex sets, from every state, if the sets of the family, the
contributions and the factors do not depend on the source where two states share a draw
(`SharedDrawsAgree`, for review; `exists_rule_of_sharedDrawsAgree`). This covers `SourceDetermined`
and, for the family of the feasibility sets, all contributions and factors that do not read the
source (`sharedDrawsAgree_feasFamily`). No file of `Trial/Aspiration/` has a `sorry`. Open in task
9.2: the aspirations of macro actions under refinement, and the two questions for the user of the
paragraph before.

**Wave 12, S9B round 1, second completion (25 December 2026): the linear form under Bayes, and for
decision rules.** `sophFixed_eq_linear_bayes` is proved, statement unchanged
(`Trial/Mind/InferenceBayes.lean`): if `r` updates by `bayes` with its own action as an input and
its sensor shows it its own play, then from the point mass at the start the sophisticated value of a
fixed procedure is its linear value on the form with a mind. The proof needs neither `Filter.exact`
nor `fwd_factor`: under this rule every memory is the belief given the memory, even though the
procedure reads the memory (`ownInput_bayes_isBeliefAt`). So the two open statements of task 2.7 are
settled, one false with three repairs, one proved, and `InferenceOpen.lean` has no declaration any
more. Extensions, proved: the same for a decision rule that reads its action values on the menu only
(`ReadsMenu`, for review), as a soft rule does; the value that the recursion computes at the start
is then the linear value of the rule's own play (`sophV_eq_linear_bayes`, `InferenceRule.lean`;
ruling 94 (a)), in the two-doors example 676/289 on both sides (`TwoDoors.sophV_soft_eq_linear`);
and both statements for plain `bayes`, if the self-model of `r`, which need not be right, gives a
weight other than 0 to every action that the procedure plays, for a decision rule to every action on
the menu (`sophFixed_eq_linear_bayes_self`, `sophV_eq_linear_bayes_self`, `InferenceSelf.lean`).
Without this condition the equation can fail (`TwoDoors.fixed_bayes_uncovered`: 2 against 1). For
the user: whether `BelievesSuccessors` should read the measure of a memory in place of its list.

**Wave 12, S3TH round 5 (25 December 2026): step (g), G6, the split of any action of a tree, and the
link to the Round models.** In `Trial/Power/CountActLink.lean` the split of one action into two
copies, at any state of a tree, is a relation between trees (`ActTreeSplit θ`, ruling 107, for
review); for positive aim probabilities the count `actTreeCount θ` is unchanged under it
(`actTreeCount_of_split`). The two readings of the split, `θ = 1` and `θ = 0`, cannot be combined:
for `θ ≠ θ'`, `ζ ≠ 0` and `p₀ ≠ 0` some split read with `θ'` changes `actTreeCount θ`
(`actTreeCount_split_cross`). With unit weights the count without weights returns: on the tree of a
Round model below a state, in which each state has one action of volume 1 (`roundActTree`, for
review; the goals of a Round model are sets of states and distinguish no action), the count is the
library's `n2Count a ζ`, for every `θ` (`actTreeCount_roundActTree`). Open: volumes on the actions
of a Round model itself, which need goals of the form "action, then state" that the type
`RoundModel` does not have; SemiMarkov models; aim probabilities 0; several robots in the count. For
the user: which reading of the split is meant, and whether G6 should add such goals to the model
type.

**Wave 12, S3BH round 2 (25 December 2026): the candidate metric in bits, and verdicts on its
axioms (`Trial/Power/Compound*.lean`, note `notes/hierarchy-metric.md`; nothing adopted).** All
levels of the metric are defined on the compound model of a hierarchy. On the count, (H1) as first
worded is false (`not_axiomH1`: 2 before, 3 after), because goals that end between coarse events are
new; with every fine move ending at an exit it holds (`axiomH1Step_compoundCount`). Locality holds
(`axiomH2In_compoundCount`, `axiomH2Out_compoundCount`), and monotone refinement for `ζ ≥ 1`
(`axiomH3_compoundCount`). Generic refinement, for `ζ ≠ 1`, holds exactly for one yardstick of the
finer model, `p₁ = p₀ grFactor^(1/(ζ − 1))` (`axiomGR_iff`). Without recurrence the count of one
model is the sum over all goals (`count_eq_sum_goals`). The public note on this metric was
corrected in nine places the same day. For the user: whether a waypoint records the landing in the finest
model, whether `Q_r` counts the duration of the move, how (H1) is restricted, and whether (GR) is an
axiom or a rule for the yardstick.

**Wave 12, S3TG round 3 (25 December 2026): step (g), G4, events that a human does not observe, and
question B4 for any goals (`Trial/Power/CountInfo*.lean`).** If the recursion (REC) is asked of the
world states, the count is that of the same model with full information, the policy still reading
the information states (`infoCount_eq_of_rec`, `firstTheoremCountInfo`): the form of decision 1
carries over. With the observed states as goals, at unit waits, (C1) on the observed sequences
selects the observed states as waypoints (`obsReadingC1`) and (REC) on the world successors the
paths of world states (`obsReadingRec`); both hold only for `ζ = 1` (`obsReadingExponentOne`,
`seqCount_rec_iff`, `cellCount_c1_iff`), and the first meets the recursion on beliefs
(`RoundModel.beliefCount_rec`). A count that is N2 on trees and meets (REC) is N2 on acyclic graphs,
whatever its goals mean (`countGraphOfTree`), and a choice of events has no effect under one rule
for all choices (`eventCount_eq_of_rec`). Open: observed states with durations. For the user: is
(REC) asked of world states or of beliefs.

**Wave 12, S3TD round 2, second part (25 December 2026): `FindingP5aExpSM` and `FindingP5aExpWC` are
proved.** Both claims and their four restatements at the end of the event are proved
(`Trial/Power/P5aExpClaims.lean`), not emptily. They are not sharp: (P5a) as stated compares
situations with different numbers of counted humans, so only `f x = a e^(r x)` is left
(`findingP5aExpSM_iff`, `findingP5aExpWC_iff`). With (P5a) asked between equally many counted
humans (`AxiomP5aSMEq`, `AxiomP5aTickEq`, for review) the class of the claims is exact
(`findingP5aExpSMEq_iff`, `findingP5aExpWCEq_iff`). For the user: may the second situation of (P5a)
count another number of humans than the first? As stated it may, and this excludes
`P = F(∑_h I_h)`.

**Wave 12, S4A round 3 (25 December 2026): task 4.2, the variants 0 to 4 of the responsibility
library on unfolded models (`Trial/Resp/Apply*.lean`).** The variants inherit ranges, monotonicity
and luck statements, and no backward responsibility without an own decision move
(`viewRb_eq_zero_of_no_decision`); without uncertainty there are no voids for the variants 0 and 3
(`noVoid_clbodm`, `noVoid_odquws`); the forward responsibility of variant 3 is read in the closed
model (`viewRf_odquws_isGreatest_closed`); there is no responsibility along a dominant plan for the
variants 3 and 4 (`noBlame_of_dominant_odquws`, `noBlame_of_dominant_odquwns`).
`CompleteInformationCounts` is false (`not_CompleteInformationCounts`): that the label determines
the history does not give the library's complete information; the stronger
`CompleteInformationAtDraws` does (`label_unique_of_completeInformation`). Every theorem names its
measure; question C4 stays open. Not proved: perfect group recall in the library's sense from
`PerfectGroupRecall`, the reading in the model for the other variants.

**Wave 12, S5D round 1 (25 December 2026): task 5.4, model codes (`Trial/Mind/Code*.lean`).** The
standing hypothesis on codes, as formalised (`RefersBelow` with a well-founded order), holds only if
there is no code (`isEmpty_of_refersBelow`), so a theorem with it would hold emptily. The repair
counts references after at least one move and lets a state hold no code (`RefersAfter`); every step
that reads along a relation has exactly one solution exactly if it is well nested
(`wellNested_iff_existsUnique`). Finitely many beliefs and codes are reachable
(`reachable_beliefs`, `reachable_codes`), and evaluation cut off at depth `n` is exact for codes of
nesting depth at most `n` (`rankRec_eq_of_nestLE`). Kept apart and marked: a fixed-point
construction for codes that contain themselves, unique if the weight on inner values is at most
`q < 1` (`fixedPoint_existsUnique`); without the bound there are self-references with no solution
and with every value a solution (`self_noSolution`, `self_everySolution`). For the user: is
`WellNested (RefersAfter …)` the standing hypothesis (HX-4), and which reading of a self-model is
meant (`self_readings_differ`).

**Wave 12, S3BB round 4 (25 December 2026): task 3.2 (b), the weighted trajectory count on the Round
domain (`Trial/Power/TrajCount*.lean`).** On the Round domain the count is `n2WeightCount`, on any
acyclic graph (`HumanModel.ReadsRound.trajCount_eq_n2WeightCount`). Its power `λ ld V` satisfies
(I2), (I3) and (I4). (I1), (I5a), (I6n) and additivity over products fail, each by a small example
(`not_TrajPowerNeutral`, `not_TrajPowerTransfer`, `not_TrajPowerScale`, `not_TrajPowerProduct`).
Weaker forms hold in their place: only the pairs (volume, capability) matter
(`TrajPowerAt.eq_of_volume`); for `ζ > 1` a transfer to a goal of at least the same density raises
the power (`TrajPowerAt.lt_of_transfer`); (I6) holds where the same attained goals are left out in
both profiles (`TrajPowerAt.lt_of_scale`). For review: `HumanModel.ReadsRound`, `TrajPowerAt`.

**Wave 12, S3BI round 2 (25 December 2026): how a robot that randomises softly weighs an uncertain
loss (note `notes/phase-b-certainty-equivalents.md`; a finding, not a ruling).** Four axioms on
certainty equivalents of laws of `L` hold exactly for `−(1/λ) ld E 2^(−λ L)`, with the mean at
`λ = 0` (`certEquiv_iff`), and a rule that reads laws through one of them is exactly
`π ∝ 2^(β m_λ)` (`certRule_iff`, three actions). The form (a) of the decision rule is `λ = 1`, (b)
and (c) are `λ = ηρ`. Consistency with the metric's recursion, a separate candidate axiom in three
readings, forces `λ = ηρ` (`axiomM5_iff`, `axiomM6_iff`, `certRule_axiomD8_iff`; at `ρ = 1`), and
with (D8) exactly form (b) is left (`policyFormB_iff`). Without (D3) only "least cost, ties
uniform" is added (`powerForm_closed_iff`), the limit `β → ∞` (`tendsto_powerLaw_leastRule`). For
the user: is consistency wanted as an axiom, and in which reading.

**Wave 12, S4B round 2 (25 December 2026): task 4.5 (A), Propositions 8(a) and 7(b).** The last
three open statements of this setting are proved as stated (`prop8a_prod`, `prop7b_transfer`,
`prop7b_two`), and `Trial/Steer/Strategic.lean` has no `sorry` left. Of a product fleet the joint
attainment steerability is the sum of the robots' also under weaker hypotheses
(`prop8a_prod_of_pos`), and there is exactly one extension from one robot to fleets that ignores how
robots are grouped (`prop7b_existsUnique`). The logarithmic form needs a positive attainment sum,
since `log₂ 0 = 0` in Lean. Props. 8(b), 8(c) and the prevention counterparts are not yet stated.

**Wave 12, S4B round 3 (25 December 2026): the fleet aggregate F is characterised
(`Trial/Steer/StrategicFleet*.lean`).** Over all reals, `F = −(1/ξ) log₂ ∑ 2^(−ξ S_r)` up to a
positive factor is characterised by six axioms (`fleetSumForm_iff`, `fleet_iff`), and so is the
mean form (`fleetMeanForm_iff`). Not in Lean: that the six axioms are independent [by hand]; the
case of values at most 0, which is that of the standard `S_r`, where the same axioms do not fix F
[by hand]. For review: the axioms `AxiomSP1a` to `AxiomSP8`, `FleetSumForm`, `FleetMeanForm`.

**Wave 12, S3TC round 1 (25 December 2026): (Z2) and (P8-Z) on the Tick and the SemiMarkov domain
hold only emptily.** (I7-Z) is asked also at products whose second component stops inside its
event; there the capabilities do not multiply, and no individual power meets (I7-Z) with (I5a) or
with formula (2). So `SMZ2`, `SMP8Z`, `TickZ2`, `TickP8Z` (`Trial/Power/Z2Empty.lean`) and their
eight restatements at the end of the event (`Z2EmptyEnd.lean`) are theorems without content. On the
Tick domain the core of the repair is proved: with (I7-Z) only at products that meet the conditions
of (PE2), and `f ≥ 0` on `[0, 1]`, formula (2) follows (`Z2Gadget.logPowTick_of_addsAtPairs`);
additivity of P at such products makes `P = μ I` (`Z2Gadget.linear_of_pAddsAtPairs`). Open: the
repaired axioms and claims as definitions, the disproof without the sign condition, a model of the
repaired hypotheses on the Tick domain, the SemiMarkov versions. For the user: should (I7-Z) and
(P8-Z) be asked only of products along a matching in which both components reach a waypoint before
they end.

**Wave 12, S3BK round 1 (25 December 2026): step (g), events of different kinds within one model
(`Trial/Power/CountKind*.lean`, `notes/phase-a-g-semimarkov.md`, Section 5.4a).** If each kind alone
is counted as in the first characterisation and (REC) holds with one rule per kind, every event of
every kind counts, whoever decides it (`firstTheoremCountKindRule`, `firstTheoremCountKinds`,
converse `kindCount_axioms`). The discounts of the kinds stay free (`kindDiscounts_free`): a
discount per kind is a duration per kind (`kindCount_eq_perStateCount`). A round played in two
sub-rounds keeps its D-t count exactly if no time passes after the first (or `Σ q^ζ = 1` in the
first), given that the aims agree and later states record its outcome (`dtCount_subRounds`,
`dtCount_subRound_iff`). Robots that act
at once are one robot with joint actions (`robotsCount_eq_n2`). Open: a model of robots that act one
after the other; kinds with weights, random waits or partial observation. For review:
`RoundModel.SubRounds`, `AxiomKindPure`, `AxiomRecKind`, `AxiomC1Kind`, `kindCount`.

**Wave 12, S3BE round 4 (25 December 2026): task 3.6, the values of the switching basis on the Round
domain (`Trial/Power/PolicyModelRoundSwitch{Data,Rounds,Values,Evil,Levels,Path}.lean`).** For
`ρ = 1` and policies of the states, the values of the switching basis with a rate per unit of time
are those of the change drawn once per round, on the levels C, I, P and T, for a change to a
reference policy (`RoundModel.switchValue_perTime_paper`) and to the adversary
(`RoundModel.switchValue_perTime_paper_evil`). At the level L the aggregate is `2^(−L)` along the
*planned* path: the change enters through the capabilities only. With the change on the path as well
the value differs, 13/6 against 8/3 in an example (`not_aggregateOnFlaggedModel`,
`not_levelLOnFlaggedModel`). For `ρ = 2` the square of the aggregate is not `2^(−L)`
(`not_aggregateGivesRhoTwo`). For the user: is the change meant to be on the path of L, too. Open: a
recursion for `ρ ≠ 1`; policies on information states.

**Wave 12, S4C round 2 (25 December 2026): task 4.5 (B), steerability in the sequential setting,
complete.** The last statements are proved with their text unchanged, and `SequentialOpen.lean` is
deleted. On the image of the layered model in the core, the optimal prevention capability is
`capExact` (`prevCapOpt_toGame`), the greedy family of the note has the value `capExactGreedy`
(`prevCap_toGame_greedy`), and the product along the worst path agrees (`worstPath_toGame`). The
optimum is attained by policies that read what the overseer can observe (`prevCapOpt_attained`,
question D11), by one family for all prevention goals at once (`autoOpt_attained`). With S4B this
completes the narrow scope of task 4.5: all 28 statements are proved.

**Claims audit of Checkpoint 3, fourth pass (25 December 2026).** The seven notes of Phase B, step (g)
with hidden states and kinds of events, and the note of Checkpoint 3 were compared with Lean: about
825 claims, 53 entries, of them 6 wrong, 11 overstated, 25 with a missing hypothesis; all are
corrected. For decision 1 the note now says that the characterisations take the axioms (CN0) to
(CN6) together, for goals that are single states, and that a kind of event is assumed to count
where no other kind occurs. Still to be audited: `notes/goals.md`.

**Claims audit of Checkpoint 3, fifth pass (25 December 2026).** `notes/goals.md` and
`notes/robot-policy-bases.md`, about 205 claims: 5 wrong, 3 overstated, 5 without a hypothesis,
4 out of date, 2 cosmetic; all corrected. Wrong were: that nothing is built on `AimPolicy`
(`EventGameForm.capability` reads it, and two theorems of the trial use that); that the volume
of a reach goal comes from Ψ; the lower bound `gacMinOver_le_profile` (disproved;
`gacMinOver_le_profile_same` holds); that the readings of C hold trivially for the passive
basis; and what `IsSwitchEvilOf` minimises. Open: `GACObject.IsAdversarialOf` minimises over the
ambiguity agent too, while ruling 69 (b) names the AI players only; default until then: Lean
unchanged, the note says so. With this pass all criteria of Checkpoint 3 are met.

**Wave 12, S3TA round 2 (25 December 2026): the first theorems of the level T under the instant
reading are false.** `not_SMFirstTheoremTInst` and `not_SMFirstTheoremTInstEnd`
(`Trial/Power/SMInstClaims.lean`) follow from `SMInstT.exists_axiomsTInst_not_linear`
(`SafeAgents/Power/Axioms/SMInstTBend.lean`): `T = min(P, 2P)` meets all their axioms, because only
plays of duration 0 have an instant path and nothing ties the factor of T where P is negative. The
literal claims stay beside their refutations. For the user's review, as variants of the instant
reading: `heldUnit` and `quietUnit` (`Trial/Power/SMInstTCoupled.lean`), which keep more of a
situation when a wait is divided; default until then: none is chosen. Open: whether every play has
a path of P under `quietUnit`; the first theorem in that reading; whether (T8-SC) added to the
present axioms suffices.

**Wave 12, S3TI round 5 (25 December 2026): variants of (I7-Z) and (P8-Z) with which the claims do
not hold emptily.** (I7-Zm) and (P8-Zm) are the same equations, asked only of products that meet the
conditions of (PE2) (`ParMatchAt`: the movers and the counted humans are matched, every play of both
components ends with a waypoint move, a goal that holds at `r` holds after the event). They stand
beside the present axioms, each of which implies its variant. With them and `f ≥ 0` on `[0, 1]`,
formula (2) follows on the Tick domain and on the timed part of the SemiMarkov domain, and `P = μ I`
on both (`Trial/Power/Z2MatchProof.lean`); `λ ld ∑ C^ζ` with `λ > 0`, `ζ > 1` and
its sum over humans meet all hypotheses (`Z2MatchModel.lean`). Without the sign condition the claims
on formula (2) are false, by `λ < 0 < ζ < 1` (`not_tickZ2Match`, `not_smZ2Match`). On the general
layer (I7-Z) and (P8-Z) have the same gap: formula (2) with the EMPO paper's capability does not
meet them (`not_axiomZGen_powIP`, `Z2MatchGen.lean`); the variants there are `AxiomI7ZGenFaithful`
and, new, `AxiomP8ZGenFaithful`. The variants speak of players for one human each, as (P8-Z) does.

**Wave 12, S3TJ (25 December 2026): the eight claims at the end of the event with (I7-Zm) and
(P8-Zm).** Seven are proved, and for all `λ > 0`, `ζ > 1` a model meets all their hypotheses
(`Trial/Power/Z2MatchEnd.lean`, `Z2MatchEndMean.lean`, `Z2MatchEndModel.lean`). Formula (2) from
(CD-t) on the Tick domain is false (`not_tickZ2CDtEndMatch`): for `C = ψ(E e^(−τ))` with the
log-periodic `ψ`, `I = ld ∑ (E e^(−τ))^8` meets all hypotheses. Under them formula (2) holds for
`C` exactly if `C` has the power form (`tickIPPaperForm_iff_tickGACPowForm`), and always for a
changed capability `H(C)` that has the power form and the factors of `C` at sure waits
(`exists_rescaled_paperForm`). So on this domain two statements stand side by side: formula (2)
with (CD-tr), and formula (2) for `H(C)` with (CD-t). (P8-Zm) gives `P = μ I` on the Tick domain
without the power form, (I7-Zm) or a selection axiom (`linear_of_axiomP8ZMatch_mean`). (P8-Zm) and
(P8-Zf) are strictly weaker than (P8-Z) (`axiomP8ZMatch_and_not_axiomP8Z_sumOfIP`,
`exists_axiomP8ZGenFaithful_not_axiomP8ZGen`).

**Wave 12, S10B round 1 (25 December 2026): rulings 90 and 118 on whole models, and the form of the
rule.** On a whole Round model each of six versions of the reference is followed by exactly one
behaviour of the robot (`Constrained.whole_exactly_one`); the version whose reference is the
long-term power under the rule itself by at least one, and in an example by at least three
(`whole_own_exists`, `whole_own_three`). Two versions that read the start state are defined,
`startRef` and `startScale`; both have solutions, `startRef` several in the example. At a given
reference six axioms hold exactly for `π(a) ∝ exp(α q − b · shortfall + c · surplus)`, `α, b, c ≥
0`, and none of the six can be left out (`shortfallForm_of_six`, `form_independent`). No version is
singled out. Open: `notes/constrained-rules.md`, last section.

**Wave 12, S10B round 2 (25 December 2026): the claim of ruling 90 (c) on strict priority and
continuity.** Read literally it is false: a continuous rule can give strict priority to long-term
power and let assistance matter among the actions that meet the target, if this effect fades out
towards the target (`Constrained.not_literalPriority`). It is true if assistance matters at the
target itself (`strictPriority_excl_at`), or anywhere above it for a rule that reads no level above
the target, (K7) (`lexicographic_excl`); and "no action below the target where one meets it" and
continuity exclude each other in any case (`hardPriority_excl`). The rules of ruling 90 have strict
priority exactly if the reference is at most `L_crit` (`rule_strict_iff`). The axioms that the
version with a given level meets do not force the exponential form (`not_axiomsForceForm`).

**Wave 12, task 3.12 (25 December 2026): long-term power `∞` at the edge.** The list of axioms for
the complete weighted metric is read with this value too (`MetricAxiomsTop`); it holds exactly for
the same metric with `2^(−η ∞) = 0`, and no further number is free (`metricAxiomsTop_iff_unique`).

**Wave 12, task 3.12 (25 December 2026): births and deaths.** Four versions of aggregate power at
one moment and three rules of counting over time are compared by axioms with numbers of humans
(`Trial/Power/Births*.lean`; `notes/weighted-metric.md`, Section 6). No version is singled out. The
table of `notes/model-design.md`, Section 6.6, is confirmed except for one entry, which was
corrected: as (A) is worded there, a human who is alive nowhere changes nothing.

**Wave 12, S5E round 1 (25 December 2026): tasks 5.5 and 5.6.** The statement "two AI players with
the same data agree exactly if their priors are proportional where a record leaves a choice" is
proved in two readings and false in a mixed one (`Trial/Mind/ShareAgree.lean`). The two quantities
of question C18 are two applications of one metric (`Trial/Mind/HypothesesMean.lean`).

**Wave 12, S8A round 1 (25 December 2026): tasks 8.2 to 8.4.** Exactness of an AI player's model is
the lumping relation that the library had; the trial adds maps that forget states and a bound for
the error when a map does not commute (`Trial/Analyst/`; `notes/analyst.md`). The bound for a
capability is attained for every discount factor, misspecification and number of events.

**Wave 12, S5F round 1 (25 December 2026): task 5.5, second round.** Sharing is an event that the
receiver's sensor reads, in two variants side by side: the sender's record, or an action of the
sender under the receiver's model of it (`Trial/Mind/ShareEvent.lean`). Neither assumes that
messages are free of cost or true; question C20 is not touched.

**Wave 12, main session (25 December 2026): task 3.12 for durations with any law.** The axioms are
stated in a local form, on one function per level that a metric follows on every hierarchy
(`TimeMetricAxioms`, `Trial/Power/RandMetric.lean`), and no longer on the values on hierarchies, as
in `MetricAxiomsUnit`: the statements are shorter, and the proof needs no realisation of data.
"Longer wait" is read as "by every time the arrival is at least as likely". Both are listed in
`notes/definitions-settled.md`, Section 14.

**Wave 12, S6B round 1 (25 December 2026): tasks 6.4 and 6.5.** A refinement is a reader of a coarse
step, not a spliced model; optima are taken state by state (question D11; ruling 65). What is
bracketed is γ and μ, not the degrees (question C24, default). Kept inputs are accumulated (question
C21, default); that replacing them can lower a bound is proved (`Trial/Levels/Bracket*.lean`,
`Update*.lean`).

**Checkpoint 5 (25 December 2026).** Closed by the main session after a claims audit
(`checkpoints/CHECKPOINT-5.md`). Frozen: the representation of model codes, a label in the state
with a map from labels to models, and decision 4, exact beliefs in the finite layer; no result asked
for a change. Settled with defaults, for objection (ruling 117; `notes/definitions-settled.md`,
Section 18): references between models are well nested, counted after at least one move (register
HX-4); a held model is read from its own start state; beliefs after readings of probability zero
keep the product form (L9), so that the theorems hold for every convention.

**Errors of discretised and truncated models (wave 12, S6C, 25 December 2026; plan tasks 6.3 and
7.4).** The bounds hold for a fixed policy (`notes/error-bounds.md`). The constant 1/2 for
coinciding events holds if each part changes with its exact probability `1 − e^(−λδ)`, and is
refuted for the Euler step with `λδ`. Whether a step in which nothing happens is a waypoint is a
choice of the model; if it is, a power count has no error bound of order `δ`.

**The decline of long-term power under the constrained rule (wave 12, 25 December 2026; the rest of
ruling 90 (c)).** Per choice the expected decline is at most the fixed share
`δ = (β_A U + log N)/(β_L m₀)` of the margin above `L_crit`, if some action keeps the reference; a
trade for less than `1/κ` units of assistance does not reach `L_crit`. Over a play the losses add
up; if some action always keeps the level, the mean margin falls at most geometrically. Two axioms
more, (K18) and (K19), with a verdict for every version (`notes/constrained-rules.md`).

**Several AI players in one reality (wave 12, S8B, 25 December 2026; plan tasks 8.1 and 8.2).** The
state holds the memories of all AI players; closing an AI player puts its procedure at its moves and
changes the policy, not the form; a model is open for an AI player if the policy at its moves is a
free argument. A model that fits only on a part of the states is wrong about a capability by at most
the probability that play leaves this part, if play starts in it (`notes/analyst.md`, Sections 5 to
9; audited for Checkpoint 8).

**The continuous layer: agreement and the two kernels (wave 12, S7A, 25 December 2026; plan tasks
7.1 to 7.3 and 7.5).** Every power quantity of a finite model is that of its measurable image. The
four named properties of the two kernels are propositions on a motion (`Motion`); time consistency
asks that a family of laws of the state at every time exists, and the model does not store it. Flows
with a bounded intensity of events and without forced events have all four
(`notes/measurable-layer.md`, Section 12; audited for Checkpoint 7).

**Active inference with the real logarithm, and satisficing (wave 12, S9A, 25 December 2026; plan
tasks 9.1 and 9.3).** A threshold for the classical expected free energy is met by some behaviour
with memory exactly if a convex set of totals meets the feasibility set; no hypothesis on dimension
or length is needed (`exists_histEFE_le_iff`). For beliefs that are exact at the agent's own moves
the classical value is at most the mean of the costs at these beliefs, and the difference is the
expected information (`sum_cost_eq_classicalEFE_add_info`); the exactness is a named hypothesis.

**Checkpoints 6, 7 and 8 (25 December 2026).** Closed by the main session after one claims audit of
69 findings (`checkpoints/CHECKPOINT-6.md` to `CHECKPOINT-8.md`). Frozen with Checkpoint 7: decision
2, long-term power in continuous time as the integral with the unit `1/ω`, and decision 11 on
horizons with its amendment; no result asked for a change. Frozen with Checkpoint 8, settled with a
default for objection (ruling 117): interpretation maps are three maps, of states, event types and
actions (register HX-4). Not frozen: the part of decision 14 on levels and maps, because models of
partial scope (task 6.1) have no design yet.

**The pool of candidate axioms: births, and rounds with a second player (wave 12, 25 December 2026;
plan task 3.13).** Six axioms more on who is counted; five of them tell the four rules apart, and
the rule of the published note meets all six (`Trial/AxiomPool/Newborn.lean`). A round with a
second player is read through the menu against the believed behaviour of the other. For the note,
which goals are within reach at all
does not depend on the belief, as long as it excludes no act, but how likely they are does. The
power of a group is not a sum of the powers of its members: for `ζ ≥ 1` it can be far more, and for
two members of one human each it can be less (`Others.lean`, `OthersGames.lean`).

**The pool of candidate axioms: several humans, chance, time, and options (wave 12, 25 December
2026; plan task 3.13).** About fifty axioms more, each for players that stand for several humans,
with verdicts for the metric of the published note and for the two orders that begin with the time
of each life; all of them in one place with their sentences: `notes/axiom-pool.md`. For `ξ = η = θ`
the three orders are one metric. For `ξ ≠ η` the axioms divide them: with some exceptions, those
that look at each situation hold for the note's metric, and those that look at each life do not
(lists: `notes/axiom-pool.md`, Section 10). A gain of the weaker in one situation outweighs every
loss of as many stronger who stay at least as strong exactly from `1/ξ` bits on
(`AxiomWeakerFirst`). Of two actions of the robot, the one that keeps at least the same options open
for every human at every later time gives at least as much long-term power, for each order exactly
if the power of a menu does not fall when the menu grows (`keepOpen_iff`). Refuted in the literal
wording for the note's metric, with a weaker reading that holds beside each: a coin between two
groups as a gain, a preference for those who had less before, stays of the same duration as
exchangeable, and a metric that tells whose later power is lost if both groups would have had the
same.

**The pool of candidate axioms: freedom of choice (wave 12, 25 December 2026; plan task 3.13).** The
remaining twenty-six axioms of the literature on freedom of choice are stated for one human's menu,
with verdicts for the note's metric (`Trial/AxiomPool/Options*.lean`; `notes/axiom-pool.md`, Section
6). "A menu that serves every goal at least as well gives at least as much power" implies seven of
the others, for every metric (`AxiomEveryGoal.rest`). Three axioms say that what a human gets
without a choice is no power; their strict readings hold for the note's metric exactly if `ζ = 1`
and all waypoints are equally far in time, since for `ζ > 1` reliability counts. Whether a waypoint
includes the own act decides about half of the verdicts: with the act, a second way to the same
landing adds power.

**The pool of candidate axioms: channels, chance and information (wave 12, 25 December 2026; plan
task 3.13).** The twenty-five axioms that name no goal and speak about one round (one: about two)
are stated with verdicts for the note's metric (`Trial/AxiomPool/Channels*.lean`;
`notes/axiom-pool.md`, Section 7; two of them are `AxiomCloseMenus` and `AxiomUncertainPower` of the
Sections 6 and 5). For `ζ > 1` it meets those on channels, coarser descriptions, loss and noise if
the volumes of the outcomes go through the channel with their chances; with volume 1 on both sides,
or for every law of the noise, they fail. It is not a measure of information: for `ζ > 1` power is
below the information that the outcome can carry for a choice among many sure outcomes. The three
orders of adding up are compared, and open conditions of the earlier parts are closed
(`OrdersCompared.lean`, `OptionsDifference.lean`, `AddBits.lean`).

**The pool of candidate axioms: several rounds, and goals that read the own act (wave 12, 25
December 2026; plan task 3.13).** The sixteen axioms that name no goal and speak about several
rounds are stated with verdicts (`Trial/AxiomPool/Rounds*.lean`; `notes/axiom-pool.md`, Section 8).
The note's metric meets those on two games if the goals of the pair are the pairs of a goal of each
game; if the pair is one more game with joint waypoints, it does not: the count of a sequence is `V
+ B (V' − 1)`, with `B` the count of complete plays. With itineraries as goals, one who cannot see
where one is has the same power as one who can. The axioms on freedom of choice now have verdicts
for goals on act and landing too, the default of the note (`OptionsNamed.lean`,
`OptionsNamedMore.lean`, `OptionsApart.lean`): seven that hold for goals on the landing fail there,
because a copy of an act is a second act, and two more hold only for `ζ = 1` and landings equally
far in time; six of these nine hold in a reading in which acts keep their names. That an option
moves away from another can lower power there; that two options are drawn apart around the same
middle raises it for `ζ > 1`. All entries of the catalogue of candidate axioms are now stated in
Lean and decided for the note's metric in the reading given.

**Claims audit of the pool of candidate axioms (wave 12, 25 December 2026).** An independent audit
compared the 148 rows of the tables in `notes/axiom-pool.md`, the sentences around them, the tables
in the headers of the Lean files, Section 11 of `notes/constrained-rules.md` and the entries above
with the statements in Lean. Every row has a theorem. 49 passages were wrong, too strong or unclear
and are corrected; no statement and no proof changed. The verdicts that change in the text:
`AxiomDrawnApart` for goals on act and landing holds exactly for `ζ > 1` (the note had `ζ ≥ 1`);
`AxiomChanceAverage` gives the mean only up to a fixed amount and a fixed factor; that a gain of the
weaker from `1/ξ` bits on outweighs a loss of the stronger needs that these stay at least as strong.
Every entry of the catalogue has a fair reading; 25 readings say less than the sentence (one round,
one moment, or a world without chance) and are to be generalised.

**The pool of candidate axioms: two short lists, and games of several rounds (wave 12, 25 December
2026; plan task 3.13).** For one human and one round four axioms hold exactly for the note's formula,
with exactly one `ζ > 0` (`shortList_iff`): the power is an increasing function of a sum of
contributions of the goals; the power over two unrelated situations is the sum of the two powers; a
goal divided by a lot into goals that share its volume changes nothing; and to attain every goal
half as well costs one bit. None of the four can be dropped, a fifth one gives `ζ > 1`, and if a
game of several rounds is read as the choice of a plan, the recursion of the note follows
(`shortList_rounds`). Three axioms that name no goal hold exactly for the ranking of menus by the
note's metric, for exactly one `ζ > 0` (`menuList_iff`), and none can be dropped. No axiom is
required by this (rulings 109, 118, 119).
Twelve axioms on channels, loss, noise, separate options, small changes, numbers and information are
now stated for games of any number of rounds (`Trial/AxiomPool/GeneralRounds*.lean`;
`notes/axiom-pool.md`, Section 8). The verdicts are those for one round, if every landing counts,
with the way to it. If only complete plays or plans are counted, three of them fail for the note's
metric, since a landing on the way is a goal too. Where players join or are taken over, there is a
version for the power of all humans, with the numbers for which the players stand
(`OthersJoined.lean`): a coalition never lowers it; for `ζ ≥ 1` a takeover can lower it,
whatever the numbers of humans. In the simplest case, a change of places, it does so exactly if
those who lose the decision are more humans.

**The pool of candidate axioms: several humans with chance, and births still to come (wave 12, 25
December 2026; plan task 3.13).** Eleven axioms on several humans and on time that were stated for
worlds without chance are stated for every finite law of courses of events
(`Trial/AxiomPool/GeneralLives.lean`, `GeneralTimes.lean`, `GeneralStretches.lean`;
`notes/axiom-pool.md`, Section 3). The verdicts for the note's metric stay the same. For the general
order `humansTimeChance` the exponent `θ` over chance now matters: it meets the four axioms on time
exactly for `θ = η`, and those on transfers between lives exactly for `ξ = η = θ`. Mere addition,
neutral births, the sadistic conclusion and the replacement of humans were stated for one moment;
they are now stated for births and deaths that are still to come (`GeneralBirths.lean`, Section 4).
There the newborn are players of the model before their birth, with a given power `c`; so for the
rule of the note a birth into more power than `c` raises the value, mere addition holds, and the
sadistic conclusion is avoided exactly for the level `c`.

**Several constraints over a whole play (wave 12, 25 December 2026; rulings 90 (c), 91 and 118).**
Over `k` choices the expected sum of all shortfalls, each times its factor, is at most `k (α U + log
N)`, if some action always meets all targets. Long-term power stays above `L_crit` throughout a play
of at most `n` choices with probability at least `(1 − ε) m/M`, if the penalty is `K/m` with `K ≥ n
C/ε`, where `C` is the most that a choice can cost in assistance, softness and the other constraints
(`Trial/Rules/SeveralPlay.lean`). No rule that reads only the present margin and the present choice,
and gives every action a positive probability, protects it for ever in every play
(`SeveralRepeat.lean`). The version with a finite penalty is characterised (`SeveralOrderForm.lean`;
`notes/constrained-rules.md`, Section 11).

**Families of models of partial scope (wave 12, 25 December 2026; plan task 6.1; rulings 11, 13 to 16,
23 and 24).** They have a first design in Lean (`Trial/Levels/Family*.lean`; `notes/model-families.md`,
Section 9; plan Section 5.9): models as readings, links that carry the entry laws, no law between
models. The joined system has one value exactly if play always reaches a place that loses weight. In
a consistent family every model gives the values of reality; that the landing laws are images of the
finer ones is not enough for that. A contained family gives bounds on both sides. Defaults for
objection: an exit is where the model stops, not where the world stops; the rule for the links and
the inputs belong to the metric; a link carries no map of players or of actions; *consistent* is
asked of the weights that the quantity reads, not of each datum alone.

**Families of models, second round (wave 12, S6E, 25 December 2026; plan task 6.1).** At a
hand-over with a spread entry law there are two ways to count goals: a goal is fixed before the
entry state is known, or after. For `ζ > 1` the first gives at most the second, and the same number
exactly if every next target of positive volume and count is equally likely from all entry states;
both stand side by side (`EntryCount.inside`, `.mean`). The second is a value of a family
(`countFamily`), and the hierarchy of `notes/hierarchy-metric.md` is a special case, so its count
and its metric depend on the finest model and its state only (`Hierarchy.count_eq_of_head`,
`.metricVL_eq_of_head`). If links lead back, a count system with exactly one solution can have a
negative one; it is a count exactly if its value is nowhere negative
(`ModelFamily.sums_bounded_iff`). Models that agree in behaviour, landing laws and durations, the
durations given option and landing, are consistent at every rate; with the duration of an option as
a whole this is false (`not_MarginalEnough`). Defaults for objection: where a family needs one
count, it is the second, the published formula; the yardstick `p₀` may differ from model to model,
the exponent and the discount may not; a waiting time is asked for each option and each landing
state; two models are compared behaviour by behaviour, one pair for each aim.

**Entities as players (wave 12, 25 December 2026; plan task 6.6; `notes/entities.md`).** The value of
power that is right for a player that stands for several humans is proved for the three orders of
adding up, with attained bounds for the errors of the mean and of the smallest power
(`Trial/Levels/Entity*.lean`). The power of the group as one player is an upper bound for it, without
a bound on its error. Counts are exact under both readings of realisability and one-sided under one.
Degrees of responsibility: equal for variants 0 and 1 while the information stays, at most the
group's for the main measure, and of no fixed sign where the player knows more. Defaults for
objection: "right" means the same value of the metric whoever else lives; a member's own power is
read against a believed behaviour of the others; what happens in a round becomes known to all.

**Entities as players, second round (wave 12, S6F, 26 December 2026; plan task 6.6).** The tree of
a player and that of its members are related by one construction (`Entity.carried`): each act of
the player is carried out by moves of members, who know some function of what it knows and perhaps
what was done since. The player's degree of responsibility is the group degree of its members for
variant 0 always, and for variant 1 if every plan of the player is one of its members'
(`Entity.Covers`); for variant 3 it is then at most the group degree, with a condition for
equality. Without the condition both directions occur for the variants 1 and 3. For two-level
models with rounds and two members the trees of the two forms are proved to be related in this way.
For a group whose members are born and die the right input depends on who is counted: the published
note's rule keeps its formula; if those alive count, a term for their number is added; if those
alive at the evaluation count, no single input serves all evaluations as soon as a member is born.
Defaults for objection: `Covers` speaks of sure plans, as the measures do; if those alive count,
every positive number of humans will do for the one player, so births and deaths enter through its
power.

**Checkpoint 9 (wave 12, 25 December 2026; `checkpoints/CHECKPOINT-9.md`).** The results on active
inference, aspirations and satisficing are proved in the trial through the extension points, without a
change to the core. Open, and named in the note: set-valued elimination. An audit of 51 findings, among
them no wrong Lean statement, covered this stage and the newest files of the pool of candidate
axioms; its corrections are applied.

**Power without goals (wave 12, 25 December 2026; ruling 121; plan task 3.8 (h); `notes/goal-free.md`).**
Both metrics are read as functions of a *situation*: finitely many outcomes, each with a volume and a
delay, and a menu of plans, each with a probability law on them. A model with several rounds gives
one situation: the plans are the policies with a rule where to stop, the outcomes the courses of play
up to the stop. Five axioms, none of which names a goal, hold exactly for the individual power of the
published note (`Trial/GoalFree/`). Klyubin's empowerment meets four of them. Defaults for objection:
what an outcome records (the landing only, or the own act too) belongs to the model and is the same
for both metrics; the volumes go with the chances through a change that nobody steers and through a
lot; a lot that is seen is a part of the outcome; the scale of the axiom on lots is not given, only
that one exists; the unit is fixed by the loss of one bit in the fifth axiom.

### Ruling 122. The entropy-regularised version of Klyubin's empowerment joins the comparison

25 December 2026, 20:15 UTC, in the user's words: "wonderful! now include also the entropy-regularized
version of E from the empo paper (where zeta-1 times the residual entropy is subtracted from the
mutual information) and characterize that as well if possible."

How it is carried out: the version is `max_p (I(p) − (ζ−1) H(outcome | plan))`, over the laws `p` by
which the plan is drawn. With volumes the residual entropy is taken relative to them, so that the
value does not depend on how finely the outcomes are described; with all volumes equal to 1 it is the
formula of the paper. It is compared by axioms on situations, like the other metrics (Ruling 121),
and gets a list of axioms of its own if there is one. Plan task 3.8 (h).

**The entropy-regularised version and goal predictability (wave 12, 25 December 2026; ruling 122;
plan tasks 3.8 (h) and 3.10; `notes/goal-free.md`, Sections 7 to 13).** Two lists of axioms on
situations are one axiom apart: after a lot that is seen, the number of options `2^X` is the
arithmetic mean for `ζ` times the individual power, and the geometric mean for the regularised
version. The goal-revelation inequalities of Ruiz-Serra, Gavenčiak and Heitzig, proved by them in
`RevealingGoals/`, are stated for situations too, on the user's question of 25 December ("did you
also formalize the ruiz serra paper's inequalities?"). Defaults for objection: with volumes the
residual entropy is taken relative to them, and the mean delay is charged at the rate `ζ r`; the
goals are outcomes or disjoint sets of outcomes, equally likely. Between the two metrics lies a
family with one more number `β` in `(0, 1)`, the order of the mean after a lot that is seen
(`betweenPower β ζ r`; `notes/goal-free.md`, Section 9). It can be read as a price for luck: each
metric of the family is the greatest value, over all changed chances, of the regularised version of
Klyubin's empowerment if a bit of change costs `ζ − 1 + 1/β` bits (`familyPower_bent`). Default for
objection: the change is measured for each plan by the relative entropy of the new law to the true
one. One list of axioms holds exactly for the family with its two ends (`family_iff`). The capacity
in the Lean development of the goal-revelation paper is Klyubin's empowerment of the whole play
(`empow_eq_klyubin`); the file with this theorem imports the copy `RevealingGoals/`, which stays
unchanged.

**Several persons and power over time without goals (wave 12, 25 December 2026; plan task 3.8 (h);
`notes/goal-free.md`, Section 14).** A value `Φ` of groups, that is of lists of numbers of humans
and situations, takes the place of a metric for one person together with a rule for adding up. The
metric for one person is the value of the group that consists of one human alone, so no axiom has to
connect two metrics. Defaults for objection: in `AxiomVeil` the shares of a group add up to one
human in total, and for other totals the axioms give the value (`peoplePower_times`); in a play
(`GoalFree.Future`) the situations of the players in each state are data, and nothing says that they
fit the states that may follow. The versions with and without "no compensation" stand side by side
(ruling 118); the note names what each axiom excludes and does not choose (ruling 119).

**Random times and plans that may fail, without goals (wave 12, 26 December 2026; plan task 3.8
(h); `notes/goal-free.md`, Section 15).** A prospect gives for each plan and each outcome a measure
on the times; its mass is the chance that the outcome comes at all. Defaults for objection: with
the rest of the chance nothing comes of the plan, and no outcome says so; of two prospects one
after the other nothing comes if one of the two fails; the number of outcomes stays finite, while
the plans may be infinitely many; in `Prospect.AxiomMorePlans` a plan adds nothing if some lot over
the other plans brings each outcome by each time at least as surely. The axioms on groups and on
the long run are stated for every kind of outlook (`GoalFree.Outlook`), and `CompleteAxioms` takes
the list for one human as an argument; so a further kind of outlook needs no new definitions for
groups.

**The robot's rules on hierarchies of models (wave 12, 26 December 2026; rulings 86, 88 to 92, 118
and 119; `notes/proposed-rule.md`, Section 8).** The laws of the moves in a hierarchy are those
under the robot's policy, and the rule gives this policy from the metric. Exactly one policy is
consistent with the rule of the published note. Defaults for objection: a policy may read the whole
situation, so the hierarchy is unrolled, with one node for each chain of models; on a hierarchy the
present goal names the next waypoint to aim at, the overseer has a law of the move for each thing
they can do, and the cells and harms are sets of situations at the edge. With the robot's own
present levels, and finitely many actions of the robot in all, one more sentence picks one of
several solutions. On hierarchies one such sentence is stated for the proposed rule (`own_picked`),
and the theorem behind it allows others (`StepRule.picked_exactly_one`); in rounds several stand
side by side (`Pick`). None is adopted.

**The proposed rule of the robot in one model (wave 12, 26 December 2026; rulings 86, 88 to 92, 118
and 119; `notes/proposed-rule.md`).** The user's rule is one definition,
`Constrained.Proposal.Obeys`, on the Round domain; nothing is adopted. Defaults for objection: the
present goal is met well enough if the capability for it reaches a level that the state holds; what
the overseer cannot prevent is the deficit, with a floor for capabilities near 0; the belief about
the principal is a function of the state, and Bayes' rule is not demanded; the humans count as
chance in the tree in which the degrees of responsibility are read; two readings of the contribution
to harm stand side by side. With the own levels `L(s)` and `M(s)` the rule is an equation for the
present choice and can have several solutions. Brouwer's theorem comes from the package
`fixed-point-theorems`, which GameTheory brings; it is proved there, so it is no named hypothesis.

**Axioms on the reference of a constrained rule (wave 12, 26 December 2026; rulings 90, 118 and
119; `notes/constrained-rules.md`, Section 12).** The versions of the reference are characterised
by axioms on the reference alone, side by side; none is adopted. Defaults for objection: a
reference is a relation, since the own version can have several solutions; both readings of a
choice in two steps are stated; a reference may read data of absent actions unless an axiom forbids
it; "all levels rise by the same number" keeps `L_crit` fixed.

**Which axioms are needed where durations have any law (wave 12, 26 December 2026; plan tasks 3.8
(h) and 3.12; `notes/goal-free.md`, end of Section 12).** The list for the complete metric on
hierarchies is counted with (L2) by its clauses: twenty conditions, of which three follow from the
others, and each of the other seventeen is needed. Of the list with goals
(`notes/weighted-metric.md`, Section 6), counted in the same way, three of 28 follow, and each of
the other 25 is needed. The theorems keep the longer lists, which are easier to compare with the
ones for sure durations. That a larger probability counts more follows because "longer wait" also
compares laws with different probabilities of arrival; with laws of the same probability only it
would not follow.

**Plays that may never end (wave 12, 26 December 2026; plan task 3.12; `notes/weighted-metric.md`,
Section 2).** Where a situation can recur, the metric is the limit over plays that are cut after
more and more steps, and this is asked as an axiom of its own; the least solution of the recursion
for the count and the only bounded solution for long-term power are theorems. Defaults for
objection: at the cut the count is 1; moves and hand-overs both count as steps; values may be
infinite; long-term power is asked only where time runs on, a condition on the model alone, and
where its values at the edge are bounded below; the behaviour of all agents is part of the model.

**The metrics between Klyubin's empowerment and individual power, for random times (wave 12, 26
December 2026; ruling 122; plan task 3.8 (h); `notes/goal-free.md`, Section 15).** Asked of
prospects, the axioms of the family hold exactly for its metrics with `0 < β ≤ 1`, `ζ ≥ 1` and
`r ≥ 0`, one for each choice of the three numbers. The metric with `β = 0`, the regularised version
of Klyubin's empowerment, has no extension from situations to prospects that meets them. Default
for objection: with infinitely many plans the metric is a supremum over the ways to draw one of
finitely many of them.

**Plays that may never end, without goals (wave 12, 26 December 2026; plan task 3.8 (h);
`notes/goal-free.md`, Section 15).** Defaults for objection: at the cut a player has one outcome of
volume 1 that surely comes at once; at the edge one can stay (`GoalFree.Prospect.CanStay`), so that
the count there is at least 1 for all numbers. This condition speaks of the prospect alone, and
`endless_iff_unique` asks for the count of at least 1 directly.

**Any number of outcomes, without goals (wave 12, 26 December 2026; plan task 3.8 (h);
`notes/goal-free.md`, Section 15).** `WideProspect` has a measurable space of outcomes with a
σ-finite volume. Defaults for objection: no plan reaches a set of volume 0 with a positive chance,
so a plan that hits a single point of a line has to be given with the precision that it really has;
the metric has extended reals as values, since the count may be infinite; the five axioms are asked
for finitely many outcomes only, and the step to any number is one axiom, that power is the
supremum over the finite descriptions. Beside this list stands a second one, the five axioms asked
of all wide prospects of a class (`FiveOn`), with the condition that finitely many outcomes give a
real number. On the prospects with a finite volume and bounded densities this list needs no
further axiom (`bounded_iff`), and without one of the two conditions it does
(`finiteVol_needed`, `dense_needed`).

**The complete metric on hierarchies of models, without goals (wave 12, 26 December 2026; plan task
3.8 (h); `notes/goal-free.md`, Section 15).** `Hierarchy.outlook` builds the prospect of a player
from the end of the play backwards. Defaults for objection: the player sees the result of a
hand-over before planning on, as the count of `Trial/Power/Compound.lean` has it; the edge of the
models has a prospect for each player, from which its count follows, while `timeMetric` takes any
count there; a plan names one plan for each situation that can follow, whenever it is reached.
`OutlookMetric.Follows` asks that the metric reads the prospects alone: the power of a player does
not depend on anything else in the hierarchy.

**Definitions that stood twice in the trial layer become one (batch 73, 26 December 2026).**
Fourteen groups of definitions had the same body under two or three names, since each topic had
begun with a copy of its own. Each is now defined once: `IsLaw`, `players` and `leastOf` in
`Trial/Basics.lean`; `WholeAgg.groupPower`, for any kind of situation; `Goals.HasSure`,
`Goals.prod` and `staying` beside `Goals`; `Course.head` beside `Course`; `Births.stays` beside
`Flow`; `sidesEquiv`; `conjCaps`; `goalContribution`; and the library's `expFactor` (was `discExp`)
and `limitIHit` (was `hitValue`). The sketch of the core, `Trial/CoreSketch/`, is deleted: its tree
view is superseded by `Trial/Resp/Unfold.lean` since task 2.3, its set-valued operator is in
`Trial/Aspiration/Sets.lean`. No statement changes its meaning. For the groups that stay apart
`tools/map/topics.toml` gives the reason, and so does the map (`Trial/MAP.md`, "Same definition,
two names").

### Ruling 123. Only decisions that lock the project in go to the user

Ruled on 26 December 2026, while a review site with 177 points on the definitions behind the main
theorems was waiting for the user, in the user's words: "only ask me decisions that cause lock ins.
remember, we don't settle on any candidates, just characterize them and might recommend some in
papers".

Read as follows.
* A decision locks the project in if it cannot be undone, or if another version could not be put
  beside it later without giving up what has been built. Of this kind are: what is published or
  submitted under the user's name, what is deleted for good, a change of the frozen core.
* An axiom, a metric, a rule, a reading of a definition, the range of a number, the scope of a
  theorem is a version. It is described and compared with its source, and the other versions are
  named or added beside it (rulings 46, 109, 112 and 118). It is not put to the user.
* The 177 points were gone through with this question: none of them locks the project in. The
  choices on which most proofs rest are fixed by the plan, by the published note or by earlier
  rulings: finitely many results, plays that end, the formulas of the note, the way the models of a
  hierarchy hand over to each other, the behaviour of the others as given. Beside some of them other
  versions stand already, beside the others they can be added.
* So definitions no longer wait for the user's review. The main session reviews them itself against
  their sources, lists them with their meaning and with what else could be meant, and moves what the
  main theorems need to the library. An objection of the user reopens a definition, as before. This
  amends plan rule 37 and ruling 117.
* Recommendations stay reserved for papers (ruling 119).

### Ruling 124. Work goes on until 95 % of the weekly limit

Ruled on 27 December 2026. The user had asked to continue the work economically, with regular
pushes, and "stop when reaching 95% of the weekly usage limit". Then, in the user's words: "before
the 95% limit, only stop when you have a blocker that only i can resolve and nothing else can be
done instead."

Read as follows. A list of tasks that is done is no reason to stop: the session then looks for the
next useful work itself, in the order of `plan.md`, `HANDOVER.md` and the open points of the notes.
A question to the user does not stop the work either, as long as something else can be done.

**The trial layer sorted by kind; files without content of their own deleted (batch 74, 26 December
2026).** Each of the trial modules that no main theorem needs has a kind in `tools/map/kinds.tsv`:
another version side by side with others, a link between two notions, verdicts on axioms, a proof
that an axiom is needed or that a claim fails, an example, tools for other files, covered by another
theorem, outdated, loose. The map shows it. Fourteen files are deleted: five that held no
declaration any more, three with type checks only, and six whose theorems are special cases of
theorems elsewhere (`Trial/REGISTER.md` names them). A covered file stays if another file uses its
definitions (`Power/PolicyModelCommit`, `Power/LPBellman`) or if it holds an example of its own
(`Parallel/UnitDiscount`). A module is named in a comment by its path of today; where something was
moved from is told by the history of the repository only.

**The trial layer sorted by kind; files without content of their own deleted (batch 74, 26 December
2026).** Each of the trial modules that no main theorem needs has a kind in `tools/map/kinds.tsv`:
another version side by side with others, a link between two notions, verdicts on axioms, a proof
that an axiom is needed or that a claim fails, an example, tools for other files, covered by another
theorem, outdated, loose. The map shows it. Fourteen files are deleted: five that held no
declaration any more, three with type checks only, and six whose theorems are special cases of
theorems elsewhere (`Trial/REGISTER.md` names them). A covered file stays if another file uses its
definitions (`Power/PolicyModelCommit`, `Power/LPBellman`) or if it holds an example of its own
(`Parallel/UnitDiscount`). A module is named in a comment by its path of today; where something was
moved from is told by the history of the repository only.

**The trial layer sorted by kind; files without content of their own deleted (batch 74, 26 December
2026).** Each of the trial modules that no main theorem needs has a kind in `tools/map/kinds.tsv`:
another version side by side with others, a link between two notions, verdicts on axioms, a proof
that an axiom is needed or that a claim fails, an example, tools for other files, covered by another
theorem, outdated, loose. The map shows it. Fourteen files are deleted: five that held no
declaration any more, three with type checks only, and six whose theorems are special cases of
theorems elsewhere (`Trial/REGISTER.md` names them). A covered file stays if another file uses its
definitions (`Power/PolicyModelCommit`, `Power/LPBellman`) or if it holds an example of its own
(`Parallel/UnitDiscount`). A module is named in a comment by its path of today; where something was
moved from is told by the history of the repository only.

**What the main theorems rest on is in the library (batch 75, 26 December 2026).** The files with
the 58 main theorems and all trial files that they rest on, 348, moved from `Trial/` to
`SafeAgents/`, each as a whole and under the same path (three exceptions at the top of this file);
no declaration changed its name or its statement. Rejected: to cut files so that only the
declarations that a main theorem needs move. That would have moved 64,000 lines in place of 156,000,
but it would have cut 199 files in two. A file moves later when a new main theorem needs it;
`tools/map/map.py` fails if a main theorem rests on the trial layer. The folders keep their trial
names and got layers (plan Section 7.3). The library imports 20 modules of `Responsibility`, 14 of
`RevealingGoals` and one theorem of the package `fixed-point-theorems`; Version 3 of the plan had
put such files into Lake libraries of their own, so that the default build need not compile the
copied libraries, and it still compiles only the modules named here. Remarks that a definition is
"for review" or "on trial" and that a file has no `sorry` are gone from the comments, since the
first is overtaken by ruling 123 and the second is checked by the gate. All of this can be undone.

## 6. Re-implementations of the responsibility code (plan rule 28)

Plan rule 28 (Section 8.6): re-implement only what cannot be reused, with a reason here.

- **Task 2.3, 12 December 2026** (`notes/responsibility-bridge.md`, Sections 6, 7.3 item 17, and
  9; question D24). The trial files `Trial/Resp/` copy, each with its source named in a comment:
  `GTree.height`, `Path.all`, `Ix.elems_nodup`, the decomposition of `countLabel`, and `posB` with
  `GTree.PosProb`. Reason: import cost. The library's modules that hold them close over 20, 45,
  59 and 78 modules (up to about 31,000 lines), against the 15 modules (about 3,000 lines) that
  the trial imports otherwise; each copy is a few lines. The statement that a copy agrees with the
  library's declaration is left to the first file that imports the library's module. The copies
  are trial code, not library code, and are removed by an import if the cost is accepted.

