# Decisions register

The short register of decisions and representation choices is Section 6 of `plan.md`
(6.1 design decisions, 6.2 Lean representation choices). This file holds the long form of the
representation choices fixed in Stage 0 (task 0.5): for each, the decision, the evidence, the
alternatives rejected, the cost and risk, and the observation that would refute it, with the trial
that tests it. The plan is authoritative; where the two differ, correct this file. The design
decisions (plan Section 6.1, decisions 1 to 17; 16 and 17 were added with plan Version 3) are
recorded in the plan only.

The choices are implemented by the compiled sketch, which since Stage 1 is the main library
(`SafeAgents/`; the tree view stays in `Trial/CoreSketch/Views.lean`; Lean and Mathlib `v4.36.0`).
They were fixed by comparing three independent compiled proposals, reviewed against the constraints
listed in Section 4 below, then by a compiled comparison of three carriers of finite distributions
on one test set (weighted lists with a setoid, a computable quotient of lists, Mathlib's finitely
supported functions). Measured times are single runs on a shared machine.

Items L8 (versions and dependencies), L9 (beliefs after events of probability zero) and L17 (file
format) are recorded in plan Section 6.2 only.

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
7. Joint goal-conditioned policies through a correlating chance move (C21).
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
6. Occupation kernel. Keep `occ` in the core although no definition reads it? Default: keep
   until Stage 2, then drop it if no trial definition reads it.
7. Sub-moves. Should `InstantSubmoves` be a clause of `WF`? Default: no; it is a hypothesis of
   the theorems that compare discounting per move and per event.
8. Goal profiles. Are joint goal-conditioned policies (C21) to be encoded by a chance move that
   draws the goal profile into the state? Default: yes; test in Stage 2.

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
