# NAMES.md: terms, symbols and Lean names

This file is the map between names from the literature and Lean names (plan task 0.7). It keeps
rule 5 of plan Section 8.1, "names mean one thing", and records renames and aliases (plan Sections
8.1 and 8.6). Terms follow the glossary of plan Section 4; the Lean names of the core are those of
the compiled sketch, which since Stage 1 is the main library `SafeAgents/` (plan Section 6.2 and
Appendix A; `DECISIONS.md`). "exists (sketch)" means the library declares the name (the tree view:
`Trial/CoreSketch/Views.lean`); all else is "planned".

Sources are cited by the reference keys of plan Section 11 and by plan sections:

| Short name | Source |
|---|---|
| EMPO paper | Heitzig and Potham 2026 |
| H&H, responsibility paper | Heitzig and Hiller 2020 |
| responsibility library | Heitzig (2026), originally `responsibility_theory`; now the Lake library `Responsibility` of this repository |
| trajectory-power note | the entry "Human power over trajectory goals in an event-driven continuous world" |
| steerability note, short paper | Heitzig 2026a; Heitzig 2026c |
| dynamic-consistency note | Heitzig 2026b |
| aspiration paper | Dima et al. 2025 |
| nested-model drafts | Heitzig et al. (n.d.) |
| GameTheory | Gershuni (n.d.) |

"(default; question X)" and "Open" are used as in plan Section 1.5.

## 1. Conventions in brief

1. **Strands keep their symbols.** Inside its own documents and modules each strand uses its
   published symbols. The symbols of the EMPO paper and of the responsibility paper are never
   given another meaning there (plan Section 8.1, rule 5). In mixed text the less mature strands
   (trajectory-power, steerability and dynamic-consistency notes, aspiration paper, nested-model
   drafts) give way: their quantities are named by role, in words.
2. **Mixed text.** The EMPO letters keep their EMPO meaning. H&H's quantities are written by
   their Lean names (`Responsibility.gamma`, `lam`, `mu`, `rho`) or in words. The measures of the
   responsibility library are never named by their operator strings: write "strict causation
   (variant 0 of Heitzig and Hiller)", "one of the paper's variants" or "the library's main
   measure".
3. **The core is neutral.** The core uses the words of Section 2 and the field names of the
   sketch (Section 5.1); where a field has a name, the same word is used in text.
4. **Scalar field and kernels.** In text, K is the kernel of a linear system V = c + KV (with
   K_h, K̃, K_YZ); the scalar field is written K where no kernel K occurs nearby and 𝕂 where one
   does. In Lean, `K` is the scalar field and nothing else, as in the responsibility library
   (`GTree S O K`); kernels are `k`, constants `c` (default; question D13).
5. **Count.** The trajectory count of human h is V_h (the trajectory-power note writes V). The
   sum Σ_g C^ζ over an arbitrary goal set has no letter of its own and is written out
   (default; question D13).
6. **Lean names by role.** No new bare one-letter name for a quantity whose letter clashes
   (Section 3). The one-letter fields `M`, `E`, `B`, `A` of `GameSig` and the type parameters
   `X`, `K` are fixed by the sketch.
7. **One word, one meaning.** The project-wide meanings are in Section 2. A word with another
   meaning in a source is replaced, in framework text, by the word given there.

## 2. Terms of the core

Meanings follow plan Section 4. "Instead" gives the word for each other meaning found in a source.

| Term | Meaning in this project | Other meanings, and the word used instead |
|---|---|---|
| `KlyubinEmpowerment` | The channel capacity (maximal mutual information) between an agent's actions and later states (Klyubin et al.); used only for comparison (plan Section 2.4; task 3.8 (h)). | Never just "empowerment" or `Empowerment`. EMPO's own quantities are "power metrics" (GAC, IP, PP, TP, LP). The copied library `RevealingGoals` defines it under the name `empow` (unchanged copy; plan task 3.10). |
| strand libraries | The libraries `Power`, `Steerability`, `CIRL` (assistance games; CIRL is their technical name), next to the reused `Responsibility`; each has the parts `Axioms` and `Metrics` (plan decision 17, Section 7.3). Planned namespaces, not yet declared: SafeAgents.Power, SafeAgents.Steerability, SafeAgents.CIRL. | A formula in `<Strand>/Metrics` is a candidate until a characterisation selects it. Not `Candidates`; not `Measures` (measure theory). |
| `Models` | The library of every type of model other than the event game form, with the constructions that relate it to the event game form, and of the model-like data that metrics read: goals, the humans' policy models, domains, operations on models; planned also views, hierarchies and the models of AI players (plan decision 17, Section 7.3). | The event game form itself stays in the core, in `Core/Fin` (the user, 3 December 2026). A folder of the Lake library `SafeAgents`, not a Lake library of its own. |
| domain | A class of models, each with the data the metric reads (goal sets, policy models), for which axioms and theorems are stated; that an axiom's operation does not lead out of it is a statement to be proved (plan Section 4.7, decision 16). | The term of social choice theory (the admissible profiles), in the same sense. The set on which a function is defined is not called its domain here: say "defined on", or name the set. |
| abstract object | A level of a metric as a function of models, without a formula; axioms are predicates on it (plan decision 16). | Not "metric": a metric has a formula. |
| candidate | A formula for a metric that no characterisation has selected; a row of a verdict matrix (plan decision 16). | Not "the metric" or "the definition" before a characterisation or the user's choice. |
| event | A maximal run of consecutive moves whose last move, and no earlier one, carries waypoint flag 1 (plan 4.2; D12). | A single move: say "move"; e ∈ E stays "event type", the type of a move. A set of outcomes (responsibility material; `Responsibility.Event`): "undesired outcome set". GameTheory `StepEvent`: "transition"; its reach events: "set of histories". |
| move | One mover acts. Stages: the draw of holding time, event type e and pre-event state y; the owner's action a; the landing in x′. Lean `Move`. | A tree edge (`Responsibility.Step`): "step of a tree". A joint step of all active players (GameTheory): "joint step". "Micro-step" of an early design document is retired. |
| sub-move | A move with holding time zero and waypoint flag 0 (Lean property `InstantSubmoves`). | The first move of an event with positive holding time, and the last move (flag 1), have no name yet. Open (D12). |
| waypoint, waypoint flag | Waypoint: the landing state of a move whose flag is 1. Flag: the Boolean `wp` on moves. | The flag belongs to moves, not to nodes of an embedded tree. |
| landing kernel | L_e(y, a, dx′): the law of the state x′ after a move, given pre-event state y and action a; Lean `land`; rate-free. | "Post-event transition kernel" is the synonym given once in the glossary; it misnames a move that ends no event and is not used elsewhere. "Pre-event state" and "pre-event kernel" are kept. |
| menu, label | Menu: the actions available as a function of event type and owner's information state (`menu`, `menuAt`). Label: the pair (event type, information state) (`GameSig.Label`); it determines mover and menu, and a policy reads it (D3). | "Availability set per state" (replaced). In a tree: label of the library (`Sig.Y`), information set = nodes with one label. |
| mover, player, agent | Mover: whoever acts in a move; of kind player, chance or ambiguity agent (`Kind`). Player: AI or non-AI player; this is H&H's "agent". | "Agent" is not used for chance or ambiguity. "Robot", "human", "overseer" only where a formula of the EMPO paper or the steerability note is quoted. "amb" and "micro-state" are retired. |
| group, fleet, entity | Group: a finite set of players assessed or acting together (`Responsibility.Group`). | Fleet: a set of robots (steerability). Entity: a player of a coarse level standing for several individuals. "Coalition" only as a synonym of group; GameTheory's `CoalitionalGame` is unrelated. |
| information map, state | Information map b_i : X → B; information state b_i(x) (plan 4.3). | Information set (H&H): nodes of a tree with one label. GameTheory `InfoState`, `InfoSet`. |
| outcome | A terminal history of a rooted model, or its label; an element of `O` in the tree view. | Landing region of an event: "landing state". What chance selects: "draw". Observation (active inference): "observation". Terminal states (EMPO paper): "terminal state". Outcome set of a policy (nested-model drafts): "attainable set". |
| path, history, position | Path: the sequence of moves of one play, with the actions taken; path law: its distribution; history: a finite initial part of a path (plan 4.2). | `Responsibility.Path` is a position (node) of a tree: "position". H&H's history (ancestors of a node): "ancestors". GameTheory `Trace`, `History`. |
| policy, strategy, profile | Policy: a behavioural rule π_i(da given e, b); policy profile: one policy per mover (Lean `Profile`). Strategy: pure, in trees (plan 4.3). | `Responsibility.Profile` and GameTheory `Policy` are pure: "pure profile", "pure policy". Rule that also writes memory: "decision rule". Action profile, goal profile (EMPO): by those words. |
| scenario | H&H only: the others' pure choices, the resolution of ambiguity and the true node (plan 4.3). | A candidate model: "model hypothesis" ϑ. The dynamic-consistency note's "world": "model hypothesis". |
| option | A temporally extended action (plan 4.6). | A candidate in a vote: "candidate". Lean's `Option` only in code font. "Framework options A to G" of design documents: "alternative". |
| guarantee, ceiling, bracket | Bracket: a pair (lower bound, upper bound) of one named quantity, given continuation values; guarantee = minimum, ceiling = maximum over the unresolved choices, with no attitude attached (plan 4.4; D15). Brackets are computed, not stored. | The words "pessimistic" and "optimistic" are not names of bounds (for a harmful quantity the lower bound is the best case). H&H's guaranteed likelihood γ is not a bracket end: "guaranteed likelihood". Aspiration paper's "guarantee": "fulfilment in expectation". |
| prior | A distribution later updated by conditioning. | A-priori polytope of the nested-model drafts: "a-priori enclosure". Preference prior: "preference distribution". Prior weight on an action: "base weight". |
| world-model updating | Umbrella for belief updating (a filter, Bayesian or credal) and model revision (refinement, or new variables and event types) (plan 4.3). | A tree is called a tree; "world model" is a model held by an agent or the analyst's reference model. |
| stochastic game form | The EMPO paper's finite acyclic form with terminal states and without utilities. The framework's own object is the event game form (`EventGameForm`). | GameTheory's `Stochastic.Game` is non-terminating with stage utilities: named in full; bridges target `FOSG.Game`, never `Stochastic.Game` (plan 4.7). Steerability: "strategic form", "layered model". |
| aggregation, lumping, exact | Merging states into cells; exact under "unresolvability" (cell averages) or "strong lumpability" (pointwise) (plan 4.4). "Exact" is said of a reduction, per metric. | "Lumpable" without qualifier is not used. Exact arithmetic: "exact (over ℚ)". Exact conditional probabilities: "Bayes posterior". |
| recall | Three separate predicates: no absent-mindedness (`NoAbsentMindedness`), perfect recall at decision points (`PerfectRecall`), perfect group recall (`GTree.PerfectGroupRecall`) (plan 4.3; D8). | GameTheory's `PerfectRecall` is the form at all histories; its decision-point form is `DecisionRecall`. See Section 6, item 4. |
| rectangular ambiguity, resolution | Rectangular: ambiguity resolved separately at each ambiguity move ("per state", "per state-action pair", "per history" where it matters). Resolution: a policy of the ambiguity agent (plan 4.3; B6). | `Responsibility.Res`: "resolution per node". Selection ω (nested-model drafts): "selection". |
| goal, reach goal, trajectory goal, prevention goal | Goal label with a meaning map. Reach goal: a set of states, attained at the first visit. Trajectory goal: a finite sequence of landing states of consecutive events, possibly empty. Trajectory prevention goal: a finite sequence of action cells (plan 4.5; D18). | The short steerability paper's "trajectory goal" is the prevention goal: not used. "Prevention goal" does not mean "prevent the sequence". |
| qualified words | Likelihood: "likelihood of the undesired outcome set", "observation likelihood". Undesired outcome set: ε of the responsibility strand (plan 4.4; D14). Ambiguity: uncertainty without probabilities. Power: the EMPO paper's human power. Normalised: "normalised scale" (question B1), "total mass one", "(Norm)". | Likelihood ratio; the paper's and library's "event"; "risk taken" (H&H), "risk term", "ambiguity term" (expected free energy); voting, robot, veto power and steering capability carry their qualifier; GameTheory's "power index" is unrelated. |
| cell | A block of a partition of the states. | Steerability: "action cell" or "behaviour cell". |
| aiming map | An argument of the trajectory count: for each target and each label of the human, a policy (plan 4.3; B5). Lean `AimPolicy`. | Neither a new primitive nor only a derived object. |
| goal weight, goal-averaging measure | Goal weight: weight of a goal label in sums over goals (`GoalSpec.weight`). Goal-averaging measure: the explicit model datum with which other humans' policies are averaged (C1); in the trial `PowerData.avg`, one measure per human and state. | The EMPO paper has no such averages. |
| metric | A function of states or histories that the framework computes. | The aspiration paper's "evaluation metric", with "immediate contribution" (Delta) and "total". |
| commitment, binding | Commitment: a state component that restricts availability. Binding: replacing the actual policy at given states. | "Constraint" names the states at which it holds. |
| aspiration | A non-empty convex set of target values for expected totals; the rule "fulfils" it at the state where it is given (plan 4.4). | "Keeps inside" would suggest an invariant over time: not used. |
| opened, closed | A mover is opened if its moves stay decisions, closed if its policy is plugged in (plan 4.3). Lean: the argument `opened : S.M → Bool` of the tree view. | |
| view, bridge | View: a construction inside the library that maps a model to another representation. Bridge: a theorem linking the library to another formalisation (plan 4.6, 4.7; A2). | Early design documents say "view" for what the plan calls bridge. |
| transfer lemma | A value commutes with field embeddings (plan 4.7). | "Cast lemma" in the responsibility library (`RF.IsCast`): stays in its names. |
| level, extension point | Level: one model of a hierarchy. Extension point: a place where theories attach without changing the core. | "Component" of the nested-model drafts; "hook" is retired. |
| group-information model | A parameter of the tree view: which positions a group cannot tell apart; default `ownerInfo`, alternative `groupRecall` (plan 4.3; C7). | "Product of its members' information maps" is neither. |
| names of this framework | U_h(·, g_h) (goal reward); GAC, IP, PP, TP, LP; weight axioms (W1), (W2); "power-law policy" (the dynamic-consistency note's name for the paper's Boltzmann policy in Q_r); trajectory count V_h (plan 4.4; not the paper's I_h). | The EMPO paper has neither the goal reward nor the abbreviations. X_h (dynamic-consistency note) clashes with X. |

## 3. Symbols that clash

The column "Keeps it" gives the meaning the letter has in framework text. All other meanings stay in
the documents and modules of their own strand; in framework text they are written as the last
column says. Sources are named by their short names above.

| Symbol | Keeps it | Other uses (source); written instead |
|---|---|---|
| K, 𝕂, k | K: kernel of V = c + KV (plan 4.4). Field: K or 𝕂 (Section 1, item 4). Lean: `K` field, `k` kernel. | Count kernel K, eliminated K̃ (trajectory-power note); number of waiting steps (dynamic-consistency note): "lead-up". GameTheory writes the field 𝕜. |
| X, V_h | X: state space. | X_h as a count and X_t (dynamic-consistency note): V_h, or the sum written out. |
| Y, Z, y | Y, Z: retained and eliminated states; y: pre-event state. | Y_τ; Z for continuous variables: lower case z(x). Z(v) scenarios (H&H); `Y` label type (library). |
| N | N: set of movers. | Number of terms; evidence function; voters; goal sums N_e. |
| H, h | h: a non-AI player; H (ℋ in EMPO formulas): the set. | H(v) history (H&H); entropy: written out. |
| R, r | R: AI players; r: the robot (EMPO paper). | R^ω, the per-rate kernel: `pre`, pre^ω. Rank r: "rank", `rank`. Responsibility functions: `RF`. 𝓡: robots (steerability). |
| S, s, 𝒮 | 𝒮, s: the EMPO paper's states only; framework states are x ∈ X. | Steerabilities S_r: by role. Cells of a partition: open (Section 6). `S : Sig` (library). |
| T, t | T: the EMPO paper's trajectory-specific power. Event times t_n. | Horizon, remaining steps: written out. 𝒯 tree (H&H); `T : GTree` (library). |
| L, ℓ | L: the EMPO paper's long-term power (LP in prose). | L_e landing kernel: `land`. "choice L1" (Section 4.3). Likelihood ℓ, threshold: written out. |
| I, P | I_h: individual power; P: present aggregate power. | Set of agents: N (`I` in the library only). Identity matrix: 1. Path laws: ℙ (proposed). Predecessor (H&H). |
| C, c | C_h^{g_h}: goal-attainment capability; c: immediate contribution (constant of V = c + KV). | Cells of actions: "action cell". Consequence function (H&H). |
| U, u | u_h: utility function (assistance games). U_h: framework goal reward. | U undesired option (H&H); belief update; time index u stays in EMPO formulas. |
| O, o | O: outcome type of the tree view. | O^ω occupation kernel: `occ`, occ^ω. Owner map: `owner`. |
| B, b | B: information states; b_i: information maps. | B(v) branch (H&H); behaviours B_r (steerability): by role. |
| V, v | V: value of a linear system; 𝒱(x): feasibility set. | V nodes (H&H); veto power V_h: by name. |
| W | W(p): the trajectory-power note's weight function. | Brownian motion; labels (W1), (W2): Section 4.3. |
| G, g | 𝒢_h, g: goals; 𝔊: the event game form; G: a group. | Expected free energy: EFE. G = (I − K)^(−1). Cells G_r of robot r. |
| F, f | None in the core. | Fleet aggregate F and variant F⁰ (steerability note, plan 4.4). |
| M, m | m_i: memory of player i. | Lean `GameSig.M` (movers) clashes with ℳ, M of the aspiration paper and the nested-model drafts: open (Section 6). |
| Q | Q_r: the EMPO paper's action value. | Per-rate event kernel Q^ω: not used. |
| A, a | A_e(b): menu (Lean `menu`); a: action. | Target sets: "target set". Labels A to G: alternatives, assumptions, extension points. |
| E, e | E: event types, e ∈ E. | Expectation: 𝔼. Aspirations ℰ, never E_t. Exponent −1/ζ′: written out. Euler's number. |
| q | None bare. | Hit probability, discounted hitting function, prevention capability, belief: by role. |
| p, p₀, w | p₀: the trajectory-power note's precision (measurable layer); w : X → K: finite-layer weight. | Weight on a policy, selection probability. |
| γ, Γ | γ_h, γ_r: the EMPO paper's discount factors. | H&H's guaranteed likelihood: "guaranteed likelihood", `Responsibility.gamma`. Game form Γ: 𝔊. |
| ζ | The EMPO paper's exponent. | H&H's scenario ζ = (τ, r): "(τ, r)" or words. The steerability note's ζ′ keeps its prime. Worst clash of the two mature sources. |
| ξ, η, β | The EMPO paper's inequality aversions ξ, η and degrees of maximisation β_r, β_h. | Whether ξ, η keep their letters under normalisation: open (B1). Softmin parameter; GameTheory's discount factor β. |
| ρ | The EMPO paper's uncertainty aversion. | H&H's risk taken: "risk taken", `Responsibility.rho`. Tracing map; reliability of a stop command. |
| λ | λ_e, λ_∂: event intensities and terminal hazard. | EMPO scale constant: "scale constant". H&H's worst-case likelihood: `Responsibility.lam`. |
| μ | A measure. | H&H's minimax likelihood: `Responsibility.mu`. |
| ω | ω: discount rate (Lean type `Rate`, variable `ω`). | H&H's optimum; steerability requirement; selection. |
| ν, δ | None. | Event rates ν_e (trajectory-power note): λ_e. Discount rates δ_h (dynamic-consistency note): ω. Fault and spoilage rates. |
| π, Π | π_i, π: policy and policy profile (Lean `Profile`, variable `π`). | H&H's prospect: "outcome distribution". Aspiration paper's memory-based policy: decision rule. |
| σ, Σ | None in the core. | Pure profile, aiming map, successor distribution, entry distribution: by those words. |
| τ | τ: holding time. | Others' strategy (library); trajectory goal; exit map. |
| κ | κ: pre-event kernel of the measurable layer; finite layer `pre`. | κ = 1/ζ′ (steerability note). |
| ε | ε: undesired outcome set, in the responsibility strand only. | Mistake rate (EMPO paper). |
| Ψ, ψ | Ψ: the importance measure on states. | Path probability ψ (H&H). |
| ϑ, Θ | ϑ: model hypothesis. | θ in the trajectory-power note. |
| Δ | Δ(·): set of distributions; Δt: step length. | "Delta" in the aspiration paper: "immediate contribution". |
| primes | On parameters: the steerability note. | Normalised EMPO quantities need another mark if adopted (B1). |

Abbreviations: GAC, IP, PP, TP, LP name the EMPO metrics in prose (the paper's text uses C_h^{g_h},
I_h, P, T, L); EFE is expected free energy; NAMDP and "credal MDP" name the drafts' object only.

## 4. Lean naming rules

### 4.1 General

1. **Root namespace** `SafeAgents` (the library of `lakefile.toml`). Every framework declaration
   lives under it; the sketch uses `SafeAgents` and, for its toy model, `SafeAgents.Toy`.
2. **`K` is the scalar field** and nothing else. The lakefile sets `autoImplicit = false`, so every
   `K` is bound explicitly. Kernels are `k`, constants `c`, discount rates `ω`.
3. **A literature name keeps its meaning; a modified version gets a new name**, recorded here
   (plan Section 8.1, rule 5).
4. **Propositions are the reference; a Boolean checker has a suffix `B` and an agreement lemma**
   `…B_iff` (plan Section 8.1, rule 2): `wfB` with `WF`, `legalB` with `Legal`,
   `isProbB` with `IsProb`, `noAbsentMindednessB` with `NoAbsentMindedness`,
   `rankDecreasingB` with `RankDecreasing`. The responsibility library has the same pattern
   (`GTree.wfB`, `GTree.WF`); there the checker is the definition and the proposition is
   `wfB = true`, while the framework defines the proposition first.
5. **Laws are predicates on data** (L7): non-negativity, `IsProb`, `IsSubProb`, `WF`, `Legal`,
   stated with `FinDist.Charges` ("listed with a non-zero weight").
6. **British spelling** in names and documents. Names of other libraries are quoted unchanged
   (`BehavioralPolicy`, `normalizedDiscountedSum`).
7. **Reserved words.** A later Lean release reserves `recall`; recall predicates are called
   `PerfectRecall`, never `recall`. Not tested with the pinned toolchain (Lean `v4.36.0`).

### 4.2 The responsibility library

1. Lake package `responsibility`; library and namespace `Responsibility`. Single modules are
   imported, never the root file (plan Section 8.6, rule 24).
2. Framework files use qualified names (`Responsibility.GTree`) and never open the namespace
   `Responsibility` at file level. Opening it makes `Group` and `Path` ambiguous with Mathlib's
   names (measured; plan Section 8.6, rule 25) and would collide with likely framework names.
3. Aliases are listed here when they are introduced. None exists yet; they are added only after a
   check of how the pretty-printer and the declaration browser show them (plan Section 8.6).
4. The library's names are not renamed from the framework side. A rename, if unavoidable, is one
   scripted batch and is recorded here (plan Section 8.6, rule 27).

Library names that are safe only while the namespace is closed, and the framework word:

| Library name | Hazard if `Responsibility` is opened | Framework word |
|---|---|---|
| `Group` | Mathlib's `Group` | group |
| `Path` | Mathlib's `Path` | position |
| `Profile` | the framework's `SafeAgents.Profile` (a policy profile) and GameTheory's `Profile` | pure profile |
| `Event` | likely framework name; "event" means something else (Section 2) | undesired outcome set |
| `Step` | likely framework name | step of a tree |
| `Res`, `Sig`, `Ix`, `OwnerMap` | none found | resolution per node; signature; index shape; owner map |
| `gamma`, `lam`, `mu`, `rho`, `drho`, `influence` | letters of EMPO's γ_h, γ_r, ρ and the plan's λ, μ | guaranteed, worst-case and minimax likelihood; risk taken; influence |
| `like`, `likeAt` | none | likelihood of the undesired outcome set |
| `lmin`, `lmax` | return 0 on the empty list | for new statements use `Finset.inf'`, `Finset.sup'` |

### 4.3 Labels that clash

Labels are never used bare in framework text; each carries the name of its document. None is a Lean
name.

| Label | First meaning | Other meanings | Write |
|---|---|---|---|
| (W1), (W2) | weight axioms of the trajectory-power note | well-formedness conditions of trees in the library's text; its (W2) is "no label twice on a path" | "weight axiom (W1)"; "tree condition (W2)", in Lean `GTree.WF` |
| L1 to L5 | the EMPO paper's axioms on long-term power | L1 to L17, the representation choices of plan Section 6.2 | "axiom (L1)"; "choice L1" |
| C1 to C6, I1 to I7, P0 to P8, T1 to T8 | the EMPO paper's axioms | further (C7), (C8) in the trajectory-power note | "axiom (C1)"; "(C7) of the trajectory-power note" |
| R1 to R12 | requirements of plan Section 9.6 | (R), an axiom of the trajectory-power note; R_e, R^ω | "requirement R7" |
| A, B | extension points A and B (plan Section 5.11) | Assumptions A to C of the trajectory-power note | "extension point A"; "Assumption A of the trajectory-power note" |
| (sC…), (sI…), (sP…) | axioms of the steerability note | the EMPO paper's (C…), (I…), (P…) | keep the prefix s |
| variant 0 to 4 | H&H's variants | | "variant 0 of Heitzig and Hiller" |

### 4.4 GameTheory

- Package, library and namespace are `GameTheory`; `GameTheory.Math` is a second library without
  game definitions (Gershuni n.d.).
- Its `PMF` namespace (`ofSimplex`) is not Mathlib's `PMF`; it opens a namespace `PMF` of its own.
- The EMPO paper's stochastic game form corresponds to `FOSG.Game` or `ExecutionProtocol`, never
  to `Stochastic.Game` (plan Section 4.7).
- GameTheory's `Policy` is pure; its `BehavioralPolicy` is the plan's policy. Its `Option` in
  joint actions is Lean's type. "Coalition" (`CoalitionalGame`), "power index" and `RobustWelfare`
  are unrelated to the plan's group, power and robust values.

## 5. Names from the literature and their Lean names

### 5.1 The core, as in the compiled sketch

All names are in namespace `SafeAgents`. "Sketch" means the library `SafeAgents/` (since Stage 1)
or, for the tree view, `Trial/CoreSketch/Views.lean`; the sketch's module in brackets.

| Name in the literature (source) | Lean name | Status |
|---|---|---|
| root of the library | namespace `SafeAgents` | exists (sketch) |
| generic ordered field (plan 4.7) | type parameter `K`; classes are given per lemma | exists (sketch), a variable |
| finite measure and kernel on the reference layer (L1) | `Meas K α := α →₀ K`; `Kern K α β` [Meas] | exists (sketch) |
| finite distribution as data; kernel as data (L1) | `FinDist K α` (field `entries`); `FinKernel K α β` [Dist] | exists (sketch) |
| the denotation of a weighted list | `FinDist.toFinsupp` | exists (sketch) |
| "listed with a non-zero weight" | `FinDist.Charges` | exists (sketch) |
| expectation 𝔼, mass, bind, map | `Meas.expect`, `Meas.mass`, `Meas.bind`, `Meas.map`; the same in `FinDist`; `FinDist.pure`, `reweight` | exists (sketch) |
| laws of a distribution: non-negative, total mass one, at most one | `NonNeg`, `IsProb`, `IsSubProb` (in `Meas` and `FinDist`); checkers `nonNegB`, `isProbB`, `isSubProbB` | exists (sketch) |
| change of scalar field, transfer lemma | `Meas.mapK`, `FinDist.mapK`, `EventGameForm.mapK`, `Profile.mapK`, `linSolve_mapK` | exists (sketch) |
| enumeration of a type (L13) | class `Enum` (`elems`) | exists (sketch) |
| solution of V = c + KV on a rank | `linSolve rank c k`, `linStep`, `RankDecreasing`; recursion `rankFix`, `RankLocal` [Linear] | exists (sketch) |
| elimination; lumping | `elimKernel`, `elimConst`, `elimination`; `linSolve_lump` [Linear] | exists (sketch) |
| table evaluator and its agreement lemma (L15) | `tableValue`, `tableValue_eq`, `ReadsBelow`, `linTable`, `linClosedB` [Eval] | exists (sketch) |
| movers N | field `GameSig.M` | exists (sketch); the letter is open (Section 6) |
| kind of a mover | `Kind` with `player`, `chance`, `ambiguity`; `GameSig.kind` | exists (sketch) |
| event types E; owner o(e) | fields `GameSig.E`, `GameSig.owner` | exists (sketch) |
| information states B_i | field `GameSig.B`; one type for all movers | exists (sketch) |
| actions; menu A_e(b) | fields `GameSig.A`, `GameSig.menu`; `EventGameForm.menuAt` | exists (sketch) |
| label (e, b); mover of a label | `GameSig.Label`, `GameSig.mover`; `EventGameForm.label`, `labelOf` | exists (sketch) |
| information map b_i | field `EventGameForm.info`; `infoAt` | exists (sketch) |
| event game form 𝔊 (finite layer); signature | `EventGameForm S X Rate K`; `GameSig` | exists (sketch) |
| states X; discount rates | type parameters `X`, `Rate` | exists (sketch), variables |
| pre-event kernel R⁰ | field `EventGameForm.pre` | exists (sketch) |
| discount weight d^ω; discounted pre-event kernel R^ω | field `disc`; `EventGameForm.preAt` | exists (sketch) |
| occupation kernel O^ω | field `EventGameForm.occ` | exists (sketch) |
| landing kernel L_e | field `EventGameForm.land` | exists (sketch) |
| waypoint flag wp(e, y) | field `EventGameForm.wp` | exists (sketch) |
| rank; terminal state | field `EventGameForm.rank`, law `RankLaw`; `EventGameForm.isTerminal` | exists (sketch) |
| move: source, type, pre-event state, action, landing | `Move` (`src`, `e`, `y`, `a`, `dst`); `IsMove`, `moves` | exists (sketch) |
| history; the histories of given length | `IsHistory`, `histories`, `mem_histories` | exists (sketch) |
| well-formed game form | `EventGameForm.WF`; `wfB`, `wfB_iff` | exists (sketch) |
| label condition (no absent-mindedness) | `NoAbsentMindedness`, `noAbsentMindednessB_iff` | exists (sketch) |
| perfect recall at decision points | `PerfectRecall` (individual); the group form is not in the sketch | exists (sketch) / planned |
| tree-shaped; instantaneous sub-moves; waypoint before end | `TreeShaped`; `InstantSubmoves`; `WaypointBeforeEnd` | exists (sketch) |
| ambiguity resolved per true state (question 3, B6) | `AmbiguityObservesState` | exists (sketch) |
| policy profile | `Profile S K` (a function of labels to `FinDist K A`) | exists (sketch) |
| policy of one mover | no type of its own; the part of a `Profile` at that mover's labels | planned (open) |
| pure profile; replace one mover's or a group's policy | `Profile.pure`, `IsPure`; `Profile.update`, `updateGroup` | exists (sketch) |
| legal profile; menu condition | `Profile.Legal`, `legalB`; `OnMenu`; `exists_legal` | exists (sketch) |
| decision rule with memory | `GameSig.withMemory` (the policy side only) | exists (sketch) / planned |
| closing a model: move law, step, path law | `moveLaw`, `moveLawAt`, `step`, `stepAt`, `pathLaw`, `pathLawFrom` | exists (sketch) |
| reach probability of a prefix | `prefixMass`, `pathWeight`, `PrefixWeightAgrees` (stated) | exists (sketch) |
| stages of a move; recursion on the rank | `Staged` (`draw`, `act`, `land`), `Staged.value`, `Staged.Local` | exists (sketch) |
| linear metric on a game form | `Staged.linear`, `linConst`, `linKernel`, `linValue` | exists (sketch) |
| minimum or maximum over a mover's actions | `Staged.withChoice`; `gacMinOver`, `gacMaxOver` | exists (sketch) |
| set-valued recursion (extension point B) | `EventGameForm.hullStaged`, `FinDist.setSum` [Views] | exists (sketch) |
| continuation value at a terminal state | argument `cont : X → K` of the metrics; no structure | planned (a structure) |
| goal label with meaning and weight | `GoalSpec Γ X K` (`meaning`, `weight`); `Meaning` (`reach`, `waypoints`) | exists (sketch) |
| goal-conditioned policy; aiming map | `GoalPolicy` (one profile per goal label); `AimPolicy` (one per next target) | exists (sketch) |
| goal-attainment capability of a reach goal; first hit | `EventGameForm.gac`, `hit`, `gacBelow`; `gac_eq_paper` [Metric] | exists (sketch) |
| capability of a trajectory goal | `EventGameForm.seqCap`, `seqKernel`; `capability` (by meaning) | exists (sketch) |
| actual goal g_h(x) | none | planned |
| the data that the power metrics read: humans, AI players, goal labels 𝒢_h, goal weights, goal-averaging measure, weight w on states, goal-conditioned policies | `PowerData` with the fields `humans`, `ai`, `goals`, `spec`, `avg`, `stateWeight`, `pol`; its laws `PowerData.WF`; the flat case `PowerData.Flat`; `PowerData.AvgReadsInfo` (`Trial/Power/Data.lean`) | exists (trial, task 2.1 (a)) |
| legality of one mover's part of a profile | `Profile.LegalFor`; `Profile.Legal.legalFor`, `Profile.Legal.update` (`Trial/Power/Data.lean`) | exists (trial, task 2.1 (a), added in (b)) |
| event (a maximal run of moves that ends with a waypoint move): its kernel, the kernel of the waypoint chain | `EventGameForm.nextWaypointAt`; `nextWaypointAt_eq` (`Trial/Power/Waypoints.lean`) | exists (trial, task 2.1 (b)) |
| the EMPO paper's stochastic game form Γ; 𝒮^⊤, 𝒜_r(s), 𝒜_h(s), T(s′ \| s, a); s′ ∼ T(s, π) | `SyncForm` with the fields `terminal`, `robotMenu`, `humanMenu`, `trans`, `rank` (no time and no discount factor); a joint action of the humans, `SyncForm.JointAction`; its laws `SyncForm.WF`; `SyncForm.stepLaw` (`Trial/Power/Sync.lean`) | exists (trial, task 2.1 (b), amended in (c)) |
| the paper's model: Γ with the goal sets 𝒢_h and the policies π_h(s, g_h); coverage (G1) | `SyncModel` with the fields `goals`, `target`, `humanPol`; `SyncModel.WF` with the clause `coverage` (`Trial/Power/Sync.lean`) | exists (trial, task 2.1 (b)) |
| the paper's game form as an event game form (the synchronous special case) | `SyncForm.sig`, `SyncForm.toGame` (its arguments `factor` and `mass` are the time model that the interpretation gives the image, not parts of a model and not parameters of the domain), `SyncForm.toProfile`, `SyncModel.toPowerData`; `SyncMover`, `SyncAct`, `SyncState` (`Trial/Power/Sync.lean`) | exists (trial, task 2.1 (b), amended in (c)) |
| the first domain (decision 16), as a predicate; it has no discount factor and does not constrain the discount weights and the occupation kernel of its members (the user's ruling, 3 December 2026) | `IsSync G D r stage`, `InSyncDomain G D` (`Trial/Power/Sync.lean`) | exists (trial, task 2.1 (b), amended in (c) and by the ruling); the choice between predicate and type is made at Checkpoint 2 |
| the levels of the power metrics and the trajectory count as abstract objects (decision 16), on the models of the first domain as a type | `SyncGACObject`, `SyncIPObject`, `SyncCountObject`, `SyncPPObject`, `SyncTPObject`, `SyncLPObject`, each with the field `val` (`Trial/Power/Objects.lean`) | exists (trial, task 2.1 (c)) |
| the same, on event game forms with the data of `PowerData`: the signatures for event game forms in general, and the objects of the first domain as a predicate | `GACObject`, `IPObject`, `CountObject`, `PPObject`, `TPObject`, `LPObject`, each with the field `val` (`Trial/Power/Objects.lean`) | exists (trial, task 2.1 (c)) |
| adding a goal ((I4)); adding a human ((P4), as a bystander); a deterministic step before a state (the footnote of (I6)) | on a `SyncModel`: `SyncModel.addGoal`, `SyncModel.addHuman`, `SyncModel.delay` with `delayPolicy`; `addGoal_wf`, `delay_form_wf`, `delay_not_wf` (the delay leads out of the first domain); on the data: `PowerData.addGoal` with `IsSync.addGoal` (`Trial/Power/Operations.lean`) | exists (trial, task 2.1 (d)) |
| the independent product Γ¹ × Γ² of game forms, policies and goals ((I7), (P8), (T8), (L5)): synchronous, conjunction "both at the same time"; a partial operation, considered for components with the same time horizon (the user's ruling, 3 December 2026) | on `SyncModel`s: `SyncModel.prod`, `SyncModel.prodPolicy`; `prod_wf`, `prod_stepLaw`. On event game forms: `GameSig.prod`, `Profile.prod`, `EventGameForm.syncProd`, `syncProdStage`, `PowerData.prod`; `IsSync.prod`, `IsSync.prod_nextWaypointAt`. The law of a pair of independent draws: `FinDist.prod` (`Trial/Power/Operations.lean`) | exists (trial, task 2.1 (d)); the other readings of the product are named in Section 6.4 of `notes/power-axiomatics.md` and not defined |
| the time horizon of a model: the number of steps that remain (all plays from a state have the same length); "one-shot" is horizon 1 | `SyncForm.HasHorizon F T` with `SyncModel.prod_hasHorizon`, `prod_horizon_eq`, `prod_terminal_eq`; on event game forms with a stage map, `EventGameForm.HasHorizon G stage T` with `IsSync.prod_hasHorizon`, `IsSync.prod_horizon_eq`; helpers `SyncModel.prod_jointAction`, `EventGameForm.syncProd_isMove`, `EventGameForm.syncProd_isTerminal`, `FinDist.Charges.of_prod` (`Trial/Power/Operations.lean`) | exists (trial, task 2.1 (d)); all proved |
| Assumption A of the trajectory-power note (precision): "landing probability at most the weight" | `EventGameForm.LandingBound`; `landingBound_one` (`Trial/Power/Data.lean`) | exists (trial, task 2.1 (a)) |
| the aiming map induced by a goal-conditioned policy; the uniform distribution on a list | `GoalPolicy.aimVia`; `FinDist.uniformOn` (`Trial/Power/Data.lean`) | exists (trial, task 2.1 (a)) |
| tree view (extensive-form view) | `EventGameForm.treeView`, `unfold`, `occLabels`; statements `TreeViewWF`, `TreeViewLeaves` | exists (sketch) |
| target of the tree view (copy of the library's types) | `TreeTarget.Ix`, `Sig`, `GTree`, `GTree.wfB` | exists (sketch), a temporary copy |
| data for the GameTheory bridge | `EventGameForm.GTState`, `gtActive`, `gtAvailable`, `gtTerminal`, `gtStepDraw`, `gtStepLand`, `gtActionLaw`, `gtStepLaw`, `gtObserve`, `gtMenu`, `gtRank`; the compilation `toExecution`, `toSignals`, `toInformation`, `toFOSG`, `toBehavioral` (`Trial/GameTheoryBridge.lean`) | exists (trial, task 2.14), compiled against GameTheory |
| bridges to Mathlib | `Meas.toStdSimplex`, `FinDist.toStdSimplex`, `Meas.toPMF` [Bridges] | exists (sketch) |

The sketch's module names are not kept in Stage 1; the layout is plan Section 7.3.

Added in Stage 1 (all exist):

| Notion (source) | Lean name |
|---|---|
| unresolvability (trajectory-power note, Assumption C; plan task 1.6) | `Unresolvable` [Linear] |
| aggregated constant and kernel; Lemma 14; one-sided bound (step of Proposition 20) | `aggConst`, `aggKernel`; `aggregation`; `aggregation_le` [Linear] |
| truncation as elimination, with continuation values | `truncation`, `linSolve_restrictTo_closed` [Linear] |
| powers of a kernel; the cut after n events with continuation values u | `kPow`; `cutSolve c k u n` [Linear] |
| exact error, geometric bound, drift bounds of the event cut (task 1.10) | `cutSolve_error`, `cutSolve_abs_error_range`, `cutSolve_le_of_drift`, `cutSolve_tail_le` [Linear] |
| reachable states, listed once each; sorted by decreasing rank | `reach`, `reachSorted` [Eval]; for a game form `succStates`, `reachableStates` [Fin] |
| closed kernel at a rate is a sub-probability | `EventGameForm.stepAt_isSubProb` [Fin] |
| deviation lemma (kernel level) | `EventGameForm.stepAt_updateGroup`, `step_update` [Fin] |
| soundness and completeness of the path law | `EventGameForm.pathLaw_sound`, `charges_pathLawFrom_iff` [Fin] |
| real `PMF` with an added absorbing point; closed kernel as a `PMF` kernel | `Meas.toPMFOption`, `Meas.toPMFKernel`, `EventGameForm.stepAtPMF` [Bridges] |
| transfer lemmas | the suffix `_mapK` (`…_mapK_iff` for laws, which need a strictly monotone φ) |

### 5.2 Names of the responsibility library, reused (not declared again)

| H&H | Library name | Framework word | Status |
|---|---|---|---|
| tree | `Responsibility.GTree S O K` | tree | exists (library) |
| information sets, action sets | `Sig`, `Sig.Y`, `Sig.Act` | signature; label | exists (library) |
| nodes of an agent | `OwnerMap S I` | owner map | exists (library) |
| group | `Group I` | group | exists (library) |
| event ε | `Event O` | undesired outcome set | exists (library) |
| node; edge | `Path T`; `Step t` | position; step of a tree | exists (library) |
| strategy; ambiguity part of a scenario | `Profile S`; `Res T` | pure profile; resolution per node | exists (library) |
| information of a group | `InfoModel`, `ownerInfo`, `groupRecall` | group-information model | exists (library) |
| likelihood | `like`, `likeAt` | likelihood of the undesired outcome set | exists (library) |
| γ, λ, μ, ρ, Δρ, influence | `gamma`, `lam`, `mu`, `rho`, `drho`, `influence` | guaranteed, worst-case, minimax likelihood; risk taken | exists (library) |
| responsibility functions | `RF K`, with a backward and a forward function | responsibility function | exists (library) |
| variants 0 to 4 and further measures | by H&H's variant number in text | "variant k of Heitzig and Hiller" | exists (library) |
| conditions on a tree | `GTree.WF`, `GTree.wfB` | well-formed tree | exists (library) |
| recall; no unary node; no edge of probability zero | `GTree.PerfectGroupRecall`, `GTree.NoUnary`, `GTree.PosProb` | perfect group recall | exists (library) |
| cast along a field embedding | `GTree.mapP`, `RF.IsCast` | transfer lemma (framework word) | exists (library) |

### 5.3 Names fixed elsewhere, or planned

| Notion | Lean name | Status |
|---|---|---|
| bridge theorems to GameTheory | a Lake library of its own (plan Section 7.3, `Bridges/GameTheory`) | planned (A2) |
| files that import `Responsibility.*` | a Lake library of its own; no name yet | planned (A1 answered) |
| established theorems used as named hypotheses (rule 8a) | `Axiomatics/Classical`, one `def … : Prop` each, named after the theorem (for example `VNMTheorem`, `DebreuSeparability`), with its source; listed here with the theorems that use them | planned (decision 15) |
| representation results Q1 to Q3 (task 3.8) | candidates `QuasiArithRep`, `InvariantGenerator`, `AdditiveOuter` | planned, not fixed |
| hit probability, discounted hitting function | candidates `hit`, `discHit` (`hit` is taken in the sketch by the reach-goal predicate) | planned, not fixed |
| prevention capability, steerability, prevention recursion, fleet aggregates | candidates `prevCap`, `steer`, `prevRec`, `fleet…` | planned, not fixed |
| aspiration, fulfilment, feasibility sets, reference hull | candidates `asp`, `Fulfils`, `feasible`, `feasibleAct`, `refHull` | planned, not fixed |
| the EMPO metrics I_h, P, T, L, Q_r, the trajectory count V_h, the scale constants and exponents | none (the sketch has only `gac`) | planned |
| criteria over a form: per-step and terminal vectors in K^d (rewards, evaluation metrics, the term c of a linear metric) | candidate `Criteria` (plan Section 5.1, principle 9) | planned, not fixed |
| deterministic holding times: d^(jω) = (d^ω)^j | candidate `DeterministicHolding`, a named property of a model like `InstantSubmoves` (`DECISIONS.md`, L4) | planned |
| a form together with criteria | `EventGame` (reserved; the form was called so until 3 December 2026) | reserved |

## 6. Points still open

1. **Letters under normalisation.** If the scales of I_h, P, L (and T, Q_r) are changed, rule 5 of
   plan Section 8.1 asks for new names for the modified quantities. Open: which mark they carry
   (primes belong to the steerability note) and whether ξ and η keep their letters (question B1).
2. **Names of the log-free quantities.** Σ_g C^ζ over an arbitrary goal set, and the other
   quantities of the count chain, have no letter (default; question D13). A name may be needed.
3. **"Event type" or "move type", and the unnamed moves.** The plan keeps "event type" and E
   (D12). The first move of an event with positive holding time and its last move have no name.
4. **Recall.** The sketch's `PerfectRecall` is the decision-point form for one mover;
   GameTheory's `PerfectRecall` is the form at all histories, and its decision-point form is
   `DecisionRecall`. The plan states both strengths (plan 4.3; D8); the sketch's name must be
   kept qualified or changed when the all-histories form is added (Open, Stage 1).
5. **`Profile`.** `SafeAgents.Profile` is a policy profile; `Responsibility.Profile` is a pure
   profile and GameTheory has a third `Profile`. Qualified names are required; a rename is open.
6. **Module names.** The sketch's module `Meas` holds the finite reference layer and `Metric` the
   first metrics; plan Section 7.3 maps them to `Core/Dist` and `Metrics/`;
   the measurable layer is `Core/Measurable`, so the type name `Meas` stays free for L1.
7. **Letter of the mover type.** `GameSig.M` clashes with the memory set ℳ of the aspiration
   paper and the component M of the nested-model drafts. Fixed in the sketch; revisit in Stage 1.
8. **Letters for cells** of a state partition (the trajectory-power note and early design
   documents use 𝒮, s, the EMPO paper's states), and the pair Y, Z (retained and eliminated
   states against the pre-event state and continuous variables).
9. **Word for ε** in prose ("undesired outcome set" or "harm"); reservation of "scenario" for H&H
   (D14); "group" or "coalition" as the one word for `Responsibility.Group`.
10. **Tags of the nested-model drafts** (prior, model, final, or bounded, modelled, closed) and the
    name "a-priori enclosure" (D15).
11. **Lean names not fixed**: policies of one mover; the EMPO metrics and parameters as
    identifiers; the steerability, aspiration and trajectory-power quantities (Section 5.3); the
    library for files importing `Responsibility.*` (A1, D4).
12. **Copy of the library's tree types.** `TreeTarget.Ix`, `Sig`, `GTree` in the sketch are
    deleted when the library becomes a dependency (A1; plan Section 6.2, L16).
