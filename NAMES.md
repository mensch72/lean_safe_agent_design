# NAMES.md: terms, symbols and Lean names

This file is the map between names from the literature and Lean names (plan task 0.7). It keeps
rule 5 of plan Section 8.1, "names mean one thing", and records renames and aliases (plan Sections
8.1 and 8.6). Terms follow the glossary of plan Section 4; the Lean names of the core are those of
the compiled sketch, which since Stage 1 is the main library `SafeAgents/` (plan Section 6.2 and
Appendix A; `DECISIONS.md`). "exists (sketch)" means the library declares the name (the tree view:
`Trial/CoreSketch/Views.lean`); all else is "planned". The batch of 9 and 10 December 2026 (plan
Section 1.6) changed the core's names for time and for policies, and it added the types of the trial
library that replace `PowerData`; the rows below name the library as it is after that batch.
"exists (batch)" marks a name that the batch added to the main library.

*14 December 2026: paths updated for the batch move of task 2.18, which split
`SafeAgents/Metrics/Goals.lean` into `SafeAgents/Models/Goals.lean` (goal labels, meaning maps,
goal specifications, the humans' policy models) and `SafeAgents/Power/Metrics.lean` (first-hit
probabilities, sequence capabilities, `capability`, with their variants and lemmas); no statement
and no name changed.*

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
Section 5.4); no statement changed beyond the names.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

*14 December 2026: ruling 76 amended the core (`notes/model-design.md`, Section 2.15):
`GameSig.withMemoryFor` with its lemma and `Move.forgetMem` came from the trial, the table on a
trie `tableValueT` was added, and the listing `rankSearch` replaced `reach` and `reachSorted`
(Section 5.4).*

*15 December 2026: Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the
proved theorems of the power strand from `Trial/` into the library under their names, with
statements and proofs unchanged. The rows of Section 5 give their modules in brackets (below
`SafeAgents/`) or by path, with the status "exists (library, Phase A; …)"; a name that stays
in `Trial/` keeps its trial location.*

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
| duration, law of the waiting time, weight of a move | Duration: a number that is not negative, on the one time scale of the project; no model has a time unit (ruling 38). Law of the waiting time: a finite mixture of finite sequences of pieces, attached to the whole move (ruling 20). Weight of a move: what a metric computes from that law (plan 4.2). Lean `WaitPiece`, `WaitLaw`, the field `hold`; a weight is an argument `w : Move S X → K`. | "Time unit", "holding time Δt" and "discount weight" (a stored datum) are retired. "Holding time" stays for the sources' τ. |
| modeller, own movers, believed players | Modeller: the analyst or an AI player, who holds its own models. Own movers: those whose policy is open. Believed players: all other players, humans and AI players alike (ruling 17; plan 4.1). Lean: the field `own` of `HumanModel`; `believed`. | "The humans" of a model are its relevant humans (`relevant`), a function of the state (ruling 12). |
| numbers at blind spots, inputs | The numbers that a metric's formula takes where a model does not look: at exits, inside skipped steps, inside players that stand for several people (ruling 16; plan 4.2, "Continuation value"). Lean, in the trial: `StepInput`, `StepInputs`, `PeopleInputs`. | "Annotation" (a datum stored in a model) is retired. "Continuation value" stays for the number at a terminal state. |
| aiming map | Believed behaviour for each aim (ruling 19): the modeller's record holds one believed joint behaviour for each aim label of a goal, "while the next target of h is A" (plan 4.3). Lean: the field `cond` of `HumanModel`, read through `HumanModel.aimed`; a leg of a sequence goal is `Leg`. | No argument of a metric. "Stepwise hypothesis" is retired; the assumption is "one target at a time" (Assumption T). `AimPolicy` is still declared and no longer used. |
| goal volume (formerly goal weight) | The measure, not a probability, with which a goal enters the integral over goals in individual power and in counts (ruling 3; plan 4.4). Lean `GoalSet.volume`. | There is no goal-averaging measure (rulings 3 and 4): the behaviour of the other players is believed directly. `GoalSpec.weight` is still declared and no longer used; the trial's `PowerData.avg` is gone. |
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
| R, r | R: AI players; r: the robot (EMPO paper). | R⁰, the pre-event kernel: `pre`. A metric's discounted kernel R^ω is derived and has no field. Rank r: "rank", `rank`. Responsibility functions: `RF`. 𝓡: robots (steerability). |
| S, s, 𝒮 | 𝒮, s: the EMPO paper's states only; framework states are x ∈ X. | Steerabilities S_r: by role. Cells of a partition: open (Section 6). `S : Sig` (library). |
| T, t | T: the EMPO paper's trajectory-specific power. Event times t_n. | Horizon, remaining steps: written out. 𝒯 tree (H&H); `T : GTree` (library). |
| L, ℓ | L: the EMPO paper's long-term power (LP in prose). | L_e landing kernel: `land`. "choice L1" (Section 4.3). Likelihood ℓ, threshold: written out. |
| I, P | I_h: individual power; P: present aggregate power. | Set of agents: N (`I` in the library only). Identity matrix: 1. Path laws: ℙ (proposed). Predecessor (H&H). |
| C, c | C_h^{g_h}: goal-attainment capability; c: immediate contribution (constant of V = c + KV). | Cells of actions: "action cell". Consequence function (H&H). |
| U, u | u_h: utility function (assistance games). U_h: framework goal reward. | U undesired option (H&H); belief update; time index u stays in EMPO formulas. |
| O, o | O: outcome type of the tree view. | Occupation kernel O (measurable layer, without a rate; ruling 34): by that word. The finite layer has none since the batch. Owner map: `owner`. |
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
| ω | ω: a discount rate of a metric, per unit of time (variable `ω`; the fields `rate` of `Discount` and `DiscountRule`). The type parameter `Rate` is gone. | H&H's optimum; steerability requirement; selection. |
| χ, θ | χ: the factor function of a metric, χ(d) standing for e^(−ωd) (the fields `factor`; over ℝ `expFactor`). θ: the survival function of a terminal hazard, θ(d) = e^(−λ_∂ d) (plan 5.3). | θ of the trajectory-power note: see ϑ. |
| ν, δ | None. | Event rates ν_e (trajectory-power note): λ_e. Discount rates δ_h (dynamic-consistency note): ω. Fault and spoilage rates. |
| π, Π | π_i, π: policy and policy profile (Lean `Profile`, variable `π`). | H&H's prospect: "outcome distribution". Aspiration paper's memory-based policy: decision rule. |
| σ, Σ | None in the core. | Pure profile, aiming map, successor distribution, entry distribution: by those words. |
| τ | τ: holding time. | Others' strategy (library); trajectory goal; exit map. |
| κ | κ: pre-event kernel of the measurable layer; finite layer `pre`. | κ = 1/ζ′ (steerability note). |
| ε | ε: undesired outcome set, in the responsibility strand only. | Mistake rate (EMPO paper). |
| Ψ, ψ | Ψ: the importance measure on states. | Path probability ψ (H&H). |
| ϑ, Θ | ϑ: model hypothesis. | θ in the trajectory-power note. |
| Δ | Δ(·): set of distributions. | Step length Δt of the sources: a duration, by that word (ruling 38). "Delta" in the aspiration paper: "immediate contribution". |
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
   `…B_iff` (plan Section 8.1, rule 2): `wfB` with `WF`, `isPolicyB` with `IsPolicy`,
   `isProbB` with `IsProb`, `noAbsentMindednessB` with `NoAbsentMindedness`,
   `rankDecreasingB` with `RankDecreasing`. The responsibility library has the same pattern
   (`GTree.wfB`, `GTree.WF`); there the checker is the definition and the proposition is
   `wfB = true`, while the framework defines the proposition first.
5. **Laws are predicates on data** (L7): non-negativity, `IsProb`, `IsSubProb`, `WF`, `IsPolicy`,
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
| (W1), (W2) | weight axioms of the trajectory-power note | well-formedness conditions of trees in the library's text; its (W2) is "no label twice on a path" | "weight axiom (W1)" (in Lean `AxiomW1`, `AxiomW2`); "tree condition (W2)", in Lean `GTree.WF` |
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
or, for the tree view, `Trial/CoreSketch/Views.lean`; the sketch's module in brackets, where
[Models/Goals] and [Power/Metrics] are the two files into which task 2.18 split [Metric].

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
| table on a binary trie of buckets, by `d` bits of a key; its agreement with `tableValue` (L15; ruling 76) | `Trie` (`ins`, `bucket`), `lookT`, `tableTrie`, `tableValueT`, `tableValueT_eq` [Eval] | exists (since ruling 76) |
| movers N | field `GameSig.M` | exists (sketch); the letter is open (Section 6) |
| kind of a mover | `Kind` with `player`, `chance`, `ambiguity`; `GameSig.kind` | exists (sketch) |
| event types E; owner o(e) | fields `GameSig.E`, `GameSig.owner` | exists (sketch) |
| information states B_i | field `GameSig.B`; one type for all movers | exists (sketch) |
| actions; menu A_e(b) | fields `GameSig.A`, `GameSig.menu`; `EventGameForm.menuAt` | exists (sketch) |
| label (e, b); mover of a label | `GameSig.Label`, `GameSig.mover`; `EventGameForm.label`, `labelOf` | exists (sketch) |
| information map b_i | field `EventGameForm.info`; `infoAt` | exists (sketch) |
| event game form 𝔊 (finite layer); signature | `EventGameForm S X K`; `GameSig` | exists (sketch; the parameter `Rate` went with the batch) |
| states X | type parameter `X` | exists (sketch), variable |
| pre-event kernel R⁰ | field `EventGameForm.pre` | exists (sketch) |
| law of the waiting time of a move; its pieces (a fixed duration, a clock, a cut clock) | field `EventGameForm.hold`; `WaitLaw`, `WaitPiece` (`fixed`, `clock`, `cut`); `WaitLaw.none`, `fixed`, `seq`, `mix`; `WaitLaw.WF`, `wfB`, `wfB_iff`; `WaitLaw.mapK` [Wait] | exists (batch); replaces the field `disc` and `preAt` |
| weight of a move; the weight of a law under a weight of its pieces; the standard weight of a rate ω with a factor function χ | an argument `w : Move S X → K`; `EventGameForm.weight`; `WaitLaw.weightOf`; `WaitPiece.discount`, `WaitLaw.discount` [Wait]; weights in [0, 1]: `UnitWeight` | exists (batch); the field `occ` is gone without a successor |
| landing kernel L_e | field `EventGameForm.land` | exists (sketch) |
| waypoint flag wp(e, y) | field `EventGameForm.wp` | exists (sketch) |
| rank; terminal state | field `EventGameForm.rank`, law `RankLaw`; `EventGameForm.isTerminal` | exists (sketch) |
| move: source, type, pre-event state, action, landing | `Move` (`src`, `e`, `y`, `a`, `dst`); `IsMove`, `moves` | exists (sketch) |
| history; the histories of given length | `IsHistory`, `histories`, `mem_histories` | exists (sketch) |
| well-formed game form | `EventGameForm.WF`; `wfB`, `wfB_iff` | exists (sketch) |
| label condition (no absent-mindedness) | `NoAbsentMindedness`, `noAbsentMindednessB_iff` | exists (sketch) |
| perfect recall at decision points | `PerfectRecall` (individual); the group form is not in the sketch | exists (sketch) / planned |
| tree-shaped; instantaneous sub-moves; a duration that depends on the draw only; waypoint before end | `TreeShaped`; `InstantSubmoves`; `DrawOnly`; `WaypointBeforeEnd` | exists (sketch; `InstantSubmoves` restated on `hold` and `DrawOnly` added by the batch) |
| ambiguity resolved per true state (question 3, B6) | `AmbiguityObservesState` | exists (sketch) |
| policy profile | `Profile S K` (a function of labels to `FinDist K A`) | exists (sketch) |
| policy of one mover | no type of its own; the part of a `Profile` at that mover's labels | planned (open) |
| pure profile; replace one mover's or a group's policy | `Profile.pure`, `IsPure`; `Profile.update`, `updateGroup` | exists (sketch) |
| a profile that is a policy (on the menu, a probability where the menu is not empty); menu condition | `Profile.IsPolicy`, `isPolicyB`; `OnMenu`; `exists_isPolicy` | exists (sketch); until task 2.18 `Profile.Legal`, `legalB`, `exists_legal` (ruling 61; Section 5.4) |
| state policy; being a policy, at every pair or at the draws of a form | `StatePolicy S X K`; `EventGameForm.lift` (of a profile); `StatePolicy.OnMenu`, `IsPolicy`, `IsPolicyAtDraws`; `update`, `updateGroup`, `mapK`, `ReadsInfo` | exists (batch) |
| believed joint policy of a group (ruling 12); uncorrelated | `InfoPolicy S K`; `EventGameForm.infoTuple`, `liftInfo`; `InfoPolicy.IsPolicyOn`, `Uncorrelated`, `UncorrelatedAtDraws`; `StatePolicy.readsInfo_iff` | exists (batch) |
| believed players; closing a model with the own policy and believed behaviour | `believed`; `EventGameForm.closeWith`, `closeWith_isPolicy` | exists (batch) |
| decision rule with memory | `GameSig.withMemory` (the policy side only) | exists (sketch) / planned |
| memory for a given set of movers; the move without the memory | `GameSig.withMemoryFor`, `withMemoryFor_menu_length`; `Move.forgetMem` [Fin] | exists (since ruling 76; from `Trial/Aspiration/Rule.lean`) |
| closed kernels and the path law, under a state policy and a weight per move | `moveLaw`, `moveLawAt`, `step`, `stepAt`, `pathLaw`, `pathLawFrom` | exists (sketch; state policies and weights since the batch) |
| reach probability of a prefix | `prefixMass`, `pathWeight`, `PrefixWeightAgrees` (stated) | exists (sketch) |
| stages of a move; recursion on the rank | `Staged` (`draw`, `act`, `land`), `Staged.value`, `Staged.Local` | exists (sketch) |
| linear metric on a game form | `Staged.linear`, `linConst`, `linKernel`, `linValue` | exists (sketch) |
| minimum or maximum over a mover's actions | `Staged.withChoice`; `gacMinOver`, `gacMaxOver` | exists (sketch) |
| set-valued recursion (extension point B) | `EventGameForm.hullStaged`, `FinDist.setSum` [Views] | exists (sketch) |
| continuation value at a terminal state; boundary values of a sequence goal | arguments of the metrics: `cont : X → K`, and for a sequence goal `cont : X → ℕ → K` (by state and number of cells passed); no structure | exists as arguments; the other numbers at blind spots are in the trial (`StepInput`, `StepInputs`, `PeopleInputs`, `Trial/Models/Inputs.lean`) |
| meaning of a goal label | `Meaning` (`reach`, `waypoints`) [Models/Goals] | exists (sketch) |
| goal family (all kinds of goals; ruling 8); goal set with volumes (ruling 3) | `GoalFamily Γ A M` (`carrier`, `meaning`, `aims`); `GoalSet Γ A X K` (adds `volume`); `GoalSet.WF`, `GoalSet.listed`, `GoalSet.Unweighted`, `GoalSet.trajectory`, `GoalSet.IsMerge`, `GoalSet.CapBelowVolume`; `GoalFamily.HasIntegral` [Models/GoalSets] | exists (library, Phase A; batch step 5); replaces `GoalSpec Γ X K` (`meaning`, `weight`), which is still declared [Models/Goals] and no longer used |
| special goal types (plan Section 5.5): a goal held, or content, at all or some of its states; the liar | `Meaning.Mem`, `GoalFamily.HeldOnAll`, `.HeldOnSome`, `.ContentOnAll`, `.ContentOnSome`, `GoalFamily.HeldOnAll.contentOnAll`, `GoalFamily.HeldOnSome.contentOnSome`, `GoalFamily.liar_not_held` (`SafeAgents/Models/GoalTypes.lean`; example `SafeAgents.GoalExample`, `Trial/Models/GoalExamples.lean`) | exists (library, task 3.5) |
| believed behaviour given a goal of h, for each aim; believed behaviour without a goal | the fields `cond` and `joint` of `HumanModel`; `HumanModel.aimed`, `HumanModel.plain`; a leg of a sequence goal: `Leg` [Power/Metrics] | exists (trial, batch step 6); replaces `GoalPolicy` and `AimPolicy`, which are still declared [Models/Goals] and no longer used |
| goal-attainment capability of a reach goal; first hit | `EventGameForm.gac`, `hit`, `gacBelow`; `gac_eq_paper` [Power/Metrics] | exists (sketch) |
| capability of a trajectory goal | `EventGameForm.seqCap`, `seqKernel` (they take legs since the batch); `capability` (by meaning, with an `AimPolicy`; no longer used); from the record: `HumanModel.capability`, `HumanModel.cap` [Power/Axioms/Capability] | exists (sketch; library, Phase A) |
| actual goal g_h(x) | none | planned |
| the world model: an event game form with the importance measure Ψ (ruling 12) | `WorldModel S X K` (extends `EventGameForm`; `importance`); `WorldModel.WF`; `MergedAlong` [Models/World] | exists (library, Phase A; batch step 5) |
| the modeller's record of the other players (rulings 4, 9, 12, 17): own movers, relevant humans, goals, believed behaviour | `HumanModel S F A X K` (a working name) with the fields `own`, `relevant`, `goals`, `cond`, `joint`, `weight` (the weight of a counted player, ruling 58); `HumanModel.believed`; its laws `HumanModel.WF G fam`; named properties `Uncorrelated`, `UncorrelatedAtDraws`, `Unweighted`, `OthersIgnoreAim`, `OthersAsJoint`, `PaperSetting`, `UnitWeights`, `PosWeights` [Models/Humans] | exists (library, Phase A; batch step 6; ruling 58); replaces `PowerData` with `humans`, `ai`, `goals`, `spec`, `avg`, `stateWeight`, `pol`, which is gone |
| the metric's discount: a rate with its factor function; the rule for each person and state (ruling 27) | `Discount` (`rate`, `factor`), `Discount.weight`, `Discount.Fits`, `Discount.ofRate`; `DiscountRule` (`rate`, `factor`), `DiscountRule.weight`, `Fits`, `DiscountRule.paper`; a rule for each world model, the component of a general object (ruling 57): `RuleFamily`, `RuleFamily.paper`, `paper_sameAlong`; the same rates along a correspondence of two models: `DiscountRule.AgreeAlong`, `RuleFamily.SameAlong` [Power/Axioms/Objects]; `expFactor`, `WaitLaw.mean`, `WaitLaw.length`, `WaitLaw.SameDiscount`, `hazard_piece` [Models/Discount] | exists (library, Phase A; batch steps 4 and 8) |
| one mover's part of a profile is a policy | `Profile.IsPolicyFor`; `Profile.IsPolicy.isPolicyFor`, `Profile.IsPolicy.update` (`Trial/Power/Data.lean`) | exists (trial, task 2.1 (a), added in (b)) |
| event (a maximal run of moves that ends with a waypoint move): its kernel, the kernel of the waypoint chain | `EventGameForm.nextWaypointAt`; `nextWaypointAt_eq` [Models/Waypoints] | exists (library, Phase A; task 2.1 (b)) |
| the EMPO paper's stochastic game form Γ; 𝒮^⊤, 𝒜_r(s), 𝒜_h(s), T(s′ \| s, a); s′ ∼ T(s, π) | `RoundForm` with the fields `terminal`, `robotMenu`, `humanMenu`, `trans`, `rank` (no time and no discount factor); a joint action of the humans, `RoundForm.JointAction`; its laws `RoundForm.WF`; `RoundForm.stepLaw` [Models/Round] | exists (library, Phase A; task 2.1 (b), amended in (c)) |
| the paper's model: Γ with the goal sets 𝒢_h, the believed joint behaviours π_H(g_h) and π⁰_H and the importance measure; coverage (G1) | `RoundModel` with the fields `goals`, `target`, `cond`, `joint`, `weight`; `RoundModel.WF` with the clause `coverage`; `RoundModel.OthersIgnoreGoal`, `OthersAsJoint` [Models/Round] | exists (library, Phase A; task 2.1 (b); batch step 7) |
| the paper's game form as an event game form (the synchronous special case); the move that ends a round has the law `WaitLaw.fixed 1`, every sub-move `WaitLaw.none` | `RoundForm.sig`, `RoundForm.toGame` (no time data as arguments), `RoundForm.toProfile`, `RoundForm.toInfoPolicy`, `RoundModel.toHumanModel`, `RoundModel.toWorld`; `RoundMover`, `RoundAct`, `RoundState` [Models/Round] | exists (library, Phase A; task 2.1 (b); batch step 7) |
| the Round domain (decision 16), as a predicate on a world model and a record; it has no discount factor (the user's ruling, 3 December 2026) | `IsRound W H r humans stage`, `InRoundDomain` [Models/Round] | exists (library, Phase A; task 2.1 (b); batch step 7); the choice between predicate and type is made at Checkpoint 2; not closed under the product as defined (plan decision 16) |
| the levels of the power metrics and the trajectory count as abstract objects (decision 16), on the models of the Round domain as a type; the levels per human of the other orders of aggregation (ruling 36) | `RoundGACObject`, `RoundIPObject`, `RoundCountObject`, `RoundPPObject`, `RoundTPObject`, `RoundLPObject`; `RoundITPObject`, `RoundILPObject`; each with the field `val` [Power/Axioms/Objects] | exists (library, Phase A; task 2.1 (c); batch step 8) |
| the same, on a world model with the modeller's record and the metric's discount rule: the signatures for event game forms in general, and the objects of the Round domain as a predicate; the form of a candidate that takes data at blind spots | `GACObject`, `IPObject`, `CountObject`, `PPObject`, `TPObject`, `LPObject`; `ITPObject`, `ILPObject`; `GACObjectAt`; each with the fields `rule` (its discount rule, ruling 57) and `val` [Power/Axioms/Objects] | exists (library, Phase A; task 2.1 (c); batch step 8; ruling 57) |
| the weighted levels P, T and L with the record's weights; the explicit weights of the Round domain as the weights of a record (ruling 58) | `WPPAtGen`, `WTPAtGen`, `WLPAtGen`; `RoundModel.toHumanModelW`, `toHumanModelW_weight`, `toHumanModelW_one`, `weightsOK_iff` [Power/Axioms/Weighted] | exists (library, Phase A; ruling 58) |
| adding a goal ((I4)); adding a human ((P4), as a bystander); a deterministic step before a state (the footnote of (I6)) | on a `RoundModel`: `RoundModel.addGoal`, `RoundModel.addHuman`, `RoundModel.delay` with `delayPolicy`; `addGoal_wf`, `delay_form_wf`, `delay_not_wf` (the delay leads out of the Round domain); on the record: `GoalSet.addGoal`, `HumanModel.addGoal` with `addGoal_wf`, and `IsRound.addGoal` (proved) [Models/Domains/Operations] | exists (library, Phase A; task 2.1 (d)) |
| the independent product Γ¹ × Γ² of game forms, policies and goals ((I7), (P8), (T8), (L5)): synchronous, conjunction "both at the same time"; a partial operation, considered for components with the same time horizon (the user's ruling, 3 December 2026) | on `RoundModel`s: `RoundModel.prod`, `RoundModel.prodPolicy`; `prod_wf`, `prod_stepLaw`, `prodJointLaw_isJoint` (the product of two joint laws is a joint law of the product). On event game forms: `GameSig.prod`, `Profile.prod`, `EventGameForm.syncProd`, `syncProdStage`; on the record `Meaning.prod`, `GoalSet.prod`, `InfoPolicy.prod`, `HumanModel.prod`, `WorldModel.syncProd`; for the matching of the movers (ruling 39) `GameSig.IsMatching` and `EventGameForm.OwnersMatch`, with `IsRound.ownersMatch` and `RoundForm.toGame_ownersMatch`; `IsRound.prod` (proved: the product along a matching does not lead out of the predicate), `IsRound.prod_hidden`, `IsRound.prod_nextWaypointAt` (without proof). The law of a pair of independent draws: `FinDist.prod` [Models/Domains/Operations] | exists (library, Phase A; task 2.1 (d); `prod_wf`, `prod_stepLaw` proved in step U1, 17 December 2026), except `IsRound.prod_nextWaypointAt`, which stays in `Trial/Power/Operations.lean` (`sorry`); the other readings of the product are named in Section 6.4 of `notes/power-axiomatics.md` and not defined; the product on event game forms and on the record is formed along a matching of the movers (ruling 39, 10 December 2026) |
| independence of the waypoint chain under the synchronous product (task 3.8 (b)): false over a semiring that is not commutative; the repair over a commutative semiring | `IsRound.ProdNextWaypointAt` (the statement formerly named `IsRound.prod_nextWaypointAt`), `IsRound.not_prodNextWaypointAt` (`Trial/Power/Operations.lean`); the counter-model `domRFCounter` (`Trial/Power/OperationsProdCounter.lean`); `IsRound.prod_nextWaypointAt_comm`, the helpers with the prefix `domRF` (`Meas.domRFPair`, `Move.domRFPair`, `EventGameForm.domRF_syncProd_rankLaw`, `IsRound.domRF_prod_nextWaypointAt_of_stage`, …; `SafeAgents/Models/Domains/OperationsProd.lean`) | exists: the disproof (trial), the repair (library, wave 10, proved) |
| the time horizon of a model: the number of steps that remain (all plays from a state have the same length); "one-shot" is horizon 1 | `RoundForm.HasHorizon F T` with `RoundModel.prod_hasHorizon`, `prod_horizon_eq`, `prod_terminal_eq`; on event game forms with a stage map, `EventGameForm.HasHorizon G stage T` with `IsRound.prod_hasHorizon`, `IsRound.prod_horizon_eq`; helpers `RoundModel.prod_jointAction`, `EventGameForm.syncProd_isMove`, `EventGameForm.syncProd_isTerminal`, `FinDist.Charges.of_prod` [Models/Domains/Operations] | exists (library, Phase A; task 2.1 (d)); all proved |
| the SemiMarkov domain (`notes/semi-markov-domain.md`, Section 11; rulings 84 and 85): events with wait laws of any type, positive weights, the time as a hypothesis; its inclusions | `IsSemiMarkov W H r humans start` (generic in the type of laws), `EventGameForm.SemiMarkovForm`, `EventGameForm.Timed`, `EventGameForm.UnitTime`, `SemiMarkovAdm`, `InSemiMarkovDomain`, `semiMarkovDomain`; `IsTick.toSemiMarkov`, `IsRound.toSemiMarkov`, `isTick_iff_semiMarkov`, `isRound_iff_semiMarkov`, `IsRound.toTick'` [Models/Domains/SemiMarkov; `SemiMarkovAdm` and `semiMarkovDomain`: Power/Axioms/Domains] | exists (library, Phase A; task 2.20) |
| the type of the SemiMarkov domain and its operations | `SemiMarkovModel` (a `RoundModel` with the field `wait`), `SemiMarkovModel.HasClock`, `ofRound`, `ofTick`, `toTick0`, `addHuman`, `delay`, `insertCopy` [Models/Domains/SemiMarkovModel]; on products `parA_isSemiMarkov`, `parA_timed` and the primed bounds (`Trial/Parallel/SemiMarkovProduct.lean`) | exists (library, Phase A; task 2.20); the statements on products and those with `sorry` of `Trial/Power/SemiMarkovModel.lean` stay in the trial |
| the readings on the SemiMarkov domain; the two readings of T (ruling 85 (c)) | `SemiMarkovSit`, `TimedSit`; the suffix `SM` for the readings carried over from the Tick domain; the suffixes `Ev` (per event) and `Inst` (instant) at the levels T and L [Power/Axioms/SemiMarkovReadings]; the concrete forms over ℝ `SMConcrete.smC`, `smIP`, `smPP`, `smTPEv`, `smTPInst`, `smLP` (`Trial/Power/SemiMarkovReadings.lean`) | exists (library, Phase A; task 2.20); the concrete forms (Phase B), the claims and the statements with `sorry` stay in the trial |
| the copying by round count (ruling 84 (c)): states with the number of rounds so far | `EventGameForm.roundCopy`, `WorldModel.roundCopy`, `HumanModel.roundCopy`, `Meaning.comap`, `GoalSet.comap`, `Move.fst`, `StatePolicy.onCopy`; `IsRound.roundCopy_isTick` [Models/Domains/RoundCopy]; the candidate axiom `AxiomRoundCopy` (`AxiomRoundCopyC`, `…I`, `…P`, `…T`, `…L`), `RoundMember`, `RoundCopy.sit`, `RoundCopy.reaches` [Power/Axioms/RoundCopy; `RoundMember`: Models/Domains/RoundCopy] | exists (library, Phase A; task 2.20) |
| Assumption A of the trajectory-power note (precision): "landing probability at most the weight" | `EventGameForm.LandingBound`; `landingBound_one` (`Trial/Power/Data.lean`); for the cells of a trajectory goal set, `WorldModel.LandingBound` (`SafeAgents/Models/GoalTypes.lean`), and under it capability at most volume at every resolution: `EventGameForm.seqCap_le_prod`, `WorldModel.seqCap_le_volume`, `HumanModel.capBelowVolume_of_landingBound` (`SafeAgents/Power/Axioms/GoalLanding.lean`) | exists (trial, task 2.1 (a); library, task 3.5) |
| the joint policy of a profile; the uniform distribution on a list | `InfoPolicy.ofProfile`, `ofProfile_isPolicyOn`, `ofProfile_uncorrelated`; `FinDist.uniformOn` (`Trial/Power/Data.lean`) | exists (trial, task 2.1 (a); batch step 8); `GoalPolicy.aimVia` is gone |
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
| reachable states, listed once each, in decreasing rank by rounds of the search (not those of the Round domain) | `rankSearch` (`rounds`, `addNew`, `Seen`, `ClosedL`) [Eval]; for a game form `succStates`, `reachableStates`, `reachableStates_nodup`, `closedB_of_closedL` [Fin]; until ruling 76 `reach`, `reachSorted` (Section 5.4) |
| closed kernel under a weight in [0, 1] is a sub-probability | `EventGameForm.stepAt_isSubProb` (hypothesis `UnitWeight`) [Fin] |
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
| established theorems used as named hypotheses (rule 8a) | `Axiomatics/Classical`, one `def … : Prop` each, named after the theorem (for example `VNMTheorem`, `DebreuSeparability`), with its source; listed here with the theorems that use them | exists (library, Phase A; decision 15): `SafeAgents/Axiomatics/Classical.lean`, with four of the representation results Q1 to Q3 (their row below) |
| functional-equation steps of Phase A (`notes/phase-a-gac-ip.md`, Section 9) | `lagSign`, `lagSign_le_iff`, `sign_sub_eq_of_lt_iff` (F1); `jensen_affine_Icc` (F2); `halfLine_affine` (F3); `logOuter_of_multipliers`, `logOuter_of_multipliers_one` (F4); `strictConvexOn_Icc_of_transfer` (F7); `jensen_pairs_unique` (U4), `sumForm_common_generator` (U5), `logOuter_extension_of_multipliers` (U15, step 3 of F4) (`notes/phase-a-ip-findings.md`, Section 7) | exists (library): `SafeAgents/Axiomatics/Steps.lean` |
| lottery steps of Phase A (`notes/phase-a-gac-ip.md`, Section 9) | `gapLottery`, `gapRetract` (the map `T`), `gapRetract_single`, `gapLottery_of_not`, `gapLottery_Icc`, `gapRetract_eq_self`, `gapRetract_mix`, `gapRetract_mem`, `lotteryExp_image_Icc`, `lotteryRep_gap` (F5); `replace_common_part`, `lotteryIndep_of_replace` (F6) | exists (library): `SafeAgents/Axiomatics/Lotteries.lean` |
| lemmas on finite lotteries (`finLotteries`) | `lotteryMass_add`, `lotteryMass_sub`, `lotteryMass_smul`, `lotteryMass_single`, `lotteryExp_add`, `lotteryExp_smul`, `lotteryExp_single`, `single_mem_finLotteries`, `mix_mem_finLotteries`, `finLotteries_mono`, `mix_strictMonoOn` | exists (library): `SafeAgents/Axiomatics/Lotteries.lean` |
| realisation steps of Phase A (`notes/phase-a-gac-ip.md`, Section 9) | `RoundModel.prodStatic_wf`, `RoundModel.gadget_wf` (R0); `succModel`, `lawModel`, `profileModel`, `staticModel` with `_wf`, `_adm` and `staticModel_isStatic` (R1); `GACSim`, `GACSim.addGoal`, `GACSim.prodStatic`, `GACSim.gadget`, `GACSim.lawBranch`, `GACSim.profileBranch` (R2); `gacInv`, `LemmaV1` to `LemmaV5` (R3) | exists (library): `SafeAgents/Power/Axioms/Gadgets.lean` (R0), `SafeAgents/Power/Axioms/Realise.lean` (R1 to R3) |
| the capability curve `c`, the gap `γ_C`, the values `V₀` of the Round domain | `gacCurve`, `gacGap`, `gacValues` | exists (library): `SafeAgents/Power/Axioms/Realise.lean` |
| the first theorem at the level C on the Round domain (step T1) | `FirstTheoremGAC` (claim, moved from the trial), `firstTheoremGAC`; `gacOfLaw` (`Φ`, the capability of a law), `gacOfLaw_eq`, `gacOfLaw_gacStep`, `gacOfLaw_continuousOn`, `gacOfLaw_rep`, `valueLaw_sum_mul` | exists (library): `SafeAgents/Power/Axioms/FirstGAC.lean` |
| distribution functions and the Lévy distance of finite laws | `mem_finLotteries_iff`, `cdf_add`, `cdf_smul`, `cdf_single`, `cdf_mono`, `cdf_mem_Icc`, `nearLaw_single`, `nearLaw_of_cdf`, `nearLaw_mix` | exists (library): `SafeAgents/Power/Axioms/FirstGAC.lean` |
| proved claims | a claim `X : Prop` that is proved gets the theorem `x : X` (first letter in lower case), e.g. `firstTheoremGAC : FirstTheoremGAC` | convention (15 December 2026) |
| Jensen's theorem on an interval (midpoint convexity and continuity give convexity) | `convexOn_Icc_of_midpoint`, `strictConvexOn_Icc_of_midpoint` | exists (library): `SafeAgents/Axiomatics/Steps.lean` |
| first theorems of IP on the Round domain, corrected (rulings 97, 98, 103) | `FirstTheoremIP7S`, proved as `firstTheoremIP7S`; `FirstTheoremIPRound` (parts 1 and 4 from named hypotheses only), with `firstTheoremIPRound_of_IP7S`, proved as `firstTheoremIPRound`; `FirstTheoremIP4SRound`, with `RealisedCap`, `IPLogFormConvexRealised`, proved as `firstTheoremIP4SRound` | exists (library): `SafeAgents/Power/Axioms/FirstIP7S.lean` (`FirstTheoremIP7S`, `FirstTheoremIPRound`, moved from the trial in step U14, 17 December 2026), `SafeAgents/Power/Axioms/FirstIP.lean` (the others) |
| step T3 and the corrected part 2 of Proposition 2 on the Round domain (`notes/phase-a-gac-ip.md`, Section 9) | `logOuter`, `ipLogForm_of_separable` (T3), with `exists_list_sum_eq`, `sepSum_mul_static`, `le_sum_capProfile`, `staticModel_capProfile`, `sum_goals_eq_capProfile`, `IPSumForm.ipAt`; `strictConvexOn_of_logForm`, `ipLogFormConvexRealised_of_logForm` | exists (library): `SafeAgents/Power/Axioms/FirstIP.lean` |
| the findings of steps T2, T4, T7 of Phase A (`notes/phase-a-gac-ip.md`, Sections 4, 5.2, 7) | `FindingIPLexCounter` with `lexIP`, `lexOnes`, `lexSquares`, `lexPower`; `FindingIP4SConvexCounter` with `convexCounterIP`, `convexCounterInner`, `convexCounterExp`; `FindingIPZEmpty`, and `firstTheoremIPZ : FirstTheoremIPZ` (T7) | exists (trial): `Trial/Power/Axioms/Counters.lean`, statements reviewed (rule 37), all three proved (helpers `lex…`, `convexCounter…`, `ipz…`, private) |
| four findings on the Round domain, proved | `FindingProfileHasOne`, `FindingI6aEmpty`, `FindingI6eEmpty`, `FindingDelayOpEmpty` (step U7) | exists (library): `SafeAgents/Power/Axioms/Findings.lean` (moved from the trial, 15 and 17 December 2026) |
| the law of the trajectories over an ordered semiring; conditioning on the first step (step U3) | `RoundModel.trajRestLaw`, `trajWeight_cons`, `trajRestLaw_terminal`, `trajTerminal_of_eq`, `trajCond` and the other `traj…` lemmas | exists (library): `SafeAgents/Power/Axioms/Realise.lean` |
| the two-state models `A`, `B`, `X` of the conflicts of (I7) and their products (step U2) | `TwoStateSt`, `TwoStateGoal`, `twoStateTarget`, `twoStateModel`, `twoStateA`, `twoStateB`, `twoStateX`, with `_wf`, `_adm`, `twoStateModel_oneShotAt` and the other `twoStateModel_…`, `twoStateModel_prod_…` lemmas | exists (library): `SafeAgents/Power/Axioms/TwoState.lean` |
| (C1a) from (C2a), (C3w) and (C4a) on the Round domain (step U9) | `FindingC1aFromC4a`, proved as `findingC1aFromC4a` | exists (library): `SafeAgents/Power/Axioms/Findings.lean` (moved from the trial, 17 December 2026) |
| the lemma (sum form) for `ldSumIP` (step U6, `notes/phase-a-ip-findings.md`, Section 4.1) | `ldSumIP_axiomI1aI4a`, `ldSumIP_axiomI5a`, `ldSumIP_axiomI7S`; helpers `sumForm_ldSumIP`, `sumForm_ipAt`, `sumForm_mem_Icc`, `sumForm_sum_near`, `sumForm_sum_static` (were private `convexCounter…` helpers of T4); `gacCurve_paperC`, `gacGap_paperC` | exists (trial): `Trial/Power/Axioms/SumForm.lean`, proved |
| the conflict of (C3) and (I7) where goals are absorbing, with Q1, and its transfer to the Round domain (steps U16, U17) | `ConflictC3I7Absorbing`, proved as `conflictC3I7Absorbing`; `absorbModel` (the goal's states made terminal), `AbsorbClosed`, `absorbClosed_round`, `absorbClosed_absorbing`, `absorbExt` (the capability read through `absorbModel`), `absorbExt_axiomC2a` to `absorbExt_axiomC5a`, `absorbExt_val_eq`, `absorbPhi`, `absorbIP`, `absorbIP_axiomI1a` to `absorbIP_axiomI7S`, `absorb_separable`, `absorb_ipSeparable` and the other `absorb…` lemmas | exists (library): `SafeAgents/Power/Axioms/AbsorbRealise.lean`, `AbsorbIP.lean`, `Conflicts.lean` (the claim moved from the trial, 17 December 2026) |
| the core of the conflicts of (I7) under coverage and the three conflicts (step U8) | `conflictI7Core`; `ConflictI7Coverage`, `ConflictI7CoverageArch`, `ConflictC3I7` | exists (library): `SafeAgents/Power/Axioms/Conflicts.lean` (the three moved from the trial, 17 December 2026) |
| one exchange, moving it, the levels, the separable form (step U14, P6 to P9) | `ip7SPhi_exchange`, `ip7SPhi_exchange_move`, `ip7SPhi_levels`, `ip7S_separable` | exists (library): `SafeAgents/Power/Axioms/FirstIP7S.lean` |
| the form at level one, `Φ({1} + x) = F₁(∑ f(x))` (step U13, P3); P1 and P2 at level one | `ip7SPhi_levelOne`; `ip7S_realised_one_cons`, `ip7SPhi_one_cons_add_zeros` | exists (library): `SafeAgents/Power/Axioms/FirstIP7S.lean` |
| the power as a function of the realised profile, `Φ`, and its levels `ψ(k) = Φ(1ᵏ)` (step U12) | `ip7SPhi`, `ip7SPsi`, with `ip7S_realised_iff`, `ip7SPhi_replace`, `ip7SPhi_nsmul` and the other `ip7S…` lemmas | exists (library): `SafeAgents/Power/Axioms/FirstIP7S.lean` |
| a sure wait, a risk of failure in a situation; on models; a model with a clock as a timed situation (ruling 101) | `TimedSit.SureWait`, `TimedSit.FailRisk`, `TickSit.SureWait`, `TickSit.FailRisk`; `TickModel.failRisk`, `SemiMarkovModel.failRisk`, `SemiMarkovModel.timedSit` | exists (trial): `Trial/Power/LevelCSelection.lean` |
| (CD-t), (CF-t), (CR-t); the GAC form with `f = id`; the claims of ruling 101 | `AxiomCDtSM`, `AxiomCDtTick`, `AxiomCFtSM`, `AxiomCFtTick`, `AxiomCRtSM`, `AxiomCRtTick`; `SMGACIdForm`, `TickGACIdForm`; `SMFirstTheoremGACPow`, `SMFirstTheoremGACId`, `TickFirstTheoremGACPow`, `TickFirstTheoremGACId`, `FindingCRtSM`, `FindingCRtTick`, `FindingCDtTickNotPow`; candidates and verdicts `selC…`; the nine statements restated, suffix `CDt` | exists (trial): `Trial/Power/LevelCSelection.lean`, for review |
| a wait of a random duration on the Tick domain; the shifted copy of a model and the model with a random wait (ruling 104) | `TickSit.RandWait`; `TickModel.shiftCopy`, `TickModel.randWait`, `TickModel.randWaitPolicy`, `randWait_sit_adm`, `randWait_randWait` | exists (trial): `Trial/Power/LevelCSelection.lean` |
| (CD-tr); the claims of ruling 104 | `AxiomCDtrTick`; `TickFirstTheoremGACPowRand`, `FindingCDtrCDtTick`; verdicts `selC…_verdictCDtr`; the four Tick statements restated, suffix `CDtr` | exists (trial): `Trial/Power/LevelCSelection.lean`, for review |
| (CR-t) read in one situation; its links to the reading with two situations and to (C1c) | `AxiomCRtOneSM`, `AxiomCRtOneTick`; `axiomCRtOneSM_of_axiomCRtSM`, `axiomCRtOneTick_of_axiomCRtTick` (proved); `FindingCRtOneSM`, `FindingCRtOneTick` | exists (trial): `Trial/Power/LevelCSelection.lean` |
| the five SemiMarkov statements restated with (CF-t) (ruling 105) | `FindingI6aPowerSMCFt`, `FindingI6dPowerSMCFt`, `SMZ2CFt`, `FindingP5aExpSMCFt`, `SMP8ZCFt` | exists (trial): `Trial/Power/LevelCSelection.lean`, for review |
| level C at events that end at a terminal state outside the start states: a situation of the Tick domain read as a timed one; the counter-situation; (C1c), (C2a), (C5a) met by no object | `levelCTimedOf` with `_adm`, `_hitTimeLaw`; `LevelCDead.St`, `.Mv`, `.Ev`, `.Gl`, `.sig`, `.world`, `.target`, `.record`, `.sit`, `.sit_adm`; `not_axiomsC1cC2aC5aTick`, `not_axiomsC1cC2aC5aSM` | exists (library): `SafeAgents/Power/Axioms/LevelCDead.lean` |
| the claims of rulings 101, 104, 105 that assume (C1c), (C2a), (C5a), proved emptily; the false finding | 25 theorems named as the claims with a lower-case first letter (`smFirstTheoremGACPow`, …, `tickP8ZCDtr`); `not_findingCDtTickNotPow` | exists (trial): `Trial/Power/LevelCSelection.lean` |
| the law of the hitting time split at the first event, at a sure wait and a risk of failure (also at events that end at a terminal state outside the start states); the factors of the mean discount | `EventGameForm.levelCRt_split`, `.levelCRt_split_next`, `.levelCRt_hit_terminal`, `.levelCRt_hit_sureWait`, `.levelCRt_hit_failRisk`, `.levelCRt_pathLaw_fuel`, `.levelCRt_expect_fuel`, `.levelCRt_rank_lt`; `levelCRt_expect_const`, `levelCRt_meas_expect_single`; `TimedSit.levelCRt_split`, `.levelCRt_sureWait`, `.levelCRt_failRisk`, `.levelCRt_hitTimeLaw_expect`, `.levelCRt_disc_nonneg`, `.levelCRt_disc_sureWait`, `.levelCRt_disc_failRisk`; the same for `TickSit`, and `TickSit.levelCRt_times` (`SafeAgents/Power/Axioms/LevelCRt.lean`) | exists (library, wave 10, proved) |
| (CR-t) read in one situation from (C1c), proved; the candidates of level C on the laws of the hitting time: their values at start states, the axioms they meet | `findingCRtOneSM`, `findingCRtOneTick`; `selCPaper_val_eq_levelCEnd`, `TimedSit.selCPaper_capv`, `TickSit.selCPaper_capv`; `axiomCDtSM_of_selCPaper`, `axiomCDtTick_of_selCPaper`, `axiomCRtSM_of_selCPaper`, `axiomCRtTick_of_selCPaper`, `axiomCDtrTick_of_selCPaper`; `selCPaper_axiomCFtSM`, `selCPaper_axiomCFtTick`, `selCPaper_axiomCDtSM`, `…CDtTick`, `…CRtSM`, `…CRtTick`; `selCCandPow_axiomCDtSM`, `…CDtTick`, `…CRtSM`, `…CRtTick`; `selCCandNonPow_axiomCRtSM`, `…CRtTick`; `selCCandLogPer_axiomCRtSM`, `…CRtTick`, `…CDtTick`; `selCRpow_inj`, `selCGInv_inj`, `selCLogPer_zero`, `_shift`, `_hasDerivAt`, `_deriv_ge`, `_pos`, `_strictMonoOn`, `_injOn` | exists (trial): `Trial/Power/LevelCSelection.lean`, proved |
| the readings of level C at the states of the gadgets (the next start state, the mean discount factor); a gadget of the Tick domain with a sure wait of one unit before the chains | `levelCV_meas_expect_sum`, `TimedSit.levelCV_charges_eq`, `TickSit.levelCV_charges_eq`, `SMGadget.levelCV_nextLaw_root`, `_mid`, `SMGadget.levelCV_disc_root`, `_mid`, `_goal`, `TickGadget.levelCV_nextLaw_root`, `_node_zero`, `_node_succ`, `TickGadget.levelCV_disc_root`, `_node`, `_goal` (`SafeAgents/Power/Axioms/LevelCVerdict.lean`); `TickWaitGadget.St`, `.world`, `.record`, `.sit`, `.sit_adm`, `.isTick`, `.gameWF`, `.weakCoverage`, `.sit_eventsEndAtStart`, `.hitTimeLaw_root`, `.hitTimeLaw_top`, `.nextLaw_top`, `.nextLaw_wait`, `.eventDuration_top`, `.eventDuration_wait` (`SafeAgents/Power/Axioms/LevelCVerdictGadget.lean`) | exists (library, wave 11, proved) |
| the failures in the verdicts of level C, and (CD-tr) gives (CD-t) on the Tick domain | `selCCandPow_not_axiomCFtSM`, `…CFtTick`, `selCCandNonPow_not_axiomCDtSM`, `…CDtTick`, `…CFtSM`, `…CFtTick`, `selCCandLogPer_not_axiomCDtSM`, `…CFtSM`, `…CFtTick`; the functional equations `selCV_cftSM`, `selCV_cftTick`, `selCV_cdtSM`, `selCV_cdtTick`, `selCV_cdtrTick`; the gadgets `selCVChain`, `selCVRand`; `selCV_lawCap_shift`, `selCV_lawCap_shift_nat`; `findingCDtrCDtTick`; the values `selCGInv_not_mul`, `selCLogPer_not_mul`, `selCLogPer_not_lin`, `selCRpow_half`, … | exists (trial): `Trial/Power/LevelCSelection.lean`, proved |
| level C with the steps read at the end of the event (wave 9): a history without an event-ending move lands at its last state | `EventGameForm.eventEnd`; `TickSit.nextLawEnd`, `TimedSit.nextLawEnd`, `.EndsAtStart`, `.EventsEndAtStart`, `.nextLawEnd_toFinsupp`, `.valueLaw_nextLawEnd`; `TickGACStepEnd`, `SMGACStepEnd`, `tickGACStepEnd_iff`, `smGACStepEnd_iff`; `AxiomC4aTickEnd`, `AxiomC4tEnd`, `AxiomC5aTickEnd`, `AxiomC4aSMEnd`, `AxiomC4tSMEnd`, `AxiomC5aSMEnd` | exists (library): `SafeAgents/Power/Axioms/LevelCEnd.lean` |
| the repaired level C is met: the capability in time, 0 where a move inside an event lands | `levelCEndWeight`, `levelCEndGAC` with `_axiomC1cTick`, `_axiomC2aTick`, `_axiomC3t`, `_axiomC4tEnd`, `_axiomC5aTickEnd`, `_axiomC1cSM`, `_axiomC2aSM`, `_axiomC3tSM`, `_axiomC4tSMEnd`, `_axiomC5aSMEnd`, `_tickStepEnd`, `_smStepEnd`, `_tickGACForm`, `_smGACForm`; `exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`, `exists_axiomsC1cC2aC3tC4tC5aEnd_SM`; `EventGameForm.firstHitWeight` | exists (library): `SafeAgents/Power/Axioms/LevelCEndSat.lean` |
| the claims restated with the steps read at the end of the event (suffix `End`); the two first theorems of level C as stated, proved emptily | `SMFirstTheoremGACEnd`, `TickFirstTheoremGACEnd`, `FindingC4aC3tEnd`, `FindingC4aC3tSMEnd`, and 25 more, each the old name with `End`; `tickFirstTheoremGAC`, `smFirstTheoremGAC` | exists (trial): `Trial/Power/LevelCEnd.lean`; since wave 10 `SMFirstTheoremGACEnd`, `TickFirstTheoremGACEnd` (proved) and `FindingC4aC3tEnd`, `FindingC4aC3tSMEnd` are in the library |
| Lemmas M and D (step Y3 of `notes/phase-a-g-semimarkov.md`): a power law from a multiplicative equation on an interval; the discounted sum and the exponential from the shift equations; linear solutions of additive equations | `lemmaM`, `lemmaD`, `lemmaD_mul`, `shift_linear_line`, `additive_monotoneOn_linear` (`SafeAgents/Power/Axioms/LemmaMD.lean`) | exists (library, wave 10, proved) |
| the gadgets of two levels on the SemiMarkov domain (step Y2): a chance event at `root` to states `mid j`, each with one event to `goal j` or `dead j`; members of the timed part whose events end at start states; and the same with chains of ticks on the Tick domain | `SMGadget.Spec`, `.Spec.WF`, `.St`, `.Mv`, `.Gl`, `.world`, `.record`, `.sit`, `.sit_adm`, `.sit_eventsEndAtStart`, `.hitTimeLaw_root`, `_mid`, `_goal`, `_dead`, `.valueLaw_root`, `_mid`, `.eventDuration_root`, `_mid`, `.isGoal`, `.cap_dead`, `.weakCoverage` (`SafeAgents/Power/Axioms/SMGadgets.lean`); `TickGadget.Spec`, `.Spec.WF`, `.St`, `.world`, `.record`, `.chain`, `.sit`, `.sit_adm`, `.sit_eventsEndAtStart`, with the values as for `SMGadget` (`SafeAgents/Power/Axioms/TickFirstGACGadgets.lean`) | exists (library, wave 10, proved) |
| the first theorems of level C with the steps read at the end of the event (step Y4), proved without Q1 for lotteries and Q3; the steps of the proof | `SMFirstTheoremGACEnd`, `smFirstTheoremGACEnd`; `SMFirstGAC.lawCap`, `.capv_eq_lawCap`, `.mixLaw`, `.exists_inv_Icc`, `.mixture`, `.decomp`, `.shift` (`SafeAgents/Power/Axioms/SMFirstGAC.lean`); `TickFirstTheoremGACEnd`, `tickFirstTheoremGACEnd`; `TickFirstGAC.lawCap`, `.mixLaw`, `.mixture`, `.decomp`, `.shift` (`SafeAgents/Power/Axioms/TickFirstGAC.lean`) | exists (library, wave 10; the two claims moved verbatim from the trial) |
| step (g), G0 (steps J1, J4 of `notes/phase-a-g-semimarkov.md`): the children of a state, at most one predecessor per state (the reading of tree-shaped), singleton goals, the probability of aiming at a child, Assumption T for every robot policy, the domain of singleton trees; the count axioms (CN0) to (CN6) read on realised multisets, as `IPAt`; the local rule and the N2 counts | `RoundModel.IsChild`, `.children`, `.UniqueParent`, `.reach_total`, `.child_reach_unique`, `.IsSingletonOf`, `.SingletonGoals`, `.aimProb`, `.AssumptionT`, `.SingletonTree`, `singletonTreeDomain`, `singletonTreeDomain_sub`, `.treeVal`, `.treeVal_eq`, `.depthProbs`, `.depthProbs_eq`; `childPairs`, `CountRecAt`, `CountGoalsAt`, `AxiomCN0` to `AxiomCN3`, `AxiomCN4Mono`, `AxiomCN4Cont`, `AxiomCN4`, `AxiomCN5`, `AxiomCN6`; `CountLocalRule`, `axiomCN0_of_localRule` (and for CN1, CN2, CN3, CN4, CN6); `n2Rule`, `n2Count`, `n2CountTheta`, `n2Count_axioms`, `n2CountTheta_axioms`, `n2Count_eq_depthProbs` (`SafeAgents/Power/Axioms/CountTree.lean`) | exists (library, wave 10, proved) |
| finite trees as models of the domain of singleton trees (J2); the capability on them (J3) | `FinTree`, `TreeAct`, `FinTree.treeModel`, `.treeModel_wf`, `.treeModel_isChild`, `.treeModel_aimProb`, `_of_sibling`, `_of_only`, `.treeModel_singletonTree` (`SafeAgents/Power/Axioms/CountTreeModel.lean`); `GACFormWith`, `gacForm_iff`, `gacStep`, `gac_tree_self`, `gac_tree_off`, `gac_tree_child`, `cherryTree`, `gac_tree_fill` (`SafeAgents/Power/Axioms/CountTreeGAC.lean`) | exists (library, wave 10, proved) |
| independence of the count axioms and the chance events (Sections 4.5, B4 of the note): (CN6) fails for `θ ≠ 1`; at one chance event with leaves as branches the count is the same for every merging iff `ζ = 1`; (CN1) from (CN0) and (CN2) | `chainTree`, `CountThetaFailsCN6`, `countThetaFailsCN6`, `skipCountAt`, `skipCountAt_one`, `ChanceEventRecorded`, `chanceEventRecorded`, `axiomCN1_of_CN2` (`SafeAgents/Power/Axioms/CountTreeIndep.lean`) | exists (library, wave 10, proved) |
| the claims of G0: the first theorems of the count on singleton trees, the compatibility with the levels C and I, the independence examples, the product | `FirstTheoremCountTree`, `FirstTheoremCountTreeN2`, `countOfIP`, `CountCompatRound`, `squareCount`, `CountSquareIndep`, `mixCount`, `CountMixIndep`, `stepTree`, `CountProdShort` | exists (library since wave 11, proved, moved verbatim from `Trial/Power/CountTree.lean`): `SafeAgents/Power/Axioms/CountTreeFirst.lean`, `CountTreeCompat.lean`, `CountTreeExamples.lean` |
| step (g), G0 proofs (J5 to J7, wave 11): two-level tree models; the realised local rule and its form; the compatibility with the Round forms both ways and its consequences; the examples | `RoundModel.aimProb_only`, `twoModel`, `twoModel_adm` (`CountTreeTwo.lean`); `countR`, `countG`, `countReal_gen`, `countG_form`, `firstTheoremCountTree`, `firstTheoremCountTreeN2` (`CountTreeFirst.lean`); `countOfIP_val`, `compat_goalSum`, `compat_of_forms`, `forms_of_compat`, `additive_param_linear`, `countCompatRound` (`CountTreeCompat.lean`); `countOfIP_localRule`, `CountCompatCN5`, `countCompatCN5`, `CountCompatTheta`, `countCompatTheta` (`CountTreeCompatTheta.lean`); `countSquareIndep`, `countMixIndep`, `stepProd`, `countProdShort` (`CountTreeExamples.lean`) | exists (library, wave 11, proved) |
| (CN2) read on the children of one model, beside `AxiomCN2` (ruling 112); the note's second example of 4.5 in the readings on realised multisets | `FinTree.cutAt`, `depthProbs_cutAt`, `AxiomCN2Cut`, `mixCount_cn2Cut`, `CountMixIndepCut`, `countMixIndepCut` (proved); `CountMixIndepNote`, `not_countMixIndepNote` (false) (`SafeAgents/Power/Axioms/CountTreeExamples.lean`) | exists (library, wave 11) |
| (CN3) and continuity read on one tree model, beside `AxiomCN3` and `AxiomCN4Cont` (ruling 112); the note's second example of 4.5 in the readings on one model | `AxiomCN3Cut`, `AxiomCN4ContTree`, `depthProbs_treeModel_two`, `mixCount_cn3Cut`, `powSum`, `powSum_eq`, `powSum_continuousOn`, `mixCount_cn4ContTree`, `CountMixIndepOne`, `countMixIndepOne` (`SafeAgents/Power/Axioms/CountTreeCutReadings.lean`) | exists (library, wave 11, proved) |
| step (g), G1 (J8, wave 11): the domain 𝒟₁ of acyclic graphs with singleton goals (𝒟₀ without one predecessor); the count axioms restricted to a smaller domain; the first theorems of the count on 𝒟₁, the compatibility with the unfolding read as (CN1) on 𝒟₁ | `RoundModel.SingletonDag`, `singletonDagDomain`, `singletonTreeDomain_sub_dag`, `singletonDagDomain_sub`, `countRecAt_mono`, `countGoalsAt_mono`, `countRecAt_congr`, `AxiomCN0.restrict` to `AxiomCN6.restrict`, `FirstTheoremCountGraph`, `firstTheoremCountGraph`, `FirstTheoremCountGraphN2`, `firstTheoremCountGraphN2` (`SafeAgents/Power/Axioms/CountGraph.lean`) | exists (library, wave 11, proved) |
| B4 on 𝒟₁ (J8): chain models with a fixed law of the successors; the count of goals as states, `Σ_g C(s, g)^ζ`; the diamond (case B) and the fork (case A) with equal pairs at the root and different counts; this count meets (CN1) on 𝒟₁ only for `ζ = 1` | `FinChain`, `FinChain.chainModel`, `.chainModel_isJoint`, `.chainModel_wf`, `.chainModel_isChild`, `.chainModel_isSingletonOf`, `.chainModel_singletonGoals`, `.chainModel_singletonDag`, `.chainModel_expect`, `.chainModel_aimProb`; `goalVal`, `stateGoalCount`, `diamondChain`, `forkChain`, `FinChain.goalVal_chain_zero`, `.goalVal_chain_succ`, `diamond_stateGoalCount_root`, `fork_stateGoalCount_root`, `diamond_stateGoalCount_branch`, `fork_stateGoalCount_branch`, `diamond_childPairs_root`, `fork_childPairs_root`, `StateGoalCountFailsREC`, `stateGoalCountFailsREC` (`SafeAgents/Power/Axioms/CountGraphB4.lean`) | exists (library, wave 11, proved) |
| (M3) with the steps read at the end of the event, proved; the counter-situation's events end at start states | `FindingC4aC3tEnd`, `findingC4aC3tEnd`, `FindingC4aC3tSMEnd`, `findingC4aC3tSMEnd`; `LevelCEndFind.sit_adm`, `LevelCEndFind.sit_eventsEndAtStart`, `LevelCEndFind.timed_eventsEndAtStart` (`SafeAgents/Power/Axioms/LevelCEndFind.lean`) | exists (library, wave 10; moved verbatim from the trial) |
| the restated claims of the levels I and P from the claims on the forms and the restated first theorems | `smGACPowForm_of_smGACIdForm`; 18 theorems `…End_of_powEnd`, `…End_of_idEnd`, `…End_of_powRandEnd` (e.g. `findingI6aPowerSMCDtEnd_of_powEnd`) | exists (trial): `Trial/Power/LevelCEnd.lean` |
| level C at the end of the event read through the mean discount: the capability at a start state is a function of `E a^τ`; the forms fixed by the axioms of the selection in the gadgets | `LevelCEndPow.smDisc`, `.tickDisc`, `.sm_capv_eq`, `.tick_capv_eq`, `.sm_powForm`, `.sm_idForm`, `.tick_idForm`, `.tick_powForm_rand`, `.sm_crt`, `.tick_crt`, `.randSpec`, `.smDisc_sureWait`, `.smDisc_failRisk`, `.tickDisc_sureWait`, `.tickDisc_failRisk`, `.mul_extend`, `.pow_of_mul`, … (`SafeAgents/Power/Axioms/LevelCEndPow.lean`) | exists (library, wave 11, proved) |
| the restated claims of level C settled; the counter-object on the Tick domain; the restated claims of levels I and P from the claims on the forms alone | `smFirstTheoremGACPowEnd`, `smFirstTheoremGACIdEnd`, `findingCRtSMEnd`, `tickFirstTheoremGACIdEnd`, `findingCRtTickEnd`, `tickFirstTheoremGACPowRandEnd`; `LevelCEndLP.levelCEndLogPerGAC` with `_axiomC1cTick`, …, `_axiomCDtTick`, `_not_tickGACPowForm`, the lemmas `LevelCEndLP.lp_…`, `not_tickFirstTheoremGACPowEnd`; 14 theorems `…End_of_form` (e.g. `findingI6aPowerSMCDtEnd_of_form`, `tickP8ZCDtrEnd_of_form`) | exists (trial): `Trial/Power/LevelCEnd.lean`, proved |
| restriction to the Round domain (step Y1 of `notes/phase-a-g-semimarkov.md`): the image of a Round model as a situation of the SemiMarkov domain, the humans taking the first action of each menu; the objects read on Round models; agreement of the values | `RoundForm.firstHumanPolicy`, `RoundForm.firstHumanPolicy_isPolicy`, `RoundModel.roundProfile`, `RoundModel.roundProfile_isPolicy`, `RoundModel.imageSit`, `RoundModel.imageHist`, `RoundModel.imageHist_spec`; `GACObject.onRound`, `IPObject.onRound`, `PPObject.onRound`, `TPObject.onRound`, `LPObject.onRound`; `RoundModel.imageSit_capv`, `_ipv`, `_ppv`, `_lpv`, `_tpv` (the last if T reads only start states) (`SafeAgents/Power/Axioms/OnRound.lean`) | exists (library, wave 10, proved); that images of admissible Round models are admissible: [by hand] |
| the readings of the levels I and P on the SemiMarkov domain (Sections 3.3, 3.4 of the note), compositions with a static second component; the forms; the weighted level P | `TimedSit.IsStatic`, `StaticPairSM`, `SemiMarkovSit.GoalCountAt`; `AxiomI3aSM`, `AxiomI7SSM`; `AxiomP1aSM`, `AxiomP1bSM`, `AxiomP2aSM`, `AxiomP3aSM`, `AxiomP4aSM`, `AxiomP5SSM`, `AxiomP5SCSM`, `AxiomP6aSM`, `AxiomP7aSM`, `AxiomP7aNonnegSM`, `AxiomP8SSM`; `SMIPSeparable`, `SMIPLogForm`, `SMIPLogFormConvex`, `SMPPLogSumForm`, `SMPPLogMeanForm`; `SMWPPAt`, `AxiomPWContSM`, `AxiomPWScaleSM` (new), `SMPPWeightedLogSumForm` (`SafeAgents/Power/Axioms/SMLevels.lean`) | exists (library, wave 10) |
| the levels T and L per event on the SemiMarkov domain (Sections 3.5 to 3.7), and the instant reading of T | `SMTPContinuousEv`, `AxiomT2wEv` to `AxiomT7wEv`, `AxiomT4aEv`, `AxiomT8SEv` (new), `AxiomT8SCEv`; `evDiscSum`, `evDiscSum_unit`, `evDiscSum_zero_dur`, `evDiscSum_merge` (proved); `SMTPOfPairs`, `SMTPSecondFormEv`, `SMTPThirdFormEv`; `SMLPAtEv`, `AxiomL1aEv`, `LPRaisesEv`, `LPContBoundedEv`, `AxiomL2aEv`, `AxiomL3aEv`, `AxiomL3cEv`, `AxiomL4aEv`, `AxiomL4SCEv`, `AxiomL5SEv` (new), `AxiomLRAEv`, `AxiomLT4Ev`; `SMLPOfLawEv`, `SMLPFirstFormEv`, `SMLPSecondFormEv`, `SMLPThirdFormEv`; `InstValue`, `InstPath`, `SMTPAtInst`, `prefixPath`, `shiftPath`, `AxiomT1Inst` to `AxiomT7Inst` (`SafeAgents/Power/Axioms/SMLevelsT.lean`) | exists (library, wave 10) |
| the first theorems of the levels I, P, T and L on the SemiMarkov domain, level C read at the end of the event | `SMFirstTheoremIPSep` (false, wave 11), `SMFirstTheoremIP` (false, wave 11), `SMFirstTheoremPOne`, `SMFirstTheoremPSum`, `SMFirstTheoremPMean`, `SMFirstTheoremPMeanNonneg`, `SMFirstTheoremPWeighted` (refuted up to (P4a), wave 11), `SMFirstTheoremPWeightedScale` (its repair), `SMFirstTheoremTEvSC`, `SMFirstTheoremTEv` (expected to hold [a sketch], wave 11), `SMFirstTheoremLEv`, `…LEvRA`, `…LEvT4`, `…LEvSC`, `…LEvSCRA`, `…LEvSCT4` | exists (trial): `Trial/Power/SMLevels.lean`, all open |
| the race product with a static second component (wave 11): its laws at the fresh state and after an event of the first component, the closed policies, the moves lifted from the first component, the discount weights, the capability of a pair goal | `TimedSit.par_pre_static`, `.par_land_in₁`, `.par_wp_in₁`, `.par_closeWith_inl`, `.parLift`, `.par_expect_moveLaw_static`, `.par_weight_lift`, `.par_gacBelow_static`, `.par_gac_static`, `.par_own_eq`, `.par_capv_static`; `EventGameForm.gac_false_eq_zero` (`SafeAgents/Power/Axioms/SMSuffStatic.lean`) | exists (library, wave 11, proved) |
| objects that meet the readings of the levels I and P on the SemiMarkov domain (sufficiency, wave 11): `I = λ ld Σ_g C_g`, `P = −κ ld Σ_h w_h 2^(−ξ I_h)`; a situation with one human of a given weight | `smLdSumIP`, `SemiMarkovSit.ipv_smLdSumIP`, `smLdSumIP_axiomsI`, `smLdSumIP_axiomI7S`, `levelCEnd_capv_nonneg`, `_pos_of_cover`, `levelCEnd_sum_capv_pos`, `levelCEnd_capv_static` (`SMSuffI.lean`); `smWLogSumPP`, `SemiMarkovSit.ppv_smWLogSumPP`, `smWLogSumPP_axiomsP`, `_axiomsW`, `_axiomP8S`, `_axiomP5SC`, `SemiMarkovSit.withWeight`, `smWitness`, `smWitness_ipv`, `smWPPAt_witness` (`SMSuffP.lean`) | exists (library, wave 11, proved); (P4a) for them open |
| the counter-object of the weighted level P: the form plus `sin(π Σ_h w_h)`, which keeps every unit-weight hypothesis | `PPObject.sinWeight`, `SemiMarkovSit.ppv_sinWeight`, `ppv_sinWeight_of_unit`, `TimedSit.par_unit`, `axiomP1aSM_sinWeight` (and for P2a, P3a, P4a, P5SC, P8S), `weightedP1a_sinWeight`, `weightedSplit_sinWeight`, `axiomPWContSM_sinWeight`, `not_both_weightedLogSumForm_sinWeight` (`SMSuffPW.lean`) | exists (library, wave 11, proved) |
| (T8-S) on the SemiMarkov domain forces a linear outer function; the kink of X8 fails it | `linear_of_shift_logb`, `not_shift_firstTKink` (`SafeAgents/Power/Axioms/SMSuffT.lean`) | exists (library, wave 11, proved) |
| the refutation of `SMFirstTheoremPWeighted` | `not_smFirstTheoremPWeighted_of_witness` (any objects that meet its hypotheses and realise one human with the weights 1, 2, 1/2), `not_smFirstTheoremPWeighted_of_P4a` (only (P4a) for `smLdSumIP`, `smWLogSumPP` assumed) | exists (trial): `Trial/Power/SMCounter.lean`, proved |
| (P4a) on the SemiMarkov domain with the laws of the models (a variant beside `AxiomP4aSM`, ruling 112); the old humans keep their capabilities and powers when a human is added; (P4a)-WF for S3SB's objects | `AxiomP4aSMWF`, `axiomP4aSMWF_of_axiomP4aSM` (`SafeAgents/Power/Axioms/SMLevelsWF.lean`); `SemiMarkovModel.addHuman_cap_old`, `levelCEnd_capv_start`, `addHuman_ipv_old`, `sit_ppv_smWLogSumPP`, `smWLogSumPP_axiomP4aSMWF`, `axiomP4aSMWF_sinWeight` (`SMSuffP4.lean`) | exists (library, wave 11, proved); plain (P4a) for the objects open |
| the weighted first theorem of level P with (P4a)-WF | `SMFirstTheoremPWeightedWF`, `smFirstTheoremPWeighted_of_WF`, `not_smFirstTheoremPWeightedWF_of_witness`, `not_smFirstTheoremPWeightedWF` (proved, false given Q1 and Q3); `SMFirstTheoremPWeightedScaleWF` (open), `smFirstTheoremPWeightedScale_of_WF` | exists (trial): `Trial/Power/SMCounterWF.lean` |
| the leak of the level I on the SemiMarkov domain (Y6, wave 11): the level-C axioms bind the capability on the timed part only, so off it a capability can be 5; (C01), the capability in `[0, 1]` on the whole domain; the sum form with an inner function that is not increasing | `AxiomC01SM`, `SMLeak.sit`, `.clock`, `.leakC`, `.leakI`, `.logSumI`, `.Timeable`, `.capv_leakC`, `.axiomC1cSM_leakC` (and for C2a, C3t, C4tSMEnd, C5aSMEnd), `.axiomI7SSM_leakI`, `.timedShape_logSum`, `.exists_not_smIPSeparable`, `.exists_not_smIPLogForm`, `.not_axiomC01SM_leakC` (`SafeAgents/Power/Axioms/SMFirstIP.lean`); `SMLeak.zeroI`, `.negSq`, `.posPart`, `.smIPSumForm_zeroI`, `.axiomI6aSM_zeroI`, `.axiomI6dSM_zeroI`, `.not_power_negSq`, `.capv_fixed`, `.realise_single` (`SMFirstIPPow.lean`) | exists (library, wave 11, proved) |
| the verdicts of step Y6 and their repairs (ruling 112) | `not_smFirstTheoremIPSep`, `not_smFirstTheoremIP_of`, `not_smFirstTheoremIP`, `smFirstTheoremIP_iff` (proved); `SMFirstTheoremIPSepC01`, `SMFirstTheoremIPC01` (open) (`Trial/Power/SMFirstIP.lean`); `smGACPowForm_levelCEndGAC`, `not_findingI6dPowerSM`, `not_findingI6aPowerSM_of` (proved); `FindingI6aPowerSMMono`, `FindingI6dPowerSMMono` (open) (`Trial/Power/SMFirstIPPow.lean`) | exists (trial, wave 11) |
| the zero power on the Tick domain; a Tick gadget with one goal | `SMLeak.tickIPSumForm_zeroI`, `.axiomI6aTick_zeroI`, `.tickSpec`, `.tickRecord`, `.tickSit`, `.tickSit_adm`, `.tickSit_capv`, `.tick_realise_one` (`SafeAgents/Power/Axioms/SMFirstIPTick.lean`) | exists (library, wave 11, proved) |
| the restated claims (I6a), (I6d) against the zero power; `levelCEndGAC` meets the axioms of the selection | `levelCEndGAC_capv_eq_selCPaperSM`, `…Tick`, `levelCEndGAC_axiomCDtSM`, `…CFtSM`, `…CDtTick`, `…CDtrTick`, `tickGACPowForm_levelCEndGAC`, `tick_singletons_of`; `not_findingI6dPowerSMCDtEnd`, `not_findingI6dPowerSMCFtEnd`, `not_findingI6aPowerSMCDtEnd_of`, `not_findingI6aPowerSMCFtEnd_of`, `not_findingI6aPowerWC_of`, `not_findingI6aPowerWCCDtEnd_of`, `not_findingI6aPowerWCCDtrEnd_of` (proved); the repairs `FindingI6aPowerWCMono`, `FindingI6aPowerSMCDtEndMono`, `FindingI6dPowerSMCDtEndMono`, `FindingI6aPowerSMCFtEndMono`, `FindingI6dPowerSMCFtEndMono`, `FindingI6aPowerWCCDtEndMono`, `FindingI6aPowerWCCDtrEndMono` (open) | exists (trial): `Trial/Power/I6Verdicts.lean` |
| the race product `parA` and the clock product `parC` (wave 11, S3SG): the cases of a move, the charges of the race, the laws of rank and time in state, `WaypointBeforeEnd` given `TimeInState` of the first component, well-formedness; the clock product well formed when the rates of the first component are nonnegative | `FinDist.race_charges_draws`, `parA_isMove_cases`, `parA_rankLaw`, `parA_timeInState`, `parA_waypointBeforeEnd_of_timeInState`, `parA_wf` (`SafeAgents/Models/Domains/Parallel/ProductProof.lean`); `parC_isMove_cases`, `parC_pre_charges`, `parC_rankLaw`, `parC_rates`, `parC_wf_of_rate_nonneg` (`SafeAgents/Models/Domains/Parallel/ClocksProof.lean`) | exists (library, wave 11, proved) |
| the false claims of the parallel products and their repairs (ruling 112); the capabilities of pair goals in the clock product | `ParAWaypointBeforeEnd`, `not_parAWaypointBeforeEnd` (counter-model `parSGCounter`) (`Trial/Parallel/Product.lean`); `ParCWF`, `not_parCWF`, `ParCGacAndAddOr`, `not_parCGacAndAddOr` (counter-model `parSGCClockCounter`), `parC_gac_terminal_right`, `parC_gac_decided` (proved); `parC_gac_pair_ge`, `parC_gac_pair_eq_rate_zero`, `parC_gac_and_add_or_of_nonneg` (open) (`Trial/Parallel/Clocks.lean`) | exists (trial) |
| the Round image of `RoundForm.toGame` and the members of the domains (task 3.8 (b)); one round of an image | `RoundForm.toGame_wf`, `RoundModel.toGame_isRound`, `RoundForm.toGame_nextWaypointAt`, `RoundForm.toGame_waypointBeforeEnd`, `RoundForm.probAtDraws_of_isJoint`, `RoundModel.toGame_inRoundDomain` (`SafeAgents/Models/RoundImage.lean`); `TickModel.toWorld_isTick` (`Models/Domains/TickModelImage.lean`); `SemiMarkovModel.toWorld_isSemiMarkov`, `SemiMarkovModel.toWorld_timed` (`Models/Domains/SemiMarkovModelImage.lean`); helpers `domQB…`, `domQB_gacBelow_sim` (`SafeAgents/Power/Axioms/RoundSim.lean`) | exists (library, proved in wave 9; moved verbatim from the trial) |
| capability and weak coverage under the operations on the Tick and SemiMarkov types | `TickModel.addHuman_weak`, `.delay_cap`, `.delay_weak`, `.insertCopy_cap`, `.insertCopy_weak` (`SafeAgents/Power/Axioms/TickOps.lean`); the same five for `SemiMarkovModel` (`SemiMarkovOps.lean`) | exists (library, proved in wave 9; moved verbatim) |
| the level-C findings (C3) at states against (C1c), (C4a) against (C3-t), on the Tick and SemiMarkov domains | `FindingC3StatesC1c`, `FindingC4aC3t`, `FindingC3StatesC1cSM`, `FindingC4aC3tSM`; counter-situation `domQBTimeC` (`SafeAgents/Power/Axioms/TickFindingsC.lean`) | exists (library, proved in wave 9; moved verbatim) |
| the minimum over own behaviours against one profile (robot-policy bases) | `not_gacMinOver_le_profile` with `domQBMinCounter` (`Trial/Power/Bases.lean`); the repair `gacMinOver_le_profile_same` (`SafeAgents/Power/Axioms/BasesMin.lean`) | exists (trial: disproof; library: repair) |
| the EMPO paper's capability against the level C (step T5) | `PaperCSatisfies`, `paperC_axiomC1a` to `paperC_axiomC6a`, `paperC_step`, `paperC_gacStep`, `hitValue`, `RoundModel.expect_restLaw_step`, `abs_expect_sub_le_of_nearLaw`; on the gadget `gadget_adm`, `paperC_gadget_old`, `paperC_gadget_new_old`, `paperC_gadget_one_old`, `paperC_gadget_zero_old`, `paperC_gadget_zero_new`, `capProfile_paperC_gadget` | exists (trial): `Trial/Power/Axioms/PaperC.lean`, proved (the paper's formulas move in Phase B) |
| parts 3 and 4 of Proposition 2, corrected, on the Round domain (step T6) | `firstTheoremIP34E : FirstTheoremIP34E` (helpers `ip34E_…`, private) | exists (trial): `Trial/Power/Axioms/FirstIP34E.lean`, proved (the claim `FirstTheoremIP34E` stays in `Trial/Power/Axioms/FirstTheorems.lean` with `paperC` until Phase B) |
| (I7-Z), (I7-S) of the general layer for relevant humans only; the corrected first theorem of the parallel evolution | `AxiomI7ZGenRel`, `AxiomI7SGenRel`, `FirstTheoremIPZRel` | exists (trial): `Trial/Power/Axioms/Parallel.lean`, statements |
| the GAC form with `f` a power, `C = (E a^(τ−t))^s`, on the SemiMarkov and Tick domains | `SMGACPowForm`, `TickGACPowForm` | exists (trial): `Trial/Power/SemiMarkovReadings.lean`, `Trial/Power/TickReadings.lean` |
| the sum form of IP at the pairs of (I7-Z) | `SMIPSumFormPar`, `TickIPSumFormPar` | exists (trial): same files |
| formula (2) of the paper for relevant humans only | `IPPaperFormGenRel` | exists (trial): `Trial/Power/Axioms/Parallel.lean` |
| formula (2) on the realised profiles of the SemiMarkov and Tick domains (the level below P) | `SMIPPaperForm`, `TickIPPaperForm` | exists (trial): `Trial/Power/SemiMarkovReadings.lean`, `Trial/Power/TickReadings.lean` |
| `P = Ψ(I)` at the pairs of (P8-Z) | `SMPPOfIPPar`, `TickPPOfIPPar` | exists (trial): same files |
| representation results Q1 to Q3 (task 3.8) | candidates `QuasiArithRep`, `InvariantGenerator`, `AdditiveOuter` | exists (task 2.1 (e)): `QuasiArithRepSeq`, `QuasiArithRepLottery`, `InvariantGeneratorShift`, `AdditiveOuter` (library, Phase A: `SafeAgents/Axiomatics/Classical.lean`); `InvariantGeneratorScale` (trial: `Trial/Power/Axioms/FirstTheorems.lean`; stronger than its sources, so no named hypothesis by rule 8a); not fixed |
| hit probability, discounted hitting function | candidates `hit`, `discHit` (`hit` is taken in the sketch by the reach-goal predicate) | planned, not fixed |
| prevention capability, steerability, prevention recursion, fleet aggregates | candidates `prevCap`, `steer`, `prevRec`, `fleet…` | exists (trial, task 2.2): `prevCap`, `prevRec` (`Trial/Steer/Sequential.lean`), `steer`, `fleet`, `fleet0Count` (`Trial/Steer/Strategic.lean`); not fixed |
| aspiration, fulfilment, feasibility sets, reference hull | candidates `asp`, `Fulfils`, `feasible`, `feasibleAct`, `refHull` | the trial uses `feas`, `feasAct`, `feasPend`, `refFamily`, `SelfSupporting` (`Trial/Aspiration/SetValued.lean`); the candidates are not declared; not fixed |
| the EMPO metrics I_h, P, T, L, Q_r, the trajectory count V_h, the scale constants and exponents | none (the sketch has only `gac`) | planned |
| criteria over a form: per-step and terminal vectors in K^d (rewards, evaluation metrics, the term c of a linear metric) | candidate `Criteria` (plan Section 5.1, principle 9) | planned, not fixed |
| deterministic holding times: the weight at the rate jω is the j-th power of that at ω | candidate `DeterministicHolding`, a named property of a model like `InstantSubmoves` (`DECISIONS.md`, L4); since the batch a property of the laws `hold` | planned |
| a form together with criteria | `EventGame` (reserved; the form was called so until 3 December 2026) | reserved |
| the measurable layer: the form, a law at almost every move, a finite form embedded | `KernelForm`, `KernelForm.ForAEMove`, `EventGameForm.toKernelForm`, `Meas.toMeasure` | exists (trial, task 2.11): `Trial/Measurable/Form.lean`, `Embed.lean`; not fixed |
| ruling 34's interface: the joint law of draw and wait, the occupation kernel | `KernelForm.kappa`, `KernelForm.holdKernel`, `Occupation` | exists (trial, task 2.11); not fixed |
| the exponential wait, the rest of a wait, the race on the age | `expWait`, `restLaw`, `race`, `raceKernel` | exists (trial, task 2.11): `Trial/Measurable/Clock.lean`; not fixed |
| a utility label's meaning and family; exponential discount as a named property | `UtilMeaning`, `UtilFamily`, `ExpAt`, `LaplaceAt` | exists (trial, task 2.4): `Trial/CIRL/Utility.lean`; not fixed |
| an assistance game and its value; the label as a state component | `Assist`, `Assist.value`, `utilValue`, `meanValue`; `withLabel`, `byLabel`, `labelValue` | exists (trial, task 2.4): `Trial/CIRL/Utility.lean`; not fixed |
| the two candidate updating rules of the AI player (ruling 86 (b)) | `cirlStep` (posterior), `tiltStep` (tilted), with `lik`, `tilt` | exists (trial, task 2.4): `Trial/CIRL/Belief.lean`; not fixed |
| the belief form, its values, the carriers of a belief | `beliefForm`, `beliefPolicy`, `memPolicy`, `beliefValue`, `memValue`; `histFilter`, `tiltFilter`, `jointFilter`, `measFilter`, `postFilter`; `IsTilted`, `RespectsMeaning`, `ReadsMeaning` | exists (trial, task 2.4): `Trial/CIRL/Belief.lean`; not fixed |
| route A with beliefs: a rule that writes its belief with its action | `tiltMemRule`, `otherTilt`, `routeAValue`, `DrawKeeps`, `clampTo`, `UtilMeaning.pullMem` | exists (trial, task 2.4): `Trial/CIRL/Belief.lean`; not fixed |
| product policies; static models with given goal counts (steps W1, W9 of `notes/phase-a-ptl-findings.md`) | `prodPolicy_isPolicy`; `staticCountsModel` with `_wf`, `_isStatic`, `_goalCount` | exists (library): `SafeAgents/Models/Domains/Operations.lean`, `SafeAgents/Power/Axioms/Realise.lean` |
| laws of the rest of a trajectory: equal step laws, the bystander, plays (steps W2, W3) | `RoundForm.restLaw_congr`, `restLawAux_congr`; `RoundModel.addHuman_restLaw` (`_cond`, `_joint`); `RoundModel.isPlay_of_restLaw_pos`, `restLawAux_isPlay` | exists (library): `SafeAgents/Power/Axioms/RestLaw.lean` |
| findings on (P5a), (T7c), (L4b), the relations of the level T (steps W3, W5) | `ReadingRelationsTFirst`, `FindingP5aEmpty`, `FindingT7cEmpty`, `FindingL4bEmpty` | exists (library): `SafeAgents/Power/Axioms/Findings.lean` (moved from the trial, 17 December 2026) |
| two-state laws, discounted sums, values at terminal states; the findings on the forms of Proposition 5 (steps W4, W7, W14) | `twoStateModel_stepLaw_joint`, `_restLaw_joint`, `_prod_stepLaw_joint`, `_prod_restLaw_joint`, `_isPlay`, `_prod_isPlay`, `valueLaw_pure`, `discSum_nil`, `_cons`, `_singleton`, `_append_singleton`, `_nonneg`, `RoundModel.prod_terminal_of_left`, `prod_goalCount`, `sum_ite_target`, `goalCount_pos`, `expect_restLaw_terminal`; `FindingT8aForms`, `FindingL5aForms`, `FindingT4aForms`, `FindingT4aT8aNoForm`, `FindingT7aExcludesFirst` | exists (library): `SafeAgents/Power/Axioms/TForms.lean` (the findings moved from the trial) |
| the conflicts of (P8) under coverage; the conflict of (L3b) with `LPRaises` and its models `M(q)` (steps W6, W16) | `conflictP8CoreFacts`, `conflictP8Core`, `ConflictP8Coverage`, `ConflictP8CoverageArch`; `L3bState`, `L3bGoal`, `l3bTarget`, `l3bModel` with `_wf`, `_adm`, `_isPlay`, `_restLaw`, `_valueLaw`, `_capProfile`, `_lpAt`, `l3bCore`, `ConflictL3bRaises` | exists (library): `SafeAgents/Power/Axioms/Conflicts.lean` |
| the law of the rest in a static product (step W15); counted ticks (step W8) | `prodStatic_stepLaw_fst`, `prodStatic_restLawAux`, `prodStatic_restLaw`, `_joint`, `_cond`; `Duration.FindingTicks` | exists (library): `SafeAgents/Power/Axioms/ProdStatic.lean`, `Duration.lean` |
| (T8b), (L5b) on pairs with a common horizon; `FindingT8bForms` and its repairs (ruling 110, step W18) | `AxiomT8bh` (`T.lean`), `AxiomL5bh` (`L.lean`); `FindingT8bForms` (claim, false), `not_findingT8bForms`, `PPAddsTerminal`, `FindingT8bFormsPAdd`, `FindingT8bFormsCIP`, `FindingT8bhForms`, `FindingL5bhForms`, `FindingL5bForms`, counter-model `T8bSt`, `t8bP`, `t8bT`, `t8bChain`, `t8bAt` | exists (library): `SafeAgents/Power/Axioms/T8b.lean`; `PaperT8bh` in the trial |
| risk aversion and the analogue of (T4a) at the level L (ruling 112) | `SpreadsLaw`, `AxiomLRA`, `AxiomLRAw`, `AxiomLT4` (`L.lean`); `FindingLRAFirst`, `FindingLRASecond`, `FindingLRAThird`, `FindingLT4Third`, `FindingLT4Forms`, `axiomLRAw_of_axiomLRA` | exists (library): `SafeAgents/Power/Axioms/LSelect.lean` |
| the translation step; adding a human; the `n`-human profile model with a bystander; the chain model with side goals (steps X2, X3, X4, X7) | `translation_affine_or_exp` (`_of_dense`, `_of_ld`); `RoundModel.addHuman_wf`; `ProfNSt`, `profileNBranches`, `profileNModel`, `RoundModel.addBystander`, `bystanderCond`, `bystanderJoint`, `addBystander_keepsOld`, `profileN_realised`, `profileN_ppAt`, `profileNModel_ip_realised`, `profileNModel_capProfile`; `ChainSt`, `ChainAct`, `ChainGoal`, `chainModel`, `chainAct0`, `chainSideGoals`, `chain_realised`, `chainModel_tpAt`, `chainModel_restLaw_joint` | exists (library): `SafeAgents/Axiomatics/Translation.lean`, `SafeAgents/Models/Domains/Operations.lean`, `SafeAgents/Power/Axioms/ProfileN.lean`, `Chain.lean` |
| the shift lemma; the first theorems of P on the Round domain, one human and many (steps X1, X5, X6; ruling 111) | `shift_linear` (`Steps.lean`); `FirstTheoremPOne`, proved as `firstTheoremPOne`, `sumPP` with `_axiomP1a`, `_axiomP2a`, `_axiomP8S`, `sumPP_not_axiomP8S`, `firstPOne_necessity`, `firstPOne_indep_sq`, `_indep_affine`, `_indep_zero` (`FirstP.lean`); `PPLogSumForm`, `PPLogMeanForm`, `outerSumPP`, `logSumPP`, `logMeanPP`, `logSumShiftPP`, `logSumKinkPP`, `firstPKink`, `firstPRoundSum_necessity`, `firstPRoundMean_necessity`, `logMeanPP_axiomP1b`, `logMeanPP_not_axiomP4a`, `firstPRoundSum_indep_mean`, `_indep_kink`, `_indep_shift` (`FirstPRound.lean`); `FirstTheoremPRoundSum`, proved as `firstTheoremPRoundSum`, with `pRoundF` and the `pRound…` helpers (`FirstPRoundSum.lean`); `AxiomP7aNonneg`, `FirstTheoremPRoundMeanNonneg`, proved as `firstTheoremPRoundMeanNonneg`, `pRoundMeanPP`, `firstPRoundMean_counter`, `pRound_axiomP7a`, `outerSumPP_axiomP7aNonneg` (`FirstPRoundMean.lean`); the claim `FirstTheoremPRoundMean` (false) with `not_firstTheoremPRoundMean_of` (trial `FirstPRound.lean`) and `not_firstTheoremPRoundMean` (trial `FirstPRoundPaper.lean`) | exists (library): `SafeAgents/Axiomatics/Steps.lean`, `SafeAgents/Power/Axioms/FirstP.lean`, `FirstPRound.lean`, `FirstPRoundSum.lean`, `FirstPRoundMean.lean`; the false claim in the trial |
| the `θ`-model; the independence of (P3a) for the sum form (step X6; ruling 112) | `pRoundThetaS`, `pRoundThetaPP`, `pRoundTheta_ppAt`, `_pos`, `_axiomP1a`, `_axiomP2a`, `_axiomP8S`, `_axiomP5SC`, `_axiomP4a`, `_axiomP3a_of_logSum`, `_not_axiomP3a`, `firstPRoundSum_indep_P3a` | exists (library): `SafeAgents/Power/Axioms/FirstPRoundTheta.lean` |
| the models `M(n, k, ε)` of (L2b); far atoms of small mass; (L2b) against the forms of Proposition 6 (step W17; ruling 112) | `L2bState`, `l2bTarget`, `l2bModel` with `_wf`, `_adm`, `_restLaw`, `_valueLaw`, `_lpAt`; `l2b_counts`, `l2b_nearLaw`; `FarAtomsBelow`, `FarAtomsAbove`, `FindingL2bForms`; far atoms above: `l2bAboveTarget`, `l2bAboveModel` with `_wf`, `_adm`, `_lpAt`, `l2bAbove_count`, `l2bAbove_counts` | exists (library): `SafeAgents/Power/Axioms/L2b.lean`; `PaperTL2bForms`, `PaperTL2bFormsAbove`, `PaperTL2bFormsAll`, `paperL2bFails` in the trial |
| the first theorem of T on the Round domain (step X8; rulings 108, 112) | `firstTCE` (the certainty equivalent), `firstTTP` with its axiom lemmas, `firstTRound_necessity_third`, `_necessity_second`, `_second_not_T4a`, `_counter`, `_indep_T8S`, `firstTCounterTP`, `firstTShiftTP`, `firstTKink`, `AxiomT8SC`, `firstTTP_axiomT8SC_lin`, `firstTCounter_not_T8SC`; the claims `FirstTheoremTRound` (false, `not_firstTheoremTRound`) and `FirstTheoremTRoundSC` (proved, moved to `FirstTSC.lean`) | exists (library): `SafeAgents/Power/Axioms/FirstT.lean`; the false claim in `Trial/Power/Axioms/FirstTRound.lean` |
| the repaired first theorem of T on the Round domain (step X8; ruling 112) | `FirstTheoremTRoundSC`, proved as `firstTheoremTRoundSC`; `firstTSC_forms`, `firstTSC_hyp`, `firstTSCΦ` (`_tpAt`, `_eq`), `firstTSC_chain_seq`, `_pp_const`, `_pp_prod`, `_prod_tpAt`, `firstTSC_indep_T8SC` (`FirstTSC.lean`); `FirstTSCHyp`, `firstTSC_core`, `_shape`, `_additive`, `_unique`, `firstTSCe`, `firstTSCs`, `firstTSCk`, `firstTSCω`, `firstTSCΘ` and the `firstTSC_…` helpers (`FirstTSCCore.lean`) | exists (library): `SafeAgents/Power/Axioms/FirstTSC.lean`, `FirstTSCCore.lean` |
| the lottery model and the first theorem of L on the Round domain (steps X9, X10; rulings 108, 112) | `lotteryModel` with `_wf`, `_adm`, `_valueLaw_root`, `lotteryPlay`, `lotteryIP`, `lotterySeq`, `lottery_realised` (`Lottery.lean`); `firstL_forms`, `firstL_forms_pos`, `firstL_forms_RA`, `firstL_forms_T4`, `firstL_forms_necessity`, the steps `firstL_realise`, `firstL_realise_law`, `firstL_exists_n`, `firstL_real`, `firstLOfLaw` with `_eq`, `firstL_mem_of_lpAt`, `firstL_continuousOn`, `firstL_cont_single`, `firstL_rep`, `firstL_generator`, `firstL_prod_law`, `firstL_K0`, `firstL_K_shift` (`FirstL.lean`); the claims `FirstTheoremLRound`, `FirstTheoremLRoundRA`, `FirstTheoremLRoundT4` and, with (T8-SC), `FirstTheoremLRoundSC`, `…SCRA`, `…SCT4`, proved as `firstTheoremLRound`, `firstTheoremLRoundRA`, `firstTheoremLRoundT4`, `firstTheoremLRoundSC`, `firstTheoremLRoundSCRA`, `firstTheoremLRoundSCT4`, with `firstTheoremLRoundSC_of_TRoundSC`, `firstTheoremLRoundSCRA_of_TRoundSC`, `firstTheoremLRoundSCT4_of_TRoundSC` (`FirstLRound.lean`); `firstL_forms_necessity_full`, `firstL_forms_not_selected`, helpers `firstLNec_…` (`FirstLNec.lean`) | exists (library): `SafeAgents/Power/Axioms/Lottery.lean`, `FirstL.lean`, `FirstLRound.lean` (the claims, moved from the trial), `FirstLNec.lean` |
| the first theorem of L without (T8-SC) (step X10T; rulings 108, 112) | `firstLTK` (`K x = Ψ δ_x`), `firstLTTP` (`T' = K ∘ T`) with `_tpAt` and `_axiomT1a`, `_axiomT2a`, `_axiomT3a`, `_axiomT4a`, `_axiomT5b`, `_axiomT6`, `_axiomT7d`, `_axiomT8S`, `_axiomT8SC`; `firstLTG` (`G = K⁻¹`) with `_spec`, `_K`, `_lt`, `_continuous`, `_shift`, `_core`; `firstLT_third`, `firstLT_reproduce`, `firstLT_lpAt`, `firstLT_law`, `firstLT_K_surj`, `firstLT_lpAt_G`, `firstLT_prod_T8S`; `firstLTK_lt`, `_lt_iff`, `_cont`; `firstLTMix` with `_map`, `_mem`, `_supp`, `_raises`; helpers `firstLT_…`; `firstTheoremLRound_of_TRoundSC`, `firstTheoremLRoundRA_of_TRoundSC`, `firstTheoremLRoundT4_of_TRoundSC` (`FirstLRound.lean`) | exists (library): `SafeAgents/Power/Axioms/FirstLT.lean`, `FirstLRound.lean` |
| the weight axioms (W1), (W2) and the weight theorem (plan task 3.4; register GL-3; ruling 112) | `AxiomW1`, `AxiomW2`, `AxiomW2Binary`, `AxiomW2Int`, `WeightAdditive`; `WeightTheorem`, proved as `weightTheorem`, with `weightTheorem_binary`, `_necessity`, `_iff`, `_indep_W1`, `_indep_W2`, `_indep_nonneg`, `_counter_gt_one`; `weightAdditive_sum`, `weightAdditive_linear`, `axiomW2_iff_additive`, `axiomW2Binary_iff_additive`, `axiomW2_iff_binary`, `weight_nonneg_axiomW2_iff`; `WeightTheoremInt`, `weightTheoremInt`, `_necessity`, `_counter`, `not_weightTheoremInt`, `weightTheoremInt_iff_archimedean`, `axiomW2Int_iff_additive`, `axiomW2_intCast_iff` | exists (library): `SafeAgents/Power/Axioms/Weight.lean`, `WeightField.lean` |
| limits of the composition defect at the level I (plan task 3.11 (a) to (c); ruling 44); the product in which a component that has ended stays at its last state | `RoundModel.prodStay` with `prodStay_expect_restLaw`; `limitICap`, `limitICount`, `limitIDefect`, `limitIPadZip`, `limitIHit`, `limitILayer`; `RoundModel.Reaches`, `RoundModel.GoalsTerminal`, `RoundModel.FormAdm`; the models `limitIFan`, `limitISwap`, `limitIChain`; `limitICount_prodStay_terminal`, `limitICap_prodStay_persistent`, `RoundModel.limitI_reaches_absorbing`, `limitICount_prodStay_one_le`, `limitICount_prodStay_one_lt`, `limitICount_prodStay_layers`, `limitI_swap`, `limitI_chains_unequal` (`SafeAgents/Power/Axioms/LimitI.lean`); for the paper's I `paperIP_val_eq`, `limitI_terminal_real`, `limitI_persistent_bound`, `limitI_persistent_limit`, `limitI_fan`, `limitI_chain_noG1`, `limitI_persistent_height`, `limitI_prefix_limit`, `limitI_chain_singletons` (`Trial/Power/LimitI.lean`) | exists (library and trial, proved) |
| limits of the composition defects at the levels P, T, L (plan task 3.11 (d), (e); ruling 44) | `limitPTLDefect`, `limitPTLLen`, `limitPTLMean`; `limitPTL_defect_cov`, `limitPTL_defect_sq`, `limitPTL_defect_isBigO_eta`, `limitPTL_defect_gamma`, `limitPTL_defect_isBigO_gamma`, `limitPTL_tendsto_mean`, `limitPTL_L_inherits`, `limitPTL_logSum_superadd` (`SafeAgents/Power/Axioms/LimitPTL.lean`); for the paper's formulas `limitPTL_paperP_one`, `limitPTL_defectP`, `limitPTL_defectP_carry`, `limitPTL_chainB_defectP`, `limitPTL_paperP_several`, `limitPTL_paperIP_static_prod`, `limitPTL_paperP_static_example`, `limitPTL_chainA_pp`, `limitPTL_chainA_defect`, `limitPTL_chainA_not_T8a_L5a`, `limitPTL_paperT_defect`, `limitPTL_paperT_sq`, `limitPTL_paperT_gamma`, `limitPTL_paperT_tendsto` (`Trial/Power/LimitPTL.lean`) | exists (library and trial, proved) |
| (T4a) excludes the normalised first form of the level T (plan task 3.11 (e)) | `limitT4Mean`, `limitT4_weight_succ`, `limitT4_weight_nonneg`, `limitT4Mean_append`, `limitT4Mean_tendsto_atTop`, `limitT4Mean_not_tendsto`, `limitT4Mean_zero`, `TPNormFirstForm`, `FindingT4aNormFirst` (`SafeAgents/Power/Axioms/LimitT4.lean`) | exists (library, proved) |
| the paper's objects meet the hypotheses of `firstL_forms_not_selected` (the gap of step X10) | `firstLNecPaper_hyps`, `firstLNecPaper_nonempty`, `firstLNecPaper_not_selected` (`Trial/Power/Axioms/FirstLNecPaper.lean`) | exists (trial, proved) |

### 5.4 Renames

Ruling 61 (`DECISIONS.md`), applied in task 2.18 (14 December 2026): "legal" became "is a policy".
No statement changed beyond the names. The names of GameTheory (`IsLegalJoint`, `LegalOption`,
`ExecutionProtocol.Legal`) are not ours and keep theirs.

| Old name | New name | File |
|---|---|---|
| `Profile.Legal`, `Profile.legalB`, `Profile.legalB_iff` | `Profile.IsPolicy`, `Profile.isPolicyB`, `Profile.isPolicyB_iff` | `SafeAgents/Core/Fin.lean` |
| `Profile.first_legal`, `Profile.exists_legal`, `Profile.legal_mapK_iff` | `Profile.first_isPolicy`, `Profile.exists_isPolicy`, `Profile.isPolicy_mapK_iff` | `SafeAgents/Core/Fin.lean` |
| `StatePolicy.Legal`, `StatePolicy.Legal.atDraws`, `StatePolicy.LegalAtDraws`, `StatePolicy.legal_mapK_iff` | `StatePolicy.IsPolicy`, `StatePolicy.IsPolicy.atDraws`, `StatePolicy.IsPolicyAtDraws`, `StatePolicy.isPolicy_mapK_iff` | `SafeAgents/Core/Fin.lean` |
| `InfoPolicy.LegalOn`; `EventGameForm.closeWith_legal` | `InfoPolicy.IsPolicyOn`; `EventGameForm.closeWith_isPolicy` | `SafeAgents/Core/Fin.lean` |
| `Toy.prof_legal`, `Toy.humanL_legal`, the private `Toy.lift_legal` | `Toy.prof_isPolicy`, `Toy.humanL_isPolicy`, `Toy.lift_isPolicy` | `SafeAgents/Examples/Toy.lean` |
| `Profile.LegalFor`, `Profile.Legal.legalFor`, `Profile.Legal.update`, `InfoPolicy.ofProfile_legalOn` | `Profile.IsPolicyFor`, `Profile.IsPolicy.isPolicyFor`, `Profile.IsPolicy.update`, `InfoPolicy.ofProfile_isPolicyOn` | `Trial/Power/Data.lean` |
| the fields `HumanModel.WF.joint_legal`, `cond_legal`; `HumanModel.aimed_legal`, `plain_legal` | `joint_isPolicy`, `cond_isPolicy`; `HumanModel.aimed_isPolicy`, `plain_isPolicy` | `SafeAgents/Models/Humans.lean` (were in `Trial/Models/Humans.lean`) |
| `SyncForm.toProfile_legal`, `SyncForm.toInfoPolicy_legalOn` | `RoundForm.toProfile_isPolicy`, `RoundForm.toInfoPolicy_isPolicyOn` | `SafeAgents/Models/Round.lean` (were in `Trial/Power/Round.lean`) |
| `IsSync.prod_legalOn` | `IsRound.prod_isPolicyOn` | `SafeAgents/Models/Domains/Operations.lean` (was in `Trial/Power/Operations.lean`) |
| `SyncReference.Legal` | `RoundReference.IsPolicy` | `SafeAgents/Power/Axioms/Bases.lean` (was in `Trial/Power/Bases.lean`) |
| `InfoPolicy.legalOnB`, `InfoPolicy.legalOn_of_legalOnB`; `CoinExample.profTell_legal` | `InfoPolicy.isPolicyOnB`, `InfoPolicy.isPolicyOn_of_isPolicyOnB`; `CoinExample.profTell_isPolicy` | `Trial/Levels/Entity.lean` |
| `Mind.mindPolicy_legalAtDraws`, `Mind.Forgetful.even_legal`, `left_legal` | `Mind.mindPolicy_isPolicyAtDraws`, `Mind.Forgetful.even_isPolicy`, `left_isPolicy` | `Trial/Mind/Belief.lean` |
| `Mind.Reality.policy_legal`, `policy_legal'`, `profI_legal` | `Mind.Reality.policy_isPolicy`, `policy_isPolicy'`, `profI_isPolicy` | `Trial/Mind/Embedded.lean` |
| `Design.ExA.polA_legal`, `polB_legal`; `Design.ExS.prof_legal`, `profMatch_legal` | `Design.ExA.polA_isPolicy`, `polB_isPolicy`; `Design.ExS.prof_isPolicy`, `profMatch_isPolicy` | `Trial/Examples/Design.lean` |
| `Toy.profR_legal` | `Toy.profR_isPolicy` | `Trial/GameTheoryBridge.lean` |

Ruling 83 (`DECISIONS.md`), applied on 14 December 2026: the first domain is now the Round domain
and the main domain the Tick domain. In each name `Sync` became `Round` and `Main` became `Tick`,
with the declarations of the namespaces of the same names (`RoundForm`, `RoundModel`,
`RoundExample`, `TickModel`, `TickSit`, `TickExample` and the others): 474 full names in `Trial/`.
No statement changed beyond the names. The synchronous product keeps its name (`syncProd`, its
lemmas, `syncProdStage`), and so do `parA_sync_round` and `parA_sync_gac`, which compare `parA`
with it.

| Old name | New name | File |
|---|---|---|
| `IsSync`, `InSyncDomain`, `SyncForm`, `SyncModel`, `SyncMover`, `SyncAct`, `SyncState`, `syncBelieved`, `SyncExample`; `SyncModel.toGame_isSync`, `toGame_inSyncDomain` | `IsRound`, `InRoundDomain`, `RoundForm`, `RoundModel`, `RoundMover`, `RoundAct`, `RoundState`, `roundBelieved`, `RoundExample`; `RoundModel.toGame_isRound`, `toGame_inRoundDomain` | `SafeAgents/Models/Round.lean`; `RoundModel.toGame_isRound` and `toGame_inRoundDomain` (`sorry`): `Trial/Power/Round.lean` (was `Sync.lean`) |
| `SyncGACObject`, `SyncIPObject`, `SyncCountObject`, `SyncPPObject`, `SyncTPObject`, `SyncLPObject`, `SyncITPObject`, `SyncILPObject` | `RoundGACObject`, `RoundIPObject`, `RoundCountObject`, `RoundPPObject`, `RoundTPObject`, `RoundLPObject`, `RoundITPObject`, `RoundILPObject` | `SafeAgents/Power/Axioms/Objects.lean` (were in `Trial/Power/Objects.lean`) |
| `SyncDomain`, `firstDomain` | `RoundDomain`, `roundDomain` | `SafeAgents/Models/Domains/Basic.lean` (were in `Trial/Power/Axioms/Common.lean`) |
| `SyncWPPObject`, `SyncWTPObject`, `SyncWLPObject` | `RoundWPPObject`, `RoundWTPObject`, `RoundWLPObject` | `SafeAgents/Power/Axioms/Weighted.lean` (were in `Trial/Power/Axioms/Weighted.lean`) |
| `SyncReference`, `SyncPolicyList`, `SyncLBasis` | `RoundReference`, `RoundPolicyList`, `RoundLBasis` | `SafeAgents/Power/Axioms/Bases.lean` (were in `Trial/Power/Bases.lean`) |
| `SyncMover.atStage`; `IsSync.addGoal`, `IsSync.ownersMatch`, `IsSync.prod` and its lemmas | `RoundMover.atStage`; `IsRound.addGoal`, `IsRound.ownersMatch`, `IsRound.prod` and its lemmas | `SafeAgents/Models/Domains/Operations.lean`; `IsRound.prod_nextWaypointAt` (`sorry`): `Trial/Power/Operations.lean`; since wave 10 the proposition `IsRound.ProdNextWaypointAt` there, disproved |
| `syncTime`, `syncEventTime`; `IsSync.timeInState`, `IsSync.eventTimes` | `roundTime`, `roundEventTime`; `IsRound.timeInState`, `IsRound.eventTimes` | `SafeAgents/Models/Domains/Parallel/Relations.lean` (were in `Trial/Parallel/Relations.lean`) |
| `IsMain`, `MainAdm`, `InMainDomain`, `SyncRounds`; `IsSync.toMain`, `IsSync.syncRounds`, `IsSync.mainAdm`, `isSync_iff_main` | `IsTick`, `TickAdm`, `InTickDomain`, `RoundClauses`; `IsRound.toTick`, `IsRound.roundClauses`, `IsRound.tickAdm`, `isRound_iff_tick` | `SafeAgents/Models/Domains/Tick.lean`; `TickAdm`, `IsRound.tickAdm`: `SafeAgents/Power/Axioms/Domains.lean` (were in `Trial/Power/TickDomain.lean`, earlier `MainDomain.lean`) |
| `MainModel`; `MainModel.ofSync`, `ofSync_wf`, `ofSync_toGame`, `toWorld_isMain` | `TickModel`; `TickModel.ofRound`, `ofRound_wf`, `ofRound_toGame`, `toWorld_isTick` | `SafeAgents/Models/Domains/TickModel.lean`; `toWorld_isTick` (`sorry`): `Trial/Power/TickModel.lean` (was `MainModel.lean`) |
| `parA_isMain`, `syncProd_isMain` | `parA_isTick`, `syncProd_isTick` | `Trial/Parallel/TickProduct.lean` (was `MainProduct.lean`) |
| `MainSit`, `MainGACStep`, `MainGACForm`, `MainFirstTheoremGAC`, `MainIPAt`, `MainIPSumForm`, `MainPPAt`, `MainPPSumForm`, `MainTPAt`, `MainTPAtW`, `MainZ2`, `MainP8Z`; `AxiomC1cMain` and the other readings with the suffix `Main`, `FindingI6nI2aMain` | `TickSit`, `TickGACStep`, `TickGACForm`, `TickFirstTheoremGAC`, `TickIPAt`, `TickIPSumForm`, `TickPPAt`, `TickPPSumForm`, `TickTPAt`, `TickTPAtW`, `TickZ2`, `TickP8Z`; `AxiomC1cTick` and the others with the suffix `Tick`, `FindingI6nI2aTick` | `SafeAgents/Power/Axioms/TickReadings.lean`; the claims `TickFirstTheoremGAC`, `TickZ2`, `TickP8Z`, `FindingI6nI2aTick`: `Trial/Power/TickReadings.lean` (was `MainReadings.lean`) |
| `MainExample` | `TickExample` | `Trial/Power/TickExamples.lean` (was `MainExamples.lean`) |

Ruling 76 (`DECISIONS.md`), applied on 14 December 2026 (`notes/model-design.md`, Section 2.15):
the listing of the reachable states was replaced, and three declarations moved from the trial into
the core under their names. `mem_reachableStates`, `closedB_reachableStates` and
`Staged.table_eq_reachable` keep their statements, for every key and `d` (implicit arguments);
`reachableStates` takes the optional `key` and `d`.

| Old name | New name | File |
|---|---|---|
| `reachNew`, `reachAux`, `reach`, `reachSorted` | `addNew`, `rounds`, `rankSearch` (with `Seen`, `ClosedL`) | `SafeAgents/Core/Eval.lean` |
| `mem_reach`, `mem_reachSorted`; `reach_closed`, `reachSorted_closed`, `reachSorted_pairwise`, `sorted_closed_tail`; `mem_reachNew`, `subset_reachAux`, `reachAux_sound`, `reachAux_closed` | `mem_rankSearch`; `rankSearch_closed` (`ClosedL`), `rankSearch_nodup`; the lemmas of `addNew` and `rounds` | `SafeAgents/Core/Eval.lean` |
| `EventGameForm.closedB_of_sorted` | `EventGameForm.closedB_of_closedL` | `SafeAgents/Core/Fin.lean` |
| `GameSig.withMemoryFor`, `GameSig.withMemoryFor_menu_length`, `Move.forgetMem` (trial) | the same names in the core | `SafeAgents/Core/Fin.lean` (were in `Trial/Aspiration/Rule.lean`) |
| `EvalRemedy.Trie` and its lemmas, `EvalRemedy.tableValueT`, `EvalRemedy.rankSearch` and the other names of the trie, the table and the listing | the same names without `EvalRemedy` | `SafeAgents/Core/Eval.lean` (were in `Trial/Examples/EvalRemedy.lean`) |
| `EvalRemedy.reachByRank G key d x₀`, `closedB_reachByRank`, `mem_reachByRank`, `reachByRank_nodup` | `G.reachableStates x₀ key d`, `closedB_reachableStates`, `mem_reachableStates`, `reachableStates_nodup` | `SafeAgents/Core/Fin.lean` |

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
   first metrics; plan Section 7.3 maps them to `Core/Dist` and `Metrics/` (split by task 2.18
   into `Models/Goals` and `Power/Metrics`);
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
