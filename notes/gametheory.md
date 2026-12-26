# Notes on elazarg/GameTheory (plan task 0.2)

Draft for `notes/gametheory.md`, 3 December 2026. Status: draft for Checkpoint 0. Nothing in it was
compiled; the items that need one small build are listed in Section 8.2.

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. In this note "legal" is mostly GameTheory's
word (`IsLegalJoint`, `LegalOption`); said of a profile of this library, it means "a policy".*

## Summary

- **What it is.** A Lean 4 library for finite and discrete game theory by one author, Apache 2.0, on
  Lean and Mathlib `v4.36.0` (the framework's versions), released by tags named after the Lean
  version. Two cores: a static `GameForm`, and a state-based `ExecutionProtocol` with a separate
  `InformationModel`, into which the game languages compile (Sections 1 to 3).
- **Scalars.** Every law is a Mathlib `PMF` (masses in ℝ≥0∞, total mass one); utilities and values
  are real; exact ℚ arithmetic lives in a separate executable layer. No game or probability
  definition is over a generic field; such a layer for expectations was tried there and dropped,
  and a generic scalar hierarchy is a declared non-goal. There is no ambiguity, no time and no
  discounting inside kernels. The plan's "probability is finitely supported" is outdated
  (Section 2.4).
- **Reuse.** Nothing in our generic-field core can be defined through its types. The connection is
  by bridge theorems for real scalars, rate 0, a start state and resolved ambiguity, with
  `FOSG.Game` as the target; eleven statements are sketched (Section 4). Its serialisation of
  simultaneous moves corresponds, for real scalars, to our planned theorems on hidden sub-moves
  (tasks 3.1 and 4.4).
- **What the comparison shows about our plan.** The plan lacks a law that ties available actions to
  the mover's information; GameTheory and the responsibility library both have it, and in general
  neither a bridge nor the tree view exists without it (Section 5.3).
- **Recommendation for L8** (Section 6). Keep GameTheory out of the main library for good; put the
  bridges into a separate Lake library of the same package; add the requirement at the start of
  Stage 2 for one trial bridge, after an interface has been discussed with the maintainer
  (Section 5.4); write all framework files as ordinary (non-module) files for now and record that
  as a representation choice; let the main library follow Mathlib's tags and the bridge library
  GameTheory's.
- **Responsibility library and `v4.36.0`** (Section 7). The build needs two pin lines and a new
  manifest. A trial compiled all 342 modules without a change to a library source file. 432 uses of
  deprecated names are warnings today.
- **Plan corrections:** Appendix A. **Open questions:** Section 8.

## 0. Sources, method, conventions

- Inputs: the reports `gt-design.md`, `gt-prob.md`, `gt-protocol.md`, `gt-strands.md` and
  `gt-tooling.md` in `/home/user/stage0/reports/`. Each ends with a section "Verification" by an
  independent checker. Where a verification corrected a claim, the corrected form is used here; two
  claims were refuted and are dropped (that `lake build --wfail` is usable on our own targets once a
  dependency has warnings; one wrong quotation).
- Own checks (3 December): every statement on which a recommendation rests was re-read in the
  sources. Recomputed: the module headers of both libraries, the import closures of Section 3.4, the
  counts of Section 7. Two read-only network queries: `git ls-remote` on GameTheory, and 22 files
  fetched at the commit of tag `v4.36.0` and compared with the local checkout (Section 3.2).
  No Lean, Lake or elan command was run.
- GameTheory was read at commit `8aab006e` (branch `main`, 17 November 2026; `git log`).
- Abbreviations. `GT/` = `/home/user/elazarg/gametheory`; `G/` = `GT/GameTheory/`; `P/` =
  `G/Protocol/`; `L/` = `G/Languages/`. `ML/` = Mathlib `v4.36.0` in
  `/home/user/lean_safe_agent_design/.lake/packages/mathlib`. `RT/` = the responsibility library
  (`/home/user/responsibility_theory`, commit `3b9918d`). `FW/` = the framework repository
  (`/home/user/lean_safe_agent_design`); "plan l. n" = line n of `FW/plan.md`. `TC/` = sources of
  the Lean `v4.36.0` toolchain (`~/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean`).
  `MT` = `FW/literature/empo-paper/adt2026/main_text.tex`.
- Statements are marked **Fact**, **Proposal**, **Guess** or **Not established** where the kind is
  not clear from the context. Lean fragments on our side are sketches and were not compiled; their
  names are provisional.
- This note names a few files of the private responsibility library (Section 7), to the same extent
  as the note on that library does.

## 1. What GameTheory formalises (a)

**Scope (fact).** "A Lean 4 library for finite and discrete game theory, built on Mathlib. Static
and sequential games share one semantic core: a single deviation API carries Nash, correlated,
Bayesian, and refinement results; the language encodings compile into that core; and the executable
algorithms are tied to their specifications by correctness theorems" (`GT/README.md:5-9`). An
optional separate package proves complexity results (`GT/README.md:9-10`, `:107-108`).

**Architecture (facts).** The "one semantic core" has two parts.

1. A static, utility-free `GameForm` with one equilibrium predicate; Nash, mixed Nash, correlated
   and coarse correlated equilibrium and strong Nash are choices of its arguments
   (`G/Core/Form.lean:34-38`; `G/Core/Deviation.lean:120-131`).
2. One state-based `ExecutionProtocol` with a separate `InformationModel`
   (`P/Execution.lean:51-74`; `P/Information.lean:353-365`). Extensive-form games, factored-observation
   stochastic games (FOSG), multi-agent influence diagrams, Bayesian games and multi-round
   monitoring games are specialisations of this pair or compile into it: "There is deliberately no
   FOSG-specific runner, history, strategy, utility, or solution predicate" (`L/FOSG.lean:11-12`);
   an extensive-form game "is not given a second tree evaluator" (`L/EFG.lean:6`). Protocols
   compile into the static core (`P/Strategic.lean:92`, `:140`, `:159`).

**Coverage (fact, from the library's own indexes as read by `gt-design.md` Section 1):** equilibrium
and response concepts, learning, zero-sum games, social choice, epistemic theory (partition
knowledge, common knowledge, Aumann's agreement theorem), Kuhn-type theorems, backward induction,
Zermelo, subgame perfection, existence of sequential and weak perfect Bayesian equilibria, repeated
and stochastic games, mechanisms and information design, matching, bargaining, cooperative games,
and exact algorithms over ℚ with correctness theorems (`GT/docs/CapabilityMatrix.md:41-182`;
`GT/docs/DeliveryLedger.md:32-147`).

**Not in the library (facts, whole-tree text searches of `gt-strands.md` Section 0 and
`gt-protocol.md` Section 5, both repeated by their checkers):** no Markov decision process or
partially observed one as an object; nothing on human power, responsibility, assistance games,
active inference or aspiration-based rules; no elimination of states, lumping, bisimulation, options
or semi-Markov models; no non-probabilistic uncertainty (no hit for "credal", "Knightian", sets of
priors; "ambigu" only in other senses); no continuous time; measurable games and laws on infinite
paths are outside the core (`GT/README.md:176-180`). "Power index" there means voting power
(`G/Cooperative/ShapleyShubik.lean:25`), "robust" means price-of-anarchy bounds
(`G/Core/RobustWelfare.lean`).

**Size (facts; `git ls-files`, recounted).** 1,247 Lean files: 991 under `G/` (of these 186 in
`Tests/`, 169 in `Experimental/`, 66 further `*Test` fixtures), 252 in the optional package
`GT/extensions/complexity/`, the rest drivers and the Lake file. The default build covers the two
umbrella modules `GameTheory` and `GameTheory.Math` and their imports: 158 modules
(`GT/lakefile.lean:44-50`, `:64-68`; count of `gt-tooling.md` Section 5, confirmed by its checker).
The plan's "about 1,250 Lean files" (plan l. 1150) is right for the repository and misleading as a
measure of what a client compiles (Section 3.4).

## 2. How it represents games, probabilities, information, strategies and policies (b)

Every place cited in this section was opened for this note. Universe annotations and docstrings are
left out of the Lean fragments.

### 2.1 Static core

| Notion | Declaration | Place |
|---|---|---|
| strategy and outcome carriers | `structure GameSignature (ι) where Strategy : ι → Type us; Outcome : Type uo`. "This module deliberately imports no probability" | `G/Core/Signature.lean:33-37`, `:16-18` |
| profile; a group's part of it | `abbrev Profile sig := ∀ i, sig.Strategy i`; `abbrev Subprofile sig (members : Finset ι) := (i : {i // i ∈ members}) → sig.Strategy i.1` | `G/Core/Signature.lean:45`, `:49-50` |
| changing one player's or a group's strategy | `Profile.update`, `Profile.override` | `G/Core/Signature.lean:89-97` |
| game form (no utilities) | `structure GameForm (ι) where sig : GameSignature ι; play : Profile sig → PMF sig.Outcome` | `G/Core/Form.lean:34-38` |
| utility, separate from the form | `abbrev Utility sig := sig.Outcome → ι → ℝ`; "Expected utility stays specialized to `ℝ`" | `G/Core/Utility.lean:32`, `:11-13` |
| preference | `abbrev WeakPreference Agent Outcome` (a ranking of laws on outcomes); `euPreference` derived from a utility | `G/Core/Preference.lean:31-32`; `G/Core/ExpectedUtility.lean:140-145` |
| deviations | `structure DeviationScheme sig Deviator` with `members : Deviator → Finset ι` and local deviations on the members' sub-profile | `G/Core/Deviation.lean:40-48` |
| equilibrium | `def IsEquilibrium F weaklyPrefers (statusQuo : PMF (Profile F.sig)) D : Prop`: "the library's only equilibrium-of-a-law predicate" | `G/Core/Deviation.lean:120-131` |

### 2.2 Sequential core: execution

```lean
structure ExecutionProtocol (ι : Type uι) where            -- P/Execution.lean:51-74
  State : Type us
  Action : ι → Type ua
  init : State
  active : State → ι → Prop
  available : (state : State) → (i : ι) → Set (Action i)
  terminal : State → Prop
  step : (state : State) →
    { joint : ∀ i, Option (Action i) //
      ¬ terminal state ∧ IsLegalJoint (active state) (available state) joint } → PMF State
  progress : ∀ state, ¬ terminal state →
    ∃ joint, IsLegalJoint (active state) (available state) joint
```

- **Who moves.** `active` is a predicate on (state, player); any number of players may be active, so
  simultaneous moves are native. A joint action is legal "when every active player supplies an
  available action and every inactive player supplies none" (`IsLegalJoint`, `P/Execution.lean:41-47`).
- **Actions.** One action type per player and an availability set per state, as in our L3.
  Legality is carried by types: `step` accepts legal joint actions only.
- **Chance** is not a player: "Chance is carried by the transition law. A state where nobody is
  active is legal for the no-op joint action, and `step` may still return a nondegenerate law"
  (`P/Execution.lean:14-16`; `IsChance`, `chanceLaw`, `:188-193`). The step after a player's action
  may also be random; `HasExplicitChance` is an optional certificate that it is not
  (`P/ExplicitChance.lean:25`).
- **One initial state** (`init`). Histories are data: `StepEvent` (`:294`), the inductive family
  `Trace : E.State → Type` (`:313`), `History` = a state with a trace reaching it
  (`P/History.lean:43`).
- **No utilities, rewards, time or discounting** in the protocol. Values are folded along a trace
  from a valuation of steps, for any additive type: `Trace.valueSum [Zero α] [Add α]
  (value : E.StepEvent → α)` (`P/History.lean:103-117`).
- **Laws are in the types**: legality is a subtype, `progress` is a field, normalisation is `PMF`.

Runners (all noncomputable): `runFor` with a `Chooser`, a legal joint action per non-terminal state
(`P/Execution.lean:202-212`); `runHistoryFor` with a `HistoryChooser` (`P/History.lean:175-187`);
`runRandomizedFor` with a `RandomizedChooser`, "a law over legal joint actions" per history, which
need not be a product over players (`P/Randomized.lean:36-56`).

### 2.3 Sequential core: information, strategies, policies

```lean
structure InfoSignals (E : ExecutionProtocol ι) where       -- P/Information.lean:140-161
  PublicSignal : Type up
  PrivateSignal : ι → Type uq
  initialPublic : PublicSignal
  initialPrivate : (i : ι) → PrivateSignal i
  publicSignal : StepEvent E → PublicSignal
  privateSignal : (i : ι) → StepEvent E → PrivateSignal i
  InfoState : ι → Type uk
  initInfo : (i : ι) → PrivateSignal i → PublicSignal → InfoState i
  pushInfo : (i : ι) → InfoState i → Option (E.Action i) → PrivateSignal i →
    PublicSignal → InfoState i

structure InformationModel (E : ExecutionProtocol ι) extends InfoSignals E where   -- :353-365
  menu : (i : ι) → InfoState i → Set (Option (E.Action i))
  menu_adequate : ∀ (i : ι) {state : E.State} (trace : Trace E state)
      (choice : Option (E.Action i)),
    choice ∈ menu i (toInfoSignals.infoOf i trace) ↔ LegalOption E state i choice
```

- **Signals are deterministic read-outs of a realised step** (source, joint action, target):
  "Nothing here can change a transition" (`P/Information.lean:138-139`). Random observations must
  be written into the state. This agrees with our decision 12.
- **The information state is a fold along the history**, `infoOf` (`P/Information.lean:173-178`),
  not a function of the state: indexing by states "would presuppose that a state summarizes
  everything a player remembers. That is a history-sufficiency or Markov property, distinct from
  perfect recall" (`:49-54`). Our `b_i : X → B_i` is the special case in which the state stores the
  memory.
- **The menu law.** The information state fixes whether the player moves and what it may choose,
  after every history from `init`: "a player who cannot tell whose turn it is could not act at all"
  (`P/Information.lean:20-31`). `menu_adequate` is a field, so no `InformationModel` exists without
  this law.
- **Policies** are functions of the information state only, with values in the menu:

  | Kind | Definition | `P/Information.lean` |
  |---|---|---|
  | choice at an information state | `Choice i info := { choice : Option (E.Action i) // choice ∈ M.menu i info }` | 383-384 |
  | pure | `Policy i := (info : M.InfoState i) → M.Choice i info` | 396 |
  | behavioural | `BehavioralPolicy i := (info : M.InfoState i) → PMF (M.Choice i info)` | 699-700 |
  | mixed | `MixedPolicy i := PMF (M.Policy i)` | 709 |

  A behavioural profile draws the movers' choices independently; it is run by
  `runBehavioral policies fuel : PMF E.History` (`P/Information.lean:969`), which is the randomised
  runner applied to `M.randomizedChooser policies` (`:939`). `runMixed` is at `:1159`.
- **Information sets and beliefs** are derived: `InfoSet i info : Set E.State` (`:1179`),
  `BeliefOn` (`:1198`). Bayes beliefs at information sets need positive mass (`bayesBelief`,
  `P/BehavioralBayes.lean:97`).
- **Recall** is a family of predicates, not a field:

  | Predicate | Content | Place |
  |---|---|---|
  | `PerfectRecall` | equal information after two histories ⇒ equal record of the player's own (information state, action) pairs | `P/Information.lean:293-306` |
  | `DecisionRecall` | the same, required only between histories of one genuine decision site | `P/DecisionRecall.lean:31-33` |
  | `ActsOnceAtEachInfoState` | no player acts twice at one information state along a history | `P/Information.lean:316-321` |
  | `ActsOnceWhereItMatters` | the same, except where the menu has one option | `P/Information.lean:619` |
  | `ConstrainsAlike` | equal information ⇒ the same set of pure policies consistent with the own-play record | `P/PolicyRandomization.lean:73` |

  Proved: `PerfectRecall ⇒ DecisionRecall ⇒ ActsOnceAtEachInfoState ⇒ ActsOnceWhereItMatters`
  (`P/DecisionRecall.lean:35`, `:126`, `:147`); `PerfectRecall ⇒ ConstrainsAlike`
  (`P/PolicyRandomization.lean:80`), and from no weaker predicate (`gt-protocol.md`, verification
  of D3).
- **Kuhn-type results** are equalities of history laws for every fuel: behavioural → mixed under
  `ActsOnceWhereItMatters` (`runMixed_toMixed`, `P/PolicyRandomization.lean:1008`); mixed →
  behavioural under `ConstrainsAlike` (`runMixed_toBehavioral`, `:1170`). Both need `[Fintype ι]`.

### 2.4 Probabilities and scalars

| Quantity | Type | Place |
|---|---|---|
| every law (outcomes, transitions, behavioural policies, beliefs) | Mathlib's `PMF α := { f : α → ℝ≥0∞ // HasSum f 1 }`; support may be countably infinite | `ML/Mathlib/Probability/ProbabilityMassFunction/Basic.lean:45-46`; `GT/README.md:166-167`; `GT/AGENTS.md:194-195` |
| kernels | plain functions into `PMF`; no kernel type | `P/Execution.lean:68-71`; `G/Stochastic/Basic.lean:27` |
| utilities, payoffs, values | ℝ | `G/Core/Utility.lean:32`; `P/Backward.lean:229` |
| expectation | `expect (μ : PMF α) (f : α → ℝ) : ℝ := ∑' a, (μ a).toReal * f a`, total: "the expectation when `PayoffIntegrable μ f` holds and `0` otherwise" | `G/Math/Probability/Expectation.lean:14`, `:61-66` |
| comparison of laws | extended reals (`extendedExpect`, `euPreference`) | `G/Math/Probability/ExtendedExpectation.lean:45-46`; `G/Core/ExpectedUtility.lean:140-145` |
| discounting | a real factor applied to values by the consumer: `normalizedDiscountedSum discount payoff := (1 - discount) * ∑' t, discount ^ t * payoff t`; one-step return `(1 - β) * stage + β * expect …` | `G/Math/Discounted.lean:19-20`; `G/Stochastic/OneStep.lean:73-76` |
| exact computation | ℚ, in a separate executable layer: `TableGame` with `payoff : … → ℚ`, mixed strategies as weight functions with a Boolean law check, tied to the real semantics by `toMixed` and `expectedUtility_toMixed` | `G/Finite/Algorithm.lean:32-40`; `G/Finite/Correctness.lean:270`, `:318` |
| generic ordered field | only in game-free mathematics under `G/Math/` (17 files mention `IsStrictOrderedRing`; none elsewhere under `G/`), with our class triple: `[Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]` | `G/Math/LinearInequality.lean:46`; my search |

History of the choice (facts). A finite-support type `FinDist` was adopted on 22 July 2026 and
removed again: "Use ordinary Mathlib PMF for discrete game and protocol semantics. Finite support
belongs on the operations and theorems that need it … Remove the parallel `FinDist` operation
algebra" (`GT/docs/decisions/D62-general-pmf-restoration.md:10-14`, adopted 25 September 2026). The
reversal touched "335 of 500 baseline Lean files" (`GT/docs/PMFRestorationDesign.md:250`). A
scalar-generic layer for finite expectations was tried and dropped: "The
two paths share no lemma, so a scalar-polymorphic layer would have added a parameter without
removing a theorem" (`GT/docs/decisions/D4-form-preference-utility.md:70-78`). "A generic scalar
hierarchy for all payoff theorems" is a listed non-goal (`GT/docs/GameTheory2Design.md:2042`), and
an abstract probability carrier is excluded (`GT/AGENTS.md:135-136`;
`D62-general-pmf-restoration.md:57-58`).

### 2.5 Termination and backward induction

- Termination is a certificate, not stored data: `BoundedHorizon` (`P/Execution.lean:329`);
  `WellFoundedPlay := WellFounded E.Successor` (`P/Backward.lean:99`), where `Successor` ranges over
  transitions of positive probability under any legal joint action (`:74-76`);
  `WellFoundedHistories`, the same on reachable histories (`P/RandomizedBackward.lean:37`).
- A rank discharges it: `wellFoundedPlay_of_rank (rank : E.State → ℕ) (hdrop : ∀ source target,
  E.Successor target source → rank target < rank source) : E.WellFoundedPlay`
  (`P/Backward.lean:104-106`).
- Recursion: `backwardRec` (`P/Backward.lean:117`); terminal law `backwardLaw` and real value
  `backwardValue certificate chooser (payoff : E.State → ℝ) state` for a pure state chooser
  (`:139`, `:229`); for behavioural profiles the terminal history law `runBehavioralTerminalFrom`
  (`P/BehavioralTerminal.lean:34-38`), equal to the fuelled runner under a bounded horizon
  (`:51-58`).
- "The solution of the backward recursion is the run law": `runRandomizedFor_readout_eq`
  (`P/ContinuationLaw.lean:27-40`). Given `rank : E.State → ℕ` with `rank state = 0 → terminal
  state` and a strict drop along supported steps, every family `law : E.State → PMF Ω` that equals
  `PMF.pure (readout state)` at terminal states and satisfies the one-step equation equals the
  read-out of the run once `rank ≤ fuel`.
- Markov-chain view: if a state kernel agrees with "draw, then step", the state law of the run is
  the iterate of that kernel (`runRandomizedFor_map_state`, `P/StateKernel.lean:27-34`).
- There is no linear solver, no sub-probability kernel, no elimination and no lumping
  (`gt-prob.md` 3.3, confirmed).

### 2.6 Languages and neighbouring objects

| Object | What it is | Place | Fits our event game form? |
|---|---|---|---|
| `FOSG.Game` | exactly `execution : ExecutionProtocol ι` and `information : InformationModel execution` | `L/FOSG.lean:29-33` | yes: the bridge target (Section 4.3) |
| `EFG.Game` | the same plus `treeShaped` and `singleMover` | `L/EFG.lean:34-46` | only after unfolding (states := histories) |
| `FOSGToEFG.toEFG G order` | serialises each simultaneous round into "one hidden selection slot per source player and one resolver step", with equality of history laws and invariance under the order | `L/Bridges/FOSGToEFG.lean:6-7`, `:840`, `:2112-2120`, `:2260-2273` | it is our "simultaneity as hidden sub-moves", for real scalars |
| `Stochastic.Game` | `State`, `Action`, `transition : State → (∀ i, Action i) → PMF State`, `stageUtility … → ℝ`; its protocol has `active := True`, `available := Set.univ`, `terminal := False` | `G/Stochastic/Basic.lean:21-29`; `G/Stochastic/PerfectMonitoring.lean:43-50` | no: the EMPO paper's game form has state-dependent action sets and terminal states and is acyclic (`MT:140-143`) |
| `Protocol.Tree` | inductive tree with `leaf`, binary `chance (law : PMF Bool)` and `node`; no information sets | `P/Tree.lean:38-47` | no substitute for the tree type of `RT` (no information sets, no ambiguity nodes) |
| `BayesianGame`, `Languages.Bayesian.execution` | a common prior on type profiles; an initial chance step draws the types | `G/Core/Bayesian.lean:30`; `L/Bayesian.lean:67` | pattern for "a hidden label drawn by an initial chance move" |
| `MultiRound.MonitoringGame` | simultaneous rounds, stored horizon, a stochastic signal law, sampled signals kept in the state | `L/MultiRound/Monitoring.lean:38-58` | pattern for "observations are state" |
| `Intrinsic.Model` | agents, nature, information as a `Setoid`; no time order, no probability | `L/Intrinsic.lean:35-44` | probability-free; pattern for "one mover per move" |
| knowledge | `cell`, `IsSelfEvident`, `Knows`, `CommonKnowledgeAt` on a `Setoid`; imports two Mathlib files on sets | `G/Epistemic/Knowledge.lean:10-11`, `:24`, `:52`, `:78`, `:157` | probability-free; usable on any state type |

## 3. Versions, licence, releases, maintenance, working method (c)

### 3.1 Versions and package settings (facts)

| Item | Value | Place |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0` | `GT/lean-toolchain:1` |
| Mathlib | tag `v4.36.0`, commit `fc4f59e5…`, required last | `GT/lakefile.lean:41-42`; `GT/lake-manifest.json` |
| Framework skeleton | the same toolchain and the same Mathlib commit; all nine packages of our manifest have the revisions of GameTheory's manifest | `FW/lean-toolchain`; `FW/lakefile.toml:11-14`; both manifests compared |
| Further dependency | `fixed-point-theorems` at `29c7c8a0…` (Brouwer, Kakutani); "Only the analytic root may import from it" | `GT/lakefile.lean:34-39` |
| Package version | `4.36.0`, equal to the Lean version | `GT/lakefile.lean:21` |
| `fixedToolchain := true`, `requiresModuleSystem := true` | set | `GT/lakefile.lean:29-30` |
| Lean options of its libraries | `warningAsError`, `relaxedAutoImplicit false`, `backward.privateInPublic`, `linter.checkUnivs false`, `maxSynthPendingDepth 3` | `GT/lakefile.lean:5-18` |
| File format | every authored file is a `module` file with `public import` and `@[expose] public section` (994 of 994 files under `G/`, the root file and `GT/lint/`; my check of the first code line) | `GT/AGENTS.md:207`; `GT/docs/ModuleMigration.md:8-11` |
| Responsibility library, for comparison | Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`; 343 library files, none a `module` file | `RT/lean-toolchain`; `RT/lakefile.toml:11-14`; my check |

### 3.2 Licence, citation, releases (facts)

- **Licence.** Apache License 2.0 (`GT/lakefile.lean:27-28`; `GT/README.md:218`; `GT/LICENSE`).
  `GT/NOTICE` names the copyright holder ("Copyright (c) 2025-2026 Elazar Gershuni", `:2`) and two
  adapted sources (MathEconLib, Apache 2.0, `:6-9`; VegasCore, MIT, `:23-26`). Our repository is
  Apache 2.0 too. Copying code is allowed with attribution; `NOTICE` must then be carried along.
- **Citation.** `GT/CITATION.cff:4-8`: title "GameTheory: formalized game theory in Lean 4", author
  Elazar Gershuni, version "4.36.0"; no date, no DOI. "Include the tag or commit you used"
  (`GT/README.md:214-216`).
- **Release policy.** "GameTheory follows Mathlib releases … Use the same toolchain in your project,
  and match any Mathlib requirement you declare yourself to GameTheory's. … Pin it to a release tag
  or a commit. Release tags are named after the Lean version they build with"
  (`GT/README.md:14-20`).
- **Tags on the remote** (`git ls-remote`, 3 December 2026): `v4.32.2`, `v4.33.1`, `v4.34.0`,
  `v4.34.0-r1`, `v4.34.1`, `v4.35.0`, `v4.36.0`, and `v1-final` (the predecessor library). Tag
  `v4.36.0` is on commit `c20fa93c`; `main` is at `8aab006e`. **Not established:** which of the two
  commits is the later one (the local clone has one commit). **Checked:** 22 files fetched at
  `c20fa93c` are byte-identical to the checkout, among them every Lean file from which Sections 2
  and 4 quote a bridge target (`P/Execution`, `Information`, `Backward`, `ContinuationLaw`,
  `StateKernel`, `Randomized`, `BehavioralTerminal`, `DecisionRecall`, `PolicyRandomization`;
  `L/FOSG`, `L/EFG`, `L/Bridges/FOSGToEFG`; `G/Math/Probability/Simplex`, `Expectation`;
  `G/Math/DAG`, `G/Math/LinearInequality`; `G/Core/Signature`, `Form`, `Deviation`;
  `G/Epistemic/Knowledge`), and `README.md`, `AGENTS.md`. The line numbers of this note therefore
  hold at the tag as well.
- **Upgrade lag.** The Mathlib commit of tag `v4.36.0` is dated 16 November 2026 and GameTheory's
  `main` was on 4.36.0 on 17 November (`gt-tooling.md` 3.4). One lessons note per upgrade exists for
  4.34, 4.35 and 4.36 (`GT/docs/Lean434BumpLessons.md`, `Lean435BumpLessons.md`,
  `Lean436BumpLessons.md`); each upgrade needed source edits (`gt-tooling.md` 2.1 to 2.3,
  confirmed against the three notes by its checker; the 4.36 note was read for Section 7).

### 3.3 Maintenance and working method (facts, except where marked)

- One author in `CITATION.cff`, `NOTICE` and the head commit (`git log -1`). The remote has 65
  branches, many with the prefixes `codex/` and `claude/` (`git ls-remote`), which fits the plan's
  statement that it is developed with AI agents. The plan's counts of commits, pull requests and
  issues (plan l. 1149-1152) cannot be checked from the one-commit clone.
- The present architecture ("GameTheory 2") dates from 22 July 2026 (`GT/docs/GameTheory2Design.md:4`),
  not from 27 February 2026 as plan l. 1148 says; what happened in February is **not established**.
  The record holds 91 decision records (`GT/docs/decisions/`) and experiments EXP-001 to EXP-186,
  the last dated 11 November 2026 (`gt-design.md` Section 5, confirmed). Public semantics were still
  being changed on that date (decisions D78 to D92; `GT/docs/decisions/D92-economic-extraction-boundary.md:3-4`,
  whose status line closes that investigation).
- Continuous integration builds, lints and audits on every push and pull request
  (`GT/.github/workflows/ci.yml:3-6`, `:17-20`, `:34`).
- There is no `CONTRIBUTING` file, but there are contribution rules: "Architecture and contribution
  rules live in `docs/GameTheory2Design.md` and `AGENTS.md`" (`GT/README.md:207-209`). The plan's "no
  contribution guide" (plan l. 1156) should be reworded.
- Rules of `GT/AGENTS.md` that matter to a client or contributor:

  | Rule | Place | Relation to our plan |
  |---|---|---|
  | Decisions carry a status; "provisional decisions must survive their listed vertical slice"; "disproof conditions override architectural preference" | `:20-26` | our register has status and freeze stage, but no test that could refute a choice |
  | Each architecture spike is logged as an experiment; "do not rewrite the original hypothesis or kill condition after seeing the outcome" | `:64-72` | compatible with our checkpoint notes |
  | "Build the smallest hostile example that can falsify a design" | `:111-112` | sharper than trial definitions without proofs |
  | "Define each mathematical concept once at its lowest sufficient semantic layer" | `:113-115` | agrees with requirement R1 |
  | "Put invariants in types or named certificates" | `:116-117` | differs from our L7 (laws as separate predicates) |
  | "Do not store avoidable `Fintype`, `Finite`, `DecidableEq` … in semantic data"; the executable layer does store them (`G/Finite/Algorithm.lean:36-38`) | `:120-122` | Appendix A stores `[finX : Fintype X]` (plan l. 1768); our finite layer is the computing one, so the precedents agree for it |
  | "No source-compatibility aliases or migration adapters"; "No universal semantic hub, probability abstraction, certificate hierarchy, or category instance before its RFC competition has passed" | `:134-136` | limits what can be offered upstream (Section 5.4) |
  | Trusted code has no `sorry`, `admit`, custom axioms; the audit forbids them in experiments too | `:126-128`; `GT/scripts/audit.py:142` | stricter than our `Trial/` folder |
  | Plan and experiment identifiers do not go into Lean docstrings: "Code outlives the plan" | `:89-97` | Appendix A cites "(L2)", "(L3)" in code comments (plan l. 1764-1774) |
  | "`lake env lean` reads the *oleans* of imports. After changing a module that others import, `lake build <that module>` first"; "Never edit files while `lake build` is running" | `:299-301`, `:308-310` | missing from plan rule 9 |

- Admission of work into the stable library needs "one semantic owner at the lowest sufficient
  layer", "a hostile example", "a positive consumer through the canonical API", local assumptions, a
  warning-clean build and an updated ledger row (`GT/docs/PostArchitectureDeliveryPlan.md:12-21`).
  Outside clients: their slices "must state field-standard mathematics over the canonical v2
  owners"; a successful slice "may justify a thin proved-equivalent proof view; it never justifies a
  second runner, probability semantics, or solution predicate" (`:716-727`).

### 3.4 What a client compiles (facts from the import graph; build time not established)

GameTheory ships no prebuilt cache, so a client compiles the GameTheory modules it imports from
source; Mathlib comes from its cache. Import closures within GameTheory, from my walk of the
`import` lines (the figures for `GameTheory.Math`, `GameTheory.Protocol`, the umbrella and
`GameTheory.Analysis` agree with `gt-tooling.md` 3.7):

| Imported module(s) | GameTheory modules compiled | Lines | Imports `FixedPointTheorems`? |
|---|---:|---:|---|
| `GameTheory.Math.Probability.Simplex` | 2 | 376 | no |
| `GameTheory.Math.DAG`; `GameTheory.Epistemic.Knowledge`; `GameTheory.Languages.Intrinsic`; `GameTheory.Math.LinearInequality` | 1 each | 217; 199; 137; 625 | no |
| `GameTheory.Protocol.Information` | 9 | 3,687 | no |
| `GameTheory.Languages.FOSG` | 13 | 4,450 | no |
| `FOSG`, `StateKernel`, `ContinuationLaw`, `BehavioralTerminal` together (path-law bridge) | 36 | 11,855 | no |
| the same plus `Languages.Bridges.FOSGToEFG`, `Languages.FOSG.Kuhn`, `Protocol.DecisionRecall`, `Simplex` (all bridges of Section 4.3) | 41 | 14,613 | no |
| `GameTheory.Math` | 55 | 12,337 | no |
| `GameTheory.Protocol` | 67 | 22,771 | no |
| `GameTheory` (umbrella) | 134 | 44,908 | no |
| `GameTheory.Analysis` | 199 | 51,624 | yes (`G/Analysis/Nash.lean:25`; `G/Analysis/FeasibleChoiceFixedPoint.lean:16`) |

So `fixed-point-theorems` is fetched for every client ("Lake also fetches the other dependencies",
`GT/README.md:43-44`) but compiled only for clients of `GameTheory.Analysis`; the boundary is checked
by GameTheory's audit script (`GT/scripts/audit.py:189-191`). That Lake
compiles only the import closure of the targets built is its normal behaviour; it was not run here.
Documented costs: 120 minutes allowed for a cold build with lint and audit of everything on a
Windows runner (`GT/.github/workflows/ci.yml:19-20`); no time for a partial build on Linux and no
memory figure anywhere in the repository (`gt-tooling.md` Section 5, confirmed).

## 4. Per framework module: reuse, bridge, leave alone (d)

### 4.1 What limits every bridge (facts and their consequences)

"Reuse directly" means importing a declaration into code over the generic field K. That is possible
only for declarations without `PMF` and ℝ. Every GameTheory type that carries a law contains a
`PMF` (`GameForm`, `ExecutionProtocol`, `InformationModel`, Section 2), so for those the connection
is a bridge theorem, with these limits:

1. **K = ℝ.** ℚ examples reach `PMF` through the cast into ℝ, as GameTheory's `toMixed` does
   (`G/Finite/Correctness.lean:270-273`).
2. **Normalised laws only.** A `PMF` has total mass one. Bridged objects are policies, the
   post-event kernel, the undiscounted pre-event kernel at non-terminal states, and path laws of
   closed models. A discounted or killed kernel (row sums at most one) gets a `PMF` image only
   after an absorbing state is added for the missing mass; a kernel whose rows can exceed one (count
   kernels, the occupation kernel) has none (`gt-prob.md` D4 as corrected by its checker).
3. **Rate 0.** GameTheory has neither holding times nor rates; discounting is a real factor on
   values outside the law (Section 2.4).
4. **A start state.** `ExecutionProtocol` has `init`, and its history predicates concern histories
   from `init`. Our model has no initial state and our metrics are functions of all states.
5. **Ambiguity resolved.** A bridge is stated for a fixed resolution of ambiguity (ambiguity moves
   then become chance moves), or with the ambiguity agent as an ordinary player. Guarantees and
   ceilings (minimum and maximum over resolutions) stay on our side.
6. **Noncomputable.** GameTheory's runners use classical logic (`P/Execution.lean:206-208`);
   bridge definitions are noncomputable and computation stays on our side.

### 4.2 Table (rows: plan Section 7.3, plan l. 1115-1133)

G1 to G12 refer to Section 4.3. "Pattern" means: an idea to copy, no import.

| Module | Reuse directly | Bridge theorem | Leave alone |
|---|---|---|---|
| `Core/Dist` | nothing (GameTheory has no distribution type of its own). Pattern: weights as a function on a finite type with the laws as a separate Boolean check, compiled into `PMF` by a correctness theorem (`G/Finite/Algorithm.lean:63-65`, `:146-147`, as read by `gt-prob.md` 2.2; `G/Finite/Correctness.lean:270`, `:318`) | G1, G3 (into Mathlib's `PMF`; no GameTheory needed); G2 (its `expect`); G4 (into Mathlib's `Convexity.StdSimplex K α`; generic K; no GameTheory needed) | `mix`, `independentProduct`, `fiberPosterior`, `statisticalDistance` and the convergence and sampling files: `PMF` and ℝ throughout |
| `Core/Linear` | nothing. GameTheory has no solver for V = c + KV, no elimination, no lumping; these are ours to write | G7 (rate-0 values), G8 (rank) | `backwardRec`, `backwardLaw`, `backwardValue` as an implementation: they recurse on laws and take expectations afterwards, ours recurses on values in a K-module; `normalizedDiscountedSum` (G12) |
| `Core/Fin` | nothing. Possible but not recommended: `GameSignature`, `Profile`, `Profile.update` are probability-free (`G/Core/Signature.lean:16-18`), yet using them would make `Core/` depend on GameTheory for three one-line definitions. Pattern: `active`/`available` per (state, mover) and a menu on information states | G5 (model), G6 (path law) | `Stochastic.Game` (non-terminating, all players active, no availability sets; Section 2.6); `EFG.Game` as a target (needs tree shape) |
| `Core/Sets` | candidate, if a need arises: `LinearInequality.exists_solution_iff_no_certificate` (a Farkas-type alternative over a generic ordered field, Mathlib-only imports; `G/Math/LinearInequality.lean:46`, `:590-595`). **Guess:** useful for feasibility of polytopes of value vectors | none | `feasibleSet` (`G/Analysis/Repeated/Feasible.lean:94`: real, stateless) and the self-generation files (`G/Repeated/MonitoringDecomposition.lean:63-70`, `:172-180`), a pattern for aspiration propagation at most (`gt-strands.md` Section 6) |
| `Core/Meas` | nothing | none | measurable games are outside GameTheory's core; Mathlib kernels occur only in three experimental files (`gt-prob.md` 1.2, confirmed) |
| `Core/Agree` | nothing | none to GameTheory. The agreement theorem needs only Mathlib (`PMF.toMeasure`). GameTheory's lemmas `expect_eq_integral`, `toMeasure_bind` (`G/Math/Probability/Measure.lean:75`, `:227`) could shorten proofs; use them only from the bridge library | `P/PolicyMeasure.lean` |
| `Instances/` | nothing | none | — |
| `Views/EFG` | nothing; the target is the tree type of `RT` | G9 (recall predicates), to align definitions and to obtain Kuhn-type results | `Protocol.Tree` and `EFG.Game` as unfolding targets (no ambiguity nodes; `Protocol.Tree` has no information sets) |
| `responsibility_theory` (reused) | — | none. Same carrier for groups (`Finset`; `G/Core/Signature.lean:49`, `RT/Responsibility/Tree.lean:118`), nothing else in common | GameTheory has no ambiguity, no degrees of responsibility, no group information model (`gt-strands.md` 4.3) |
| `Views/SG` | optional: `GameTheory.Math.DAG` (`Acyclic`, `TopologicalOrder`, `topologicalOrder_of_acyclic`; scalar-free, Mathlib-only imports; `G/Math/DAG.lean:21`, `:47`, `:139`) to derive a rank from the paper's acyclicity. It proves existence only (`Nonempty`), so examples must supply the rank; `Acyclic.wellFounded` is a short corollary of a Mathlib lemma (`gt-prob.md`, verification of D6). Importing it is optional | G10 (synchronous rounds and order of hidden sub-moves). The paper's game form itself maps to `FOSG.Game`, never to `Stochastic.Game` | the theorems on `Stochastic.Game` (uniform equilibria, Shapley and Fink values): non-terminating play |
| `Views/Macro` | nothing | none | no options, elimination or lumping exist. Related results to cite, not to import: equality of run laws under an embedding of protocols that adds actions (`P/RestrictionExecution.lean:51`, `:75`); exactness of an observation coarsening depends on the payoff (`P/DecisionPayoff.lean:279-287`, `:303-309`, as read by the checker of `gt-strands.md`) |
| `Hierarchy/` | nothing | none | — |
| `Agents/` | candidate: `G/Epistemic/Knowledge.lean` (199 lines, probability-free), instantiated at `Setoid.ker (b_i)`; needed only if knowledge statements about agents are wanted (tasks 5.5, 8.3) | G11 (exact beliefs). Template: `PrivateStrategy.realize` (`P/PrivateStrategy.lean:86-91`): private memory can be replaced by behaviour that depends on the player's own transcript | assessments and equilibrium refinements (`P/BehavioralAssessment.lean`, `G/Analysis/Protocol/`) |
| `Metrics/` | nothing | none beyond G7. Pattern for a hidden utility label: `BayesianGame` and `Languages.Bayesian.execution` (Section 2.6) | no counterpart of GAC, power, steerability, responsibility; discounted values exist only with the factor (1 − β) on non-terminating games (`G/Stochastic/OneStep.lean:73-76`) |
| `Rules/` | nothing | none | no softmax, power-law, entropy or free-energy material (search, 0 hits; `gt-strands.md` Section 0) |
| `Examples/` | nothing | optional: one example carried through G5 and G6 as a test of the bridge | GameTheory checks ℚ examples by `#guard` and `norm_num` and records that plain kernel `decide` fails on ℚ arithmetic (`GT/docs/decisions/D10-executable-frontend.md:72-83`); `RT` uses `decide +kernel`, which is the route to follow |
| `Trial/` | nothing | one trial bridge file (proposal, Section 6.3) | GameTheory allows no `sorry` even in experiments (`GT/scripts/audit.py:142`), so trial files cannot be offered upstream |

**Proposal.** Add a row to the plan's layout: a bridge library (working name `SafeAgentsBridge`,
folder `Bridge/GameTheory/`), depending on the finite core and on GameTheory, real scalars, not
imported by anything under `SafeAgents/`. It hosts G2 and G5 to G11.

### 4.3 Intended bridge statements (proposals; informal; types on both sides)

Our side, provisional names: `Dist K α := α → K` on a finite type with the predicate
`IsProb d := (∀ a, 0 ≤ d a) ∧ ∑ a, d a = 1`; a finite event game form 𝔊 as in plan Appendix A,
with its well-formedness predicate `WF`; policies `π i : B i → Dist K (A i)`.

- **G1 Distribution** (K = ℝ; Mathlib only).
  Ours: `d : Dist ℝ α` with `h : IsProb d`, `[Fintype α]`. Theirs: `PMF α`.
  `toPMF d h : PMF α`, with `(toPMF d h a).toReal = d a`, every `PMF α` of this form, and
  `(toPMF d h).support = {a | d a ≠ 0}`. Construction: `PMF.ofFintype`
  (`ML/Mathlib/Probability/ProbabilityMassFunction/Constructions.lean:203`). GameTheory has the same
  map as `PMF.ofSimplex`, since `IsProb` is the right-hand side of `mem_simplexWeights`
  (`G/Math/Probability/Simplex.lean:31-32`, `:72-84`).
- **G2 Expectation** (K = ℝ).
  Ours: `∑ a, d a * f a` for `f : α → ℝ`. Theirs: `expect (toPMF d h) f : ℝ`.
  They are equal, by `expect_eq_sum` (`G/Math/Probability/Expectation.lean:150-152`); integrability
  holds on a finite type (`payoffIntegrable_of_finite`, `:121`).
- **G3 Monad** (K = ℝ; Mathlib only).
  `toPMF (pure a) = PMF.pure a` and `toPMF (d.bind k) = (toPMF d).bind (fun a => toPMF (k a))`.
  If `k a` is a law only where `d a ≠ 0`, the right-hand side uses `PMF.bindOnSupport`
  (`ML/…/ProbabilityMassFunction/Monad.lean:190`), as GameTheory's runners do.
- **G4 Mathlib's finite distributions** (generic K; no GameTheory).
  Ours: `d : Dist K α` with `IsProb d`. Mathlib: `Convexity.StdSimplex K α`, "A finitely supported
  probability distribution over elements of `X` with coefficients in `R`"
  (`ML/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean:25-26`, `:60-65`). A map between them, with
  our expectation equal to `iConvexComb` (needs the module-convex-space instances; `gt-prob.md`,
  fact check on B4). Note: Mathlib deprecated the function-valued `stdSimplex` on 29 August 2026 in
  favour of this bundled type (`ML/Mathlib/Analysis/Convex/StdSimplex.lean:38-40`), so our raw
  weights with separate laws are a deliberate deviation from Mathlib, justified by computability and
  by L7.
- **G5 Model** (K = ℝ, rate 0).
  Ours: `𝔊`, `WF 𝔊`, a start state `x₀ : X`, and a resolution of ambiguity (or the ambiguity agent
  kept as a player). Theirs: `FOSG.Game ι` with ι the players, that is an `ExecutionProtocol ι` and
  an `InformationModel` over it (`L/FOSG.lean:29-33`).
  `toFOSG 𝔊 x₀` has at most one active player per state and satisfies `WellFoundedPlay`
  (`P/Backward.lean:99`) or, if our laws control reachable states only, `WellFoundedHistories`
  (`P/RandomizedBackward.lean:37`). Sketch of the compilation (`gt-protocol.md` 4.3, with the corrections of
  its checker): states are "between events" (`x`) and "event e is due in pre-event state y"; the
  pre-event draw is a step without movers (chance in their sense); the landing is a step of the
  owner, or without movers if chance owns the event; the information state of player i is
  (whether and at which event type i is asked to move, `b_i`), overwritten at every step; the menu
  is the available set as a function of that pair. `menu_adequate`, `progress` and the `PMF`-valued
  `step` are fields, so the compilation exists only under the requirements of Section 5.3.
- **G6 Path law** (K = ℝ, rate 0).
  Ours: the path law from `x₀` under a profile π and the fixed resolution, a `Dist ℝ` on finite move
  sequences. Theirs: `(toFOSG 𝔊 x₀).information.runBehavioral π̂ n : PMF History`
  (`P/Information.lean:969`), with π̂ the translated profile.
  For n at least the rank bound, the image of their law under "forget the protocol bookkeeping" is
  `toPMF` of ours. The state-law half should follow from `runRandomizedFor_map_state`
  (`P/StateKernel.lean:27-34`). For a law over joint actions that is not a product, the target is
  `runRandomizedFor` with a `RandomizedChooser` (`P/Randomized.lean:38-56`), not `runBehavioral`.
- **G7 Linear metrics at rate 0** (K = ℝ).
  Ours: `V x₀`, where V solves V = c + K_π V at rate 0 with real c. Theirs: `expect` of the
  terminal history law, `runBehavioralTerminalFrom` (`P/BehavioralTerminal.lean:34-38`), applied to
  the accumulated step value `Trace.valueSum c̃` (`P/History.lean:113-117`).
  They are equal. Proof tool: `runRandomizedFor_readout_eq` (`P/ContinuationLaw.lean:27-40`), which
  identifies any family of laws satisfying the one-step equation with the read-out of the run.
  Special case: if c is supported on terminal states and the closed model is presented with a pure
  state chooser, the target is `backwardValue` (`P/Backward.lean:229-232`). GameTheory has no
  real-valued counterpart of `backwardValue` for randomised choosers (`gt-prob.md`, fact check on B5
  and B7), so the general statement is about `expect` of a law.
- **G8 Rank.**
  Ours: `rank : X → ℕ` with the law "the state after a move of non-zero weight has smaller rank".
  Theirs: `E.WellFoundedPlay`, by `wellFoundedPlay_of_rank` (`P/Backward.lean:104-106`), or the
  hypotheses `zero_terminal` and `decreases` of `runRandomizedFor_readout_eq`.
  The user's rank law constrains only the composite move, x to x′ (`FW/HANDOVER.md:57-58`). A
  protocol rank then exists if the intermediate state carries its source: rank′(x) = 2 r(x) + 2
  between events and rank′(x, e, y) = 2 r(x) + 1 when an event is due; both steps lower rank′, and
  rank′ is never 0 (my arithmetic, checked by hand, not in Lean). This holds along histories from
  `x₀`, which is what `runRandomizedFor_readout_eq` asks for; `wellFoundedPlay_of_rank` asks for it
  at all states, also at triples (x, e, y) that no draw produces (Section 5.3, item 7).
- **G9 Recall** (from `x₀`).
  Ours: three named predicates on the information maps and the histories from `x₀`. Theirs, on
  `toFOSG 𝔊 x₀`: "no mover acts twice at one information state" ⇔ `ActsOnceAtEachInfoState`
  (`P/Information.lean:320-321`), which is also the condition inside the well-formedness of `RT`'s
  trees (`RT/Responsibility/Tree.lean:226-232`); recall at decision points ⇔ `DecisionRecall`
  (`P/DecisionRecall.lean:31-33`), the form that `RT` uses for groups
  (`RT/Responsibility/Results/RecallJFR.lean:55-59`); recall after all histories ⇔ `PerfectRecall`
  (`P/Information.lean:302-306`).
  Consequence: behavioural → mixed (`runMixed_toMixed`) is available from the first two; mixed →
  behavioural (`runMixed_toBehavioral`) only from the third, because `ConstrainsAlike` is derived
  from `PerfectRecall` alone (Section 2.3).
- **G10 Synchronous rounds** (K = ℝ; tasks 3.1 and 4.4, plan l. 1276-1277, 1314-1315).
  Ours: the synchronous special case, "the robot and then each human move with hidden information,
  chance lands" (plan l. 700-703). Theirs: for the paper's simultaneous game form `G : FOSG.Game ι`,
  the serialisation `FOSGToEFG.toEFG G order` (`L/Bridges/FOSGToEFG.lean:840`).
  `toFOSG` of our synchronous model and `toEFG G order` have the same history law after erasing
  bookkeeping. Then their theorems give the law-level content of both tasks:
  `map_erase_runBehavioral_eq_source` (`:2112-2120`; the serialised law after
  `rounds * roundWidth order` steps, erased, equals the source law after `rounds` steps under the
  projected profile) and `map_erase_runBehavioral_order_transport` (`:2260-2273`; two orders give
  the same erased law after the profile is transported). Both need `[Finite ι] [DecidableEq ι]`.
  Caveats: their serialised state carries the whole source history (`gt-protocol.md` 4.4), so the
  comparison is with our unfolded model; the profiles on the two sides correspond, they are not
  equal. Use as a cross-check: our own statements are over K and at the level of the waypoint chain.
- **G11 Beliefs** (K = ℝ; task 5.2).
  Ours: the exact belief of an AI player after an observation history of positive probability.
  Theirs: `fiberPosterior μ f b : PMF α` (`G/Math/Probability/Conditioning.lean:164-168`), or
  `bayesBelief` at an information site of positive mass (`P/BehavioralBayes.lean:97`).
  `toPMF` of ours equals theirs. At probability zero the conventions differ on purpose (Section 5.1,
  row M9).
- **G12 Discounted sums: not proposed.** A statement
  `normalizedDiscountedSum γ (fun t => expect (law t) c) = (1 - γ) * V x` is possible in discrete
  time, but their discounting is normalised by (1 − γ), infinite, and defined on non-terminating
  games; the EMPO sums carry no such factor and are finite (plan l. 171-177). Leave alone unless a
  reader of a paper needs it.

## 5. Where the designs meet, and an interface to discuss (e)

### 5.1 Meeting points (facts on both sides)

| # | Our plan | GameTheory | Remark |
|---|---|---|---|
| M1 | states, post-event kernel, terminal states (plan l. 413-444) | `State`, `step … → PMF State`, `terminal` (`P/Execution.lean:51-74`) | both are state-transition systems with behaviour plugged in afterwards |
| M2 | L3: global action types with an availability set per state (plan l. 1037-1038) | `Action : ι → Type`, `available : State → (i : ι) → Set (Action i)` | same carrier choice; they restrict `step` and policies to legal actions by subtypes, Appendix A has total functions (`land`, plan l. 1778) |
| M3 | rank lowered by every move; backward induction (plan l. 443, 576-578) | `WellFoundedPlay`, `wellFoundedPlay_of_rank`, `backwardRec` | same device; there the rank is a means of proof, not stored data, and the drop is required on supported steps only |
| M4 | policies depend on the state only through information; behavioural strategies primitive (plan l. 438-439, 496-498) | `Policy`, `BehavioralPolicy`, `MixedPolicy` typed over `InfoState` | same principle, enforced there by typing |
| M5 | information map b_i : X → B_i; observations are state (decision 12) | signals are deterministic read-outs of a step; information is a fold along the history | ours is the special case "signal = b_i of the target, keep the newest" |
| M6 | one mover per move; simultaneity as hidden sub-moves; invariance under reordering | simultaneous moves native; proved serialisation into hidden single-mover slots (G10) | their theorem is the real-scalar version of ours |
| M7 | perfect recall as a property of the information maps (task 4.3) | recall predicates over own-play records, in three strengths (Section 2.3) | candidates to align with (G9) |
| M8 | groups act through their members (plan l. 513-515) | `Subprofile`, `DeviationScheme.members : Deviator → Finset ι`; a group strategy is a tuple of members' own-information strategies, nothing is pooled (`gt-strands.md` 4.1) | same reading as `RT`'s; the wording "product of information maps" in decision 9 invites a different one |
| M9 | L9: beliefs after events of probability zero (plan l. 1054-1057) | five forms: total posterior that returns the prior on a null fibre (`G/Math/Probability/Conditioning.lean:164-168`); zero by real division (`G/Epistemic/Basic.lean:29-35`); belief only with a proof of positive mass (`P/BehavioralBayes.lean:97`); a conditional probability system (`G/Math/Probability/ConditionalSystem.lean:25`); a predicate "is a posterior" in product form, which needs no division (`G/Mechanism/PosteriorSignals.lean:37-41`) | tested options for the L9 list of Stage 2; the product form is stated without division, so it can be stated over K |
| M10 | ℚ for computed examples, lifted by transfer lemmas (decision 7) | ℚ executable layer with correctness theorems into ℝ | same separation; their lift is the single cast ℚ → ℝ, ours is any embedding of ordered fields |
| M11 | no infinite path spaces; measurable layer separate | measurable and infinite-path laws outside the core | same boundary; nothing there for our Stage 7 |
| M12 | one Lean and Mathlib version (L8) | Lean and Mathlib `v4.36.0`, same Mathlib commit as our skeleton | no version conflict for the framework itself |

### 5.2 Differences (facts on both sides)

| # | Our plan | GameTheory | Consequence |
|---|---|---|---|
| C1 | L1: finite distributions over a generic ordered field, laws as predicates | `PMF` only; no probability abstraction; a scalar-generic expectation layer was tried and rejected; its own finite-law type was removed (Section 2.4) | our distribution type cannot be a GameTheory type; the link is G1 to G3 |
| C2 | per-rate discounted kernels R^ω, O^ω in the model (L4) | no time, no rates; normalised steps | only rate 0 has an image (Section 4.1) |
| C3 | chance and the ambiguity agent own events (plan l. 417-418) | chance is the transition law at states without movers; no ambiguity | Section 4.1, item 5 |
| C4 | L7: laws as separate predicates | structural laws are fields or subtypes (`progress`, `menu_adequate`, legal joint actions, `PMF`); termination and recall are separate predicates there too | bridge constructors take our model together with its well-formedness proof |
| C5 | availability A_e(y) depends on the pre-event state, policies on b_i only; nothing ties the two (plan l. 434-439, 1196-1200) | the menu is a function of the information state and `menu_adequate` is a field | **the plan lacks a law that both existing libraries have** (`RT`: the action shape is a function of the information-set label, `RT/Responsibility/Tree.lean:96-109`). Section 5.3, item 1 |
| C6 | values in a K-module; linear systems with general non-negative K (L5) | real values of terminal laws | no reusable counterpart of the linear core |
| C7 | no initial state | `init` | bridges are per start state |
| C8 | `[finX : Fintype X]` stored (plan l. 1768) | finiteness on operations in proof-level data, stored in the executable layer | no conflict for a computing finite layer |
| C9 | exact evaluation over ℚ inside the sequential model | none in `P/` or `L/` | computation stays on our side |

### 5.3 What our core must provide so that a bridge exists (proposals for task 0.5)

Each item follows from a field or hypothesis on GameTheory's side; items 1 to 3 are needed for the
unfolding into `RT`'s trees as well (`gt-protocol.md` D1, D2, D8, confirmed).

1. **Availability is determined by the mover's information.** For the owner i of an event type e,
   the available set at a pre-event state y is a function of (e, b_i(y)), or of b_i(y) alone if a
   policy does not read the event type. Without it `menu_adequate` cannot be proved, a policy on
   information states can be forced to an unavailable action, and the labels (i, b_i(x)) of the tree
   view do not fix an action set. Stored as data on information states or as a predicate: to be
   decided under L3 (Section 8.1, question 7).
2. **Policies are supported on the available set.** Their policies have values in the menu subtype.
3. **Kinds of movers.** Players, chance and the ambiguity agent must be distinguishable; neither
   library gives pseudo-agents an information map or an action type.
4. **A distinguished undiscounted pre-event kernel**, normalised at non-terminal states. Appendix A
   has an opaque `Rate` with no zero (plan l. 1766, 1776).
5. **The rank law on transitions of non-zero weight**, with a statement of which transitions it
   covers (G8).
6. **Rooted statements.** The unfolding, the recall predicates and every bridge take a start state.
7. **Laws on all arguments, or a restriction to reachable states.** `progress`, the `PMF`-valued
   `step` and `WellFoundedPlay` quantify over all states (`P/Execution.lean:68-74`;
   `P/Backward.lean:99`). If our well-formedness speaks only about reachable pre-event states, the
   compiled record does not typecheck (`gt-protocol.md`, fact check 4).
8. **Three named recall predicates** (G9), none of them part of the core's well-formedness.
9. **Named universe variables in a fixed order.** GameTheory's structures take explicit universe
   lists and switch the universe linter off for the library (`GT/lakefile.lean:12-16`;
   `G/Core/Form.lean:31-33`).

### 5.4 Interface to discuss with the maintainer (proposal; nothing has been sent)

Direction of dependency: our bridge library depends on GameTheory; GameTheory never depends on us.
In GameTheory's terms the bridge is an outside client slice (Section 3.3, last item).

1. **What we would rely on.** `ExecutionProtocol`, `InformationModel`, `FOSG.Game`;
   `runBehavioral`, `RandomizedChooser`, `runRandomizedFor`, `runBehavioralTerminalFrom`;
   `runRandomizedFor_map_state`, `runRandomizedFor_readout_eq`; `WellFoundedPlay`,
   `wellFoundedPlay_of_rank`; `PerfectRecall`, `DecisionRecall`, `ActsOnceAtEachInfoState`,
   `runMixed_toMixed`, `runMixed_toBehavioral`; `FOSGToEFG.toEFG` with its two law theorems;
   `expect`, `expect_eq_sum`, `PMF.ofSimplex`. Question to the maintainer: which of these count as
   stable, and is the release tag the supported pin? (The README still speaks of pending "4.36
   release maintenance", `GT/README.md:124-125`.)
2. **What we would not ask for.** A generic-field probability carrier, sub-stochastic kernels or a
   notion of ambiguity inside GameTheory's types. Its own rules exclude them (`GT/AGENTS.md:134-136`;
   "Do not generalize the probability carrier throughout the library merely to make the external
   theorem statements fit", `GT/docs/MathEconLibComparison.md:164-165`).
3. **What we could offer.**
   (a) Game-free mathematics over ordered fields or semirings with Mathlib-only imports, written as
   module files: rank-based solution of V = c + KV, elimination and its transitivity. GameTheory
   admits such files into `GameTheory.Math` only when "justified by a live consumer"
   (`GT/docs/PostArchitectureDeliveryPlan.md:677-678`) and asks to "Search Mathlib before adding
   general mathematics" (`GT/AGENTS.md:118-119`); Mathlib is the first address (plan rule 13a).
   (b) The bridge as a hostile client slice: a one-mover event model compiled into an FOSG, with a
   boundary control (a model that violates the menu law and therefore has no compilation).
   (c) Reports of what the slice exposes.
4. **Questions that would shorten our bridges** (not requests): a real value with a Bellman
   equation for the expected accumulated step value under a behavioural profile (today:
   `backwardValue` for pure state choosers and state payoffs, `P/Backward.lean:229`;
   `historyBackwardValue` for deterministic history choosers, `P/HistoryBackward.lean:173`); and
   whether a constructor "information state = a function of the target state" would be accepted as
   a derived presentation.
5. **Support for clients that are ordinary (non-module) files.** GameTheory sets
   `requiresModuleSystem`; our bridge files must be ordinary files as long as the core is
   (Section 6). Its own notes mention non-module scratch files (`GT/docs/Lean436BumpLessons.md:75-76`).
6. **Their contribution rules apply to anything offered**: module files, no `sorry` or added
   axioms, no `Function.update`, `cast` or `▸` outside owner modules, lines of at most 100 columns,
   every module registered in the lint or axiom driver (`GT/AGENTS.md:126-143`, `:207`;
   `GT/scripts/audit.py:142-154`, `:229-246`, as read by the checker of `gt-tooling.md`). Code
   written for our framework will not meet them without rework.

When, by whom and through which channel the maintainer is contacted is for the user (Section 8.1).

## 6. Recommendation for L8 (f)

### 6.1 Facts the recommendation rests on

| | Fact | Evidence |
|---|---|---|
| F1 | Versions agree today: the framework skeleton and GameTheory use Lean `v4.36.0` and the same Mathlib commit | Section 3.1 |
| F2 | Generic field: no GameTheory type that carries a law can occur in a definition over K. What is free of `PMF` and ℝ (`GameSignature`, `Profile`, `Math.DAG`, `Epistemic.Knowledge`, `Languages.Intrinsic`, 17 generic-field files under `G/Math/`) is small or not needed by the core | Sections 2.4, 4.2 |
| F3 | Module system. (i) A `module` file cannot import an ordinary file; (ii) an ordinary file can import module files, Mathlib included, and sees their definitions unfolded (both established by experiment under Lean `v4.36.0`; the probe project `/home/user/stage0/modprobe` has compiled output for the ordinary file that imports a module and none for the module that imports an ordinary file; the error text is at `TC/Lean/Environment.lean:2480-2484`). (iii) All 343 files of `RT` are ordinary files; all of GameTheory's are module files (Section 3.1). (iv) `requiresModuleSystem` (set by GameTheory and by Mathlib, `ML/lakefile.lean:69`) only makes Lake warn about an ordinary importer, once per import line that resolves to such a package; `allowNonModules` on the importer's package or library switches the warning off (`TC/lake/Lake/Config/LeanConfig.lean:276-299`; `TC/lake/Lake/Build/Module.lean:445-457`; `TC/lake/Lake/Config/LeanLib.lean:180-185`). (v) Under `lake --wfail` or `--iofail` that warning fails the build (`TC/lake/Lake/CLI/Main.lean:317-318`; `TC/lake/Lake/Build/Run.lean:112-123`) | own reading of the Lake and Lean sources |
| F4 | Toolchain coupling. Lake keeps one version of each package; requirements written in the root package take priority over inherited ones, and later requirements shadow earlier ones (`TC/lake/Lake/Load/Resolve.lean:446-465`), hence "Keep Mathlib last" (`GT/lakefile.lean:41`). GameTheory's modules are then compiled against our Mathlib with their own option `warningAsError` (`GT/lakefile.lean:7`), and each of its three recorded upgrades needed source edits (Section 3.2, last item). So GameTheory modules will most likely not compile against a Mathlib newer than its latest tag (inference; not tested). `fixedToolchain` makes `lake update` warn "toolchain not updated; multiple toolchain candidates" when the root's toolchain is newer (`TC/lake/Lake/Load/Resolve.lean:374-406`); it is a warning | own reading |
| F5 | `fixed-point-theorems` is fetched for every client and compiled only for clients of `GameTheory.Analysis` | Section 3.4 |
| F6 | Build cost: no prebuilt cache; 2 to 41 GameTheory modules (at most about 14,600 lines) for the bridges of Section 4.3; time and memory **not established** | Section 3.4 |
| F7 | The design is young: a foundational choice (finite-support laws) was reversed after two months and touched 335 of 500 files; public semantics changed on 11 November 2026; one maintainer | Sections 2.4, 3.3 |
| F8 | Converting ordinary files into module files is mechanical for code whose imports are module files: GameTheory converted 1,145 files with "Definition and proof bodies … unchanged", nine scoped option wrappers and 41 added import lines | `GT/docs/ModuleMigration.md:3-11`, `:44-49` |
| F9 | Kernel evaluation differs between the formats: in a module file `decide +kernel` fails through a Mathlib definition that its module does not expose, while "A non-module scratch file sees every definition" | `GT/docs/Lean436BumpLessons.md:63-76` |
| F10 | Mathlib and GameTheory accept module files only | `ML/lakefile.lean:69`; `GT/AGENTS.md:207` |

### 6.2 Options

| | Option | Generic-field core | Upgrades of the main library (plan rule 13a) | Module system | `fixed-point-theorems` | Build |
|---|---|---|---|---|---|---|
| A | GameTheory required now and importable by the main library (`Core/`, `Views/`) | at risk: `PMF` and ℝ become reachable from core files | bound to GameTheory's tags (F4) | no new constraint (ordinary files may import it) | fetched | GameTheory modules compiled in every full build |
| B | GameTheory required by the package, imported only by a separate bridge library that is not a default target | safe if an import rule is checked | free; only the bridge target waits for GameTheory's tag (inference from F4) | bridge files are ordinary files | fetched by every clone, not compiled | compiled only when the bridge target is built |
| C | As B, but in a separate Lake package in a sub-directory that requires the framework by path (GameTheory's own pattern for its optional package, `GT/extensions/complexity/lakefile.lean:14-25`) | safe | free; the main manifest does not mention GameTheory | as B | not fetched by clients of the main package | as B, plus a second lakefile, manifest and package directory (a second unpacked Mathlib of about 7 GB unless shared or hard-linked; sharing **not tested**) |
| D | No dependency; compatibility by aligned vocabulary only | safe | free | none | none | none; but no theorem connects the two libraries, against decision 8 |

### 6.3 Recommendation (proposals)

1. **One Lean and Mathlib version: `v4.36.0`** (Mathlib commit `fc4f59e5`), as the skeleton has
   now. It is GameTheory's version, so the user's preference "follow GameTheory" (plan l. 1050-1053)
   costs nothing on the framework's side. For the responsibility code see Section 7.
2. **GameTheory is never imported by the main library.** Rule: a file under `SafeAgents/` imports
   Mathlib and `SafeAgents.*` only; in particular nothing under `SafeAgents/Core/` can reach
   `GameTheory.*` or `Responsibility.*`. (Files that import `Responsibility.*` live in a Lake
   library of their own, as the note on that library proposes in its Section 5.3.) The rule is
   checked by a source script (one `grep`).
   Reasons: F2 (nothing in the core can be built on GameTheory's types, and the plan's pitfall "ℚ
   or ℝ entering any type of the core", plan l. 1184); F4 and F7 (the core must not wait for, or
   break with, another library's releases); F6.
3. **Bridges go into a separate Lake library of the same package** (option B; working name
   `SafeAgentsBridge`, folder `Bridge/GameTheory/`), not a default target, ordinary files, with
   `allowNonModules = true`. It may import `SafeAgents.*` and `GameTheory.*`; nothing imports it.
   G1 and G3 (ℝ only) and G4 (generic K) need no GameTheory and belong to the main library, G1 and
   G3 outside `Core/`.
   Why B and not C: one lakefile, one manifest, one package directory, and single-file checks work
   as for the rest; the price is that every clone fetches two more repositories (GameTheory's
   working tree has 18 MB) and that `lake update` prints the toolchain warning of F4 during the
   days between a Mathlib tag and GameTheory's. Moving from B to C later changes no Lean file. Do
   so if (i) GameTheory publishes no tag for a Lean release within our monthly upgrade window and
   the warning or the broken bridge target hinders work, or (ii) a client of the main library
   objects to the inherited requirement, or (iii) the responsibility views are moved to a
   sub-package for reasons of their own.
4. **When: at the start of Stage 2, not now.** In Stage 0 and Stage 1 no file would import
   GameTheory, and the plan asks that an interface be discussed with the maintainer before code
   depends on it (plan l. 1157-1159). In Stage 2, add the requirement and one trial file
   (proposed task 2.14, `Trial/GameTheoryBridge.lean`): the compilation G5 of the toy model of task
   1.8 into `FOSG.Game`, with the statement of G6; unfinished proofs are allowed there. Reason for
   Stage 2 and not later: the requirements of Section 5.3 concern the core's representation (L3,
   L4, L7), and the record `InformationModel` cannot even be written down unless they hold. After
   Checkpoint 2 the core interface is frozen. The bridge theorems proper (G5 to G11) follow in
   Stages 3 and 4 as cross-checks; they are not checkpoint criteria, because they hold for ℝ only.
5. **Pin** the release tag `v4.36.0` (commit `c20fa93c`) and record the resolved commit; keep the
   Mathlib requirement last. Sketch of the entries (TOML keys as in `gt-tooling.md` 3.1; **not
   tested**):

   ```toml
   [[require]]
   name = "GameTheory"
   scope = "elazarg"
   rev = "v4.36.0"

   [[require]]            # Mathlib stays last
   name = "mathlib"
   scope = "leanprover-community"
   rev = "v4.36.0"

   [[lean_lib]]
   name = "SafeAgentsBridge"
   allowNonModules = true
   ```

6. **File format: every framework file is an ordinary file for now; record this as a
   representation choice of its own** (it is of the kind of L1 to L8: changing it touches every
   file). Set `allowNonModules = true` on each of our libraries; Mathlib alone already triggers the
   warning of F3 (iv). Reasons: files that import the responsibility library must be ordinary files
   (F3); the skeleton and the Stage 0 design brief for the core use ordinary files
   (`FW/SafeAgents.lean`, `FW/SafeAgents/Basic.lean`); exact examples over ℚ rely on
   kernel evaluation, which is the fragile point of module files (F9); one format is less to get
   wrong. The door to module files stays open at a known price (F8), **provided that rule 2 holds
   and that `Core/` does not import the responsibility library**, which the note on that library
   also proposes (its Section 3.2). Convert the part that is free of ordinary imports in one
   mechanical batch when a contribution to Mathlib or to `GameTheory.Math` is prepared (F10), or if
   Lake turns the warning into an error; example files and everything that imports
   `Responsibility.*` stay ordinary.
   The alternative, a module-file core from the start, would let the compiler enforce rule 2 and
   would save the later batch. It is not recommended now because nobody in this project has
   measured its effect on kernel evaluation, on the declaration browser and on single-file checks.
7. **Amend plan rule 13a.** The main library follows Mathlib's tags. The bridge library is built
   only for Lean versions for which GameTheory has a release tag; between the two dates the bridge
   target may fail and is not a checkpoint criterion. Plan Section 8.6 already foresees asking the
   user when GameTheory lags (plan l. 1550-1552).
8. **Strictness.** If warnings are to fail our build, set `warningAsError` on the library
   `SafeAgents`, not on the package: package options also apply to `Trial`, where `sorry` (a
   warning) is allowed (`TC/lake/Lake/Config/LeanLib.lean:204-210`). Do not use `lake build --wfail`
   on targets that import a dependency with warnings: Lake applies the failure level to every job
   (`TC/lake/Lake/Build/Run.lean:112-123`; `gt-tooling.md`, verification, first refuted claim).

### 6.4 Costs and risks of this recommendation

- **Decision 8 changes its meaning** from "build on GameTheory wherever it fits" (plan l. 995) to
  "connect to GameTheory by bridge theorems in a separate library; reuse its conventions". Decision
  8 is marked decided, so the user must confirm.
- **Bridges are encoding overhead.** Menu subtypes, `Option`-valued joint actions, an enlarged
  state type and a translation of policies stand between the two models. GameTheory's own bridge
  from stochastic games to protocols needs such wrappers (`fallbackAction`, `jointAction`,
  `G/Stochastic/PerfectMonitoring.lean:28-38`, as read by `gt-protocol.md`), and its serialisation
  of simultaneous moves has 2,278 lines (`wc -l`), an upper indication. The size of our bridges is
  **not established**; give G5 and G6 a time box.
- **Bridge theorems hold for ℝ, rate 0, a start state and resolved ambiguity.** They never replace
  a generic-field statement required by the definition of done (plan l. 1568-1570).
- **Two more repositories in every clone**, and a red bridge target for some days after each
  upgrade (items 3 and 7).
- **Compile time and memory of the GameTheory modules are unknown** (F6); measure them with the
  probe of Section 8.2 before Stage 2.
- **A moving target.** A new GameTheory release may rename or reshape what the bridges use (F7).
  The pin protects until the next upgrade; item 1 of Section 5.4 asks the maintainer what is
  stable.
- **Ordinary files in a module-file ecosystem.** If Lean or Mathlib stop supporting ordinary
  importers, the batch of item 6 becomes necessary at once, and the responsibility library would
  have to be converted in its own repository (Section 7.4). There is no sign of this in the
  sources read; it is a risk to watch at each upgrade.

## 7. Checklist of Lean and Mathlib changes from v4.35 to v4.36 for the responsibility library (g)

The library is pinned to `v4.35.0-rc3` (`RT/lean-toolchain`; `RT/lakefile.toml:14`), a release
candidate, so the step is `v4.35.0-rc3` → `v4.36.0`. Any change is made in that repository under its
own rules, never from the framework project (plan l. 1537-1544).

### 7.1 Sources

- GameTheory's lessons note for this step (`GT/docs/Lean436BumpLessons.md`), read in full. GameTheory
  compiles with `warningAsError`, so every new deprecation or linter warning was a build failure for
  it. `RT` sets no such option (`RT/lakefile.toml:6-9`), so most items are warnings there.
- Counts in `RT`: token counts over its 343 library files with comments removed (script of
  `gt-tooling.md` 2.4, confirmed by its checker; recounted for this note with the same results).
- A trial build of a scratch copy of the library with Lean and Mathlib `v4.36.0`, run by another
  process of Stage 0 (`/home/user/stage0/reports/rt-upgrade.md`; logs in
  `/home/user/stage0/rt36-logs/`). I did not run it and cite it as evidence only.

### 7.2 Checklist

| # | Change | In `RT` | Effect there | Action |
|---|---|---|---|---|
| 1 | Pins: `lean-toolchain`; Mathlib `rev`; manifest regenerated by `lake update`, never by hand; Mathlib requirement last (`Lean436BumpLessons.md:6-21`) | 2 lines and the manifest | required | as stated |
| 2 | Lake warns when an ordinary file imports Mathlib. New with `v4.36.0`: Mathlib sets `requiresModuleSystem` (`ML/lakefile.lean:69`); at the `v4.35.0-rc3` pin it did not (`gt-tooling.md`, verification) | 4 files import Mathlib directly (`ListMinMax.lean`, `PRIMA/Agg.lean`, `Axioms/NRVSum.lean`, `Examples/clbodm_GA_Standalone.lean`; my search) | warning; seen in the trial (`rt36-logs/01-core.log:2`); fails only under `--wfail` | `allowNonModules = true` in `RT/lakefile.toml`. The option is read from the importing file's own library or package (`TC/lake/Lake/Config/LeanLib.lean:180-185`), so setting it in the framework does not silence it for these files |
| 3 | `ENNReal` infinite-sum lemmas generalised and renamed; `Measure.smul_apply` (`:23-32`) | 0 uses of `ENNReal`, `tsum`, `PMF` | none | none |
| 4 | `Nat.strong_induction_on` names its case `ind` (`:36`) | 0 | none | none |
| 5 | Arguments formerly inferred through the unfolding of a set must be named (`:37-40`) | cannot be searched | possible error | fix where the build reports it; the trial reports none |
| 6 | The goal left by `contrapose!` "now states `≤` directly" (`:41-42`) | `contrapose!` 0, `by_contra!` 0; 13 uses of `push Not` or `push_neg` | possible error | none needed: the files concerned built in the trial |
| 7 | Mathlib's unused-tactic linter flags `all_goals`, `any_goals`, `<;>` on at most one goal, and `try t` when `t` always succeeds (`:44-61`) | `<;>` 584 times in 156 files; `try` 26; `all_goals` 7 (`gt-tooling.md` 2.4) | warnings | optional clean-up; do not apply suggestions in bulk |
| 8 | `decide +kernel` fails in module files through Mathlib definitions that are not exposed (`:63-76`) | `decide +kernel` 1,871 times in 148 files; `Matrix.ofArray` 0 | none while the files stay ordinary; no kernel error in the trial | none. It is the main risk of a conversion to module files (Section 7.4) |
| 9 | `toContinuousMap` deprecated (`:15-18`) | 0 | none | none |
| 10 | Deprecated names. Not caused by this step, but they become errors when Lean or Mathlib remove them: `if_pos` 220 (48 files), `if_neg` 178 (42), `dif_pos` 9, `dif_neg` 1, `if_true` 10, `if_false` 5, `ite_cond_eq_true` 1, `ite_cond_eq_false` 1 (deprecated in Lean core since 21 July 2026, `TC/Init/Core.lean:1177-1211`, `TC/Init/ByCases.lean:30-33`); `push_neg` 4; `Finset.comp_sup'_eq_sup'_comp` 1, `Finset.comp_inf'_eq_inf'_comp` 1; `Finset.sup_eq_union` 1, the only one whose deprecation is new with `v4.36.0` (`rt-upgrade.md` Section 4) | 432 uses | warnings | rename (`ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right`, `ite_true`, `ite_false`, …; `push Not`). The replacements take the same arguments (`gt-tooling.md`, verification), so the edits stay within lines and cited line numbers do not move. GameTheory's helper `scripts/lean-deprecations.py` is tied to its own folders (`GT/docs/Lean434BumpLessons.md:84-90`, as read by `gt-tooling.md`) and would need adapting |
| 11 | Items of GameTheory's note for 4.34 → 4.35, in case the release candidate predates them (`recall` and `hidden` as identifiers, `Mathlib.Data.Prod.Lex`, `PMF.uniformOfFintype`, `stdSimplex`, `Measure.map`, `deriving Fintype`) | 0 each (`gt-tooling.md` 2.4, item 13) | none | none |
| 12 | Independent of the version: `Examples/clbodm_GA_Standalone.lean`, which the root file does not import, is ill-typed as committed (it declares a two-parameter `GTree` and uses three; `rt-upgrade.md` Sections 3 and 4) | 1 file | error whenever the file is compiled | for the library's owner; the trial repaired 36 lines in its copy |
| 13 | Memory | heavy modules peak at up to 13.4 GB resident, of which about 6.5 GB are memory-mapped Mathlib files (`rt-upgrade.md` Section 5) | — | build heavy modules alone, one thread |

### 7.3 Result of the trial (not mine; state of 3 December, 00:52 UTC)

All 342 modules and the root file compiled under Lean and Mathlib `v4.36.0`; the confirming full
build ended with "Build completed successfully (18936 jobs)". Breakages caused by the upgrade: 0.
Source changes in the library proper: 0 (`rt-upgrade.md` Section 8; `rt36-logs/progress.log`, last
entries). The trial's patch changes four files: the toolchain file, `lakefile.toml`, the manifest,
and the stale example of item 12 (`/home/user/stage0/rt36-v4.36.patch`; I listed its file headers).
The report was still marked interim when this note was written; its final version supersedes these
figures. **Not established** by the trial: whether the three Lean programs under `RT/tools/` compile
under the new version (they are not library modules).

### 7.4 Reading of the checklist

- **Required for the build:** item 1 only (two lines and the manifest).
- **Advisable:** item 2 (one line).
- **Can wait, but not for ever:** item 10 (432 mechanical renames), followed by the library's
  citation checks.
- **Not part of an upgrade: conversion to module files.** It would mean header edits in 343 files,
  a shift of every cited line number (the library's paper appendix cites files and lines), and an
  unknown number of `import all` lines for kernel evaluation in the 148 files of item 8
  (`gt-tooling.md` Section 6). Nothing forces it: ordinary files can import Mathlib `v4.36.0`.
- **Inference, to be tested once:** the framework does not need a commit in the library in order to
  compile it. Lake uses the root package's toolchain and Mathlib requirement (F4), and the trial
  compiled exactly the present sources with exactly the framework's pins. The library's own move to
  `v4.36.0` is then housekeeping for its stand-alone build, at a time its owner chooses. This agrees
  with Section 5.4 of the note on the library.
- The plan's sentence "one version behind, so adapting it should be small" (plan l. 1156-1157)
  holds for the build; it should mention the release candidate and the 432 deprecated uses.

## 8. Open questions (h)

### 8.1 For the user

| | Question | Needed by |
|---|---|---|
| 1 | Decision 8: is "connect to GameTheory by bridge theorems in a separate library, and reuse its conventions" an acceptable reading of "build on GameTheory wherever it fits"? (Sections 6.3, 6.4) | Checkpoint 0 |
| 2 | Scope of compatibility: is a bridge for real scalars, rate 0, a start state and resolved ambiguity enough? The alternative, asking GameTheory for moves without a law or for sub-stochastic steps, runs against its recorded decisions (Section 5.4, item 2) | Checkpoint 0 |
| 3 | Contact with GameTheory's maintainer: when, by whom, through which channel, and may the project be described? Proposal: before Stage 2, with Section 5.4 as the agenda | before Stage 2 |
| 4 | Contributions: should game-free mathematics (for example rank-based linear systems, lemmas for `Convexity.StdSimplex`) be offered to Mathlib or to `GameTheory.Math`, or stay in our repository? The answer sets the date of the module-file batch (Section 6.3, item 6) | Stage 1 |
| 5 | Bridge library inside the package (option B, recommended) or a sub-package (option C)? The same choice exists for the files that import the responsibility library | Stage 2 |
| 6 | File format: confirm ordinary files throughout for now, recorded as a representation choice | Checkpoint 0 |
| 7 | L3: is availability stored on information states (a menu per event type and information state) or kept per state with a law as a predicate; and does a policy read the event type? (Section 5.3, item 1) | task 0.5 |
| 8 | Recall: may the framework define the three predicates of G9 and use the weakest that suffices, although the glossary gives one informal definition (plan l. 286-287)? | Stage 4 |
| 9 | Human policies: a joint law π_ℋ(s, g) over the humans' action profile (`MT:146`) or products of per-human policies? A GameTheory bridge is possible either way (G6) | task 3.1 |
| 10 | Knowledge definitions (`G/Epistemic/Knowledge.lean`, 5 definitions): restate them when first needed and prove agreement in the bridge library (proposal), or import them? Importing would put the importing module into the bridge library | Stage 5 |
| 11 | Should warnings in `SafeAgents/` fail the build (library-level `warningAsError`), or be reviewed at checkpoints? | task 0.6 |
| 12 | Section 5.10 of the plan: are "sharing cannot hurt a team" and the Crawford–Sobel partition result meant as theorems? GameTheory offers no base for either: its cheap talk "is not the Crawford--Sobel privately informed sender--receiver model" (`G/Core/CheapTalk.lean:10-12`) | Stage 5 |

For the owner of the responsibility library (the same person): the timing of items 1, 2 and 10 of
Section 7.2 and the repair of item 12.

### 8.2 Not established; to test once Lean may be run

One scratch project outside the repository suffices for items 1 to 5.

1. An ordinary file, in a library with `allowNonModules = true`, that imports
   `GameTheory.Languages.FOSG` and `GameTheory.Math.Probability.Simplex` at tag `v4.36.0`: does it
   compile; how many GameTheory modules are compiled (expected from the import graph: 15, with
   4,826 lines); wall time and peak memory.
2. Whether a default `lake build` leaves GameTheory and `fixed-point-theorems` uncompiled when only
   the bridge library imports GameTheory.
3. The TOML entries of Section 6.3, item 5 (`scope`, `rev`, `allowNonModules` on a library).
4. The Lake warning with and without `allowNonModules`.
5. `lake env lean <file>` against `lake lean <file>` for a file whose imports lie in another
   package. From the sources (not run): `lake env lean` does not apply the `leanOptions` of the
   lakefile and reads the compiled imports as they are; `lake lean` builds the imports first
   (`TC/lake/Lake/CLI/Help.lean:858-866`, `:929-938`; `gt-tooling.md` D2, confirmed from the
   sources).
6. Which of the commits `c20fa93c` (tag `v4.36.0`) and `8aab006e` (`main`) is the later one.
7. Behaviour of `lake update` when our toolchain is newer than GameTheory's (testable only after
   the next Lean release).
8. The size of G5 and G6 in lines (Stage 2).
9. Sharing one package directory between the main package and a sub-package, if option C is chosen.
10. The plan's figures for GameTheory's commits, pull requests and issues, and what began on
    27 February 2026 (plan l. 1148-1152).

## Addendum: measured after this note was drafted (3 December 2026)

A probe project (Lean `v4.36.0`, Lake 5.0.0; the framework's Mathlib; GameTheory required at its
release tag `v4.36.0`, commit `c20fa93c`) settled items 1 to 6 of Section 8.2:

1. An ordinary file in a library with `allowNonModules = true` that imports
   `GameTheory.Languages.FOSG` and `GameTheory.Math.Probability.Simplex` compiles without warning.
   Lake compiles 15 GameTheory modules (4,826 lines) in about 20 s; the largest process has 3.2 GB
   resident memory, of which at most 0.5 GB are not memory-mapped files. The package
   `fixed-point-theorems` is fetched, and nothing of it is compiled.
2. The default build (a library that imports only Mathlib) compiles neither GameTheory nor
   `fixed-point-theorems`.
3. The TOML keys that work: `scope` with `rev`, or `git` with `rev`, for the requirement;
   `allowNonModules = true` directly under `[[lean_lib]]`. A misspelt key is ignored silently.
4. Lake's notice ("… which is designed for use with the module system; consider adding `module` to
   the start of this file") appears for imports of Mathlib and of GameTheory, once per import
   line, in every build, and fails a build under `--wfail`; the key removes it.
5. `lake env lean <file>` applies none of the options of the lakefile; `lake lean <file>` applies
   them and builds missing imports. The framework's `scripts/check.sh` therefore passes
   `-Dpp.unicode.fun=true -DautoImplicit=false -DrelaxedAutoImplicit=false
   -DmaxSynthPendingDepth=3` to `lake env lean`.
6. The commit read for this note (`8aab006e`) is exactly one commit after the tag `v4.36.0`
   (`c20fa93c`) and only deletes a documentation file.
7. A file with a `module` header can import Mathlib and GameTheory.

Not measured: the 41-module closure of the largest bridge; a shared package directory for a
sub-package; `lake update` when the framework's toolchain is newer than GameTheory's.

## Addendum 2: specification of the trial bridge (plan task 2.14; 3 December 2026)

Written before any Lean file of the task (plan rule 35). Question B7 is answered (the user, 3
December 2026): the dependency is added without contact, pinned at the release tag; the maintainer
is contacted when a bridge theorem is planned, with a text that the user approves then.

**What the step delivers.**

1. The requirement in `lakefile.toml`: GameTheory at its release tag `v4.36.0` (commit `c20fa93c`),
   and the test that the answer to question A2 names: the time of a `lake build` of the default
   target that has nothing to do, before and after, and the time of the fetch.
2. One file, `Trial/GameTheoryBridge.lean`, in the Lake library `Trial`. It imports
   `SafeAgents.Examples.Toy` and `GameTheory.Languages.FOSG`, and contains:
   - the compilation of a real event game form into `GameTheory.Languages.FOSG.Game`, with all data
     written out; the proof fields of GameTheory's structures and the proofs that a weighted list is
     a probability may be `sorry`;
   - the compilation of the tiny model of task 1.8, cast to ℝ, from the start state `s0`;
   - three statements without proof: (S1) in every state of the compiled protocol at most one player
     is active; (S2) the compiled protocol satisfies `WellFoundedPlay` (G8 of Section 4.3); (S3) for
     a legal profile, the law of the state after n steps of the compiled game, for n at least twice
     the rank of the start state (a move of the game form is two steps of the protocol), is the
     image of the framework's path law (the state half of G6).
3. A report in the file's header and in `HANDOVER.md`: what had to change in the data of the Stage 1
   sketch, every awkward spot (encoding overhead), and the list of GameTheory's declarations that
   the file uses.

**Interface.** The compilation has the interface of the tree view of the same trial file
(`EventGameForm.treeView`): a game form G over ℝ with `G.WF`, a start state x₀, a set of opened
movers, and a legal profile π that closes all other movers. "Resolved ambiguity" (plan task 2.14) is
the case in which the ambiguity agent is not opened; chance is never opened. The players of the
compiled game are all movers (the type `S.M`); a mover that is not opened is never active.

**Construction.** It follows G5 and G8 of Section 4.3 and uses the data of the Stage 1 sketch
(`GTState`, `gtActive`, `gtAvailable`, `gtTerminal`, `gtStepDraw`, `gtStepLand`, `gtObserve` in
`Trial/CoreSketch/Views.lean`), which were never compiled against GameTheory. Expected changes to
them, to be confirmed by the compiler:

| Field of GameTheory | Compiled from | Law of the core that the proof field needs |
|---|---|---|
| `State` | a state x before the draw, or a pending move (x, e, y) (`GTState`) | none |
| `Action i` | the one action type `S.A`, for every mover (L3) | none |
| `active` | the owner of a pending move, if it is opened (sketch: if it is not chance) | none |
| `available` | the menu of the label, `G.menuAt e y` | none |
| `terminal` | x terminal; and a pending move whose draw `G.pre x` does not charge (sketch: no pending move is terminal) | none |
| `step` before the draw | `G.pre x`, the undiscounted pre-event kernel (L4), as a `PMF` | `pre_nonneg`, `pre_mass` |
| `step` at a pending move | the landing kernel at the owner's action, or, for a closed owner, mixed by π | `land_prob`, `menu_ok`; π legal |
| `progress` | an action of the menu for an opened owner; nothing otherwise | `menu_ok` |
| information state of i | (`G.info i` of the current state, the event type if i is asked to move), overwritten at each step (`gtObserve`) | none |
| `menu` | the menu of the label; "do not move" otherwise, and where the label's menu is empty | none |
| `menu_adequate` | by construction (the menu is a function of the label; L3, item 1 of Section 5.3) | `menu_ok` |

The second clause of `terminal` is the point of the trial for L7. The core's laws speak only about
charged draws, while `step` and `progress` are asked for at every state that is not terminal (item 7
of Section 5.3). Declaring the pending moves that no draw produces terminal should make the record
definable without a subtype of states and without a law on uncharged arguments. If it does not, the
trial reports what L7 lacks.

**Existing declarations it builds on.** `EventGameForm`, `EventGameForm.WF`, `Profile`,
`Profile.IsPolicy`, `EventGameForm.mapK`, `EventGameForm.pathLawFrom`, `EventGameForm.endState`
(`SafeAgents/Core/Fin.lean`); `Meas.toPMFReal` (`SafeAgents/Bridges/Mathlib.lean`); the toy model
`Toy.game` and `Toy.prof` (`SafeAgents/Examples/Toy.lean`); the sketch data named above. Considered
and not used: `EventGameForm.stepAtPMF`, which is the closed kernel with an added absorbing state,
while the bridge needs the protocol with its movers open.

**What it leaves out.** Every proof. The statements G7 (values at rate 0), G9 (recall), G10
(synchronous rounds) and G11 (beliefs), the trace half of G6, and joint laws that are not products:
they belong to the library `Bridges/GameTheory` of a later stage. Discounting: GameTheory's types
carry none, so the bridge is at rate 0 only.

**Result (3 December 2026).** Delivered as specified, in `Trial/GameTheoryBridge.lean`, and further
than specified in one respect: every proof field of GameTheory's structures (`step` as a `PMF`,
`progress`, `menu_adequate`) and the statements S1 and S2 are proved; S3 is a statement without
proof. The expected changes of the table were the ones needed, and the second clause of `terminal`
settles the point about L7: no law on uncharged arguments and no subtype of states is needed. One
point was not foreseen: a policy of GameTheory needs a non-empty menu at every information state,
while the menu of a label of the framework may be empty, so the compiled menu says "do not move"
there. Measured: 0.2 s more for a default build with nothing to do; 19 s for the fetch; about 30 s
to compile the 23 modules of GameTheory that the file imports. For the later message to the
maintainer, the file's header lists the declarations of GameTheory it uses.

## Appendix A. Corrections to `plan.md` that follow from this note

Identifiers refer to the discrepancy tables of the five reports; "partly" marks rows that their
checkers corrected, and the correction is the form used here.

| Plan place | Correction | Report id |
|---|---|---|
| 3.2 (l. 147-150) | "finite and discrete game theory"; the versions are known (Section 3.1); delete "written without access to its repository page" | gt-tooling-D7, D9 (partly); gt-prob-D9 |
| 3.2 (l. 148-149); 4.7 (l. 393-396); decision 8 (l. 1001-1003) | GameTheory's scalars are four: probabilities in ℝ≥0∞ (`PMF`, support possibly countably infinite), utilities and values in ℝ, comparisons in extended reals, the executable layer in ℚ. Bridges cover normalised laws and rate-0 values, per start state, with ambiguity resolved (Section 4.1) | gt-design-D2, D3, D14; gt-prob-D4 (partly) |
| task 0.2 (l. 1148-1157) | "probability is finitely supported" is outdated since 25 September 2026; the architecture dates from 22 July 2026; contribution rules exist; the default build has 158 modules; the responsibility library is on a release candidate | gt-design-D1, D9, D10; gt-prob-D2; gt-protocol-D9; gt-tooling-D8, D10 |
| decision 8 (l. 995-1003); principle 5 (l. 1077-1080); 7.3 (l. 1115-1133); Stages 2 to 4 | say what "build on" means; add a bridge library to the layout; name `FOSG.Game` as the target; add a trial bridge to Stage 2 and the bridges G5 to G11 to Stages 3 and 4 | gt-design-D4 (partly); gt-prob-D5; gt-protocol-D10 |
| L8 (l. 1047-1053); task 0.4; 8.6 (l. 1545-1552) | add the module system and the file format; `allowNonModules`; no change in the responsibility library is needed for the framework to compile it (Section 7.4) | gt-design-D5 (partly); gt-tooling-D1 |
| rule 13a (l. 1474-1481) | the main library follows Mathlib's tags, the bridge library GameTheory's | gt-tooling-D3 |
| 5.1 (l. 434-439); task 1.2 (l. 1196-1200); Appendix A (l. 1769-1778) | a law that ties availability to the mover's information; policies supported on available actions; kinds of movers; the dependency of the action type on `owner e` | gt-design-D6; gt-protocol-D1, D6 (partly), D8 |
| L4 (l. 1039-1040); Appendix A (l. 1766, 1776) | a distinguished undiscounted pre-event kernel | gt-design-D3; gt-protocol-D4 |
| glossary (l. 252-254); 5.1 (l. 443); Appendix A (l. 1780) | the rank law on transitions of non-zero weight, and which transitions it covers | gt-prob-D6; gt-protocol-D5 |
| glossary (l. 286-287); 5.2 (l. 496-498); 5.7 (l. 740-741); tasks 4.1, 4.3 | recall through own-play records, in named strengths; "no mover acts twice at one information state" as a hypothesis of the unfolding; all of it relative to a start state | gt-protocol-D2, D3 (partly), D7; gt-strands-D7 |
| L1 (l. 1030-1033); rule 13a (l. 1480-1481) | Mathlib has `Convexity.StdSimplex`; module-valued expectation from the start; offer lemmas for Mathlib's type, not a new type | gt-prob-D3, D8 |
| L2; Appendix A (l. 1766-1780) | named universe variables; where `Fintype` and `DecidableEq` live | gt-design-D7 (partly); gt-prob-D7 |
| L9 (l. 1054-1057) | add the product-form predicate and the conditional probability system to the options | gt-strands-D6 |
| 3.1 (l. 118-123); 5.8 (l. 766); `Views/SG` (l. 1126) | "stochastic game form (terminating)"; bridges target `FOSG.Game`, never `Stochastic.Game` | gt-strands-D1 |
| 5.6 (l. 700-703); task 3.1 | say which class of human policies the embedding covers | gt-strands-D2 (partly) |
| 5.2 (l. 513-515); decision 9 (l. 1004-1005) | wording of group information: each member reads its own information; nothing is pooled without messages | gt-strands-D3 |
| 5.10 (l. 852-868) | attach the behavioural assumptions to the two statements on communication; sharpen the sentence on Aumann's theorem | gt-strands-D4, D5 |
| tasks 3.1, 4.4 (l. 1276-1277, 1314-1315) | state both with an explicit correspondence of profiles, at the level of the waypoint chain; time box; G10 as a cross-check | gt-strands-D8; gt-protocol-D10 |
| rule 9 (l. 1458-1461); task 0.6 (l. 1171-1175); 9.1 (l. 1568) | single-file checks and the lakefile's options; stale compiled imports; a semantic axiom audit; import checks; `autoImplicit = false` on our library | gt-design-D12; gt-tooling-D2, D4, D5, D6 |
| 6.2 (l. 1026-1028) | give each representation choice a test that could refute it, and name the slice that runs it | gt-design-D8 |
| reference (l. 1704-1705) | cite as in `GT/CITATION.cff`, with the tag or commit used | gt-design-D11; gt-prob-D9; gt-tooling-D9 (partly) |

Not a correction of the plan: `gt-prob-D1` (partly confirmed) concerns a proposed amendment of the
EMPO scales (`FW/HANDOVER.md:67-68`), not the paper; it belongs in the note on the materials.

## Appendix B. Tooling practice of GameTheory worth copying (for plan task 0.6)

From `gt-tooling.md` Section 1 and its verification; nothing was run.

| Practice | Place | Proposal for our repository |
|---|---|---|
| Semantic axiom audit: a command walks over every constant of the library, collects its axioms and fails unless they are among `propext`, `Classical.choice`, `Quot.sound` | `GT/lint/GameTheory/AxiomAudit.lean:430-448` | add as a non-default library; our `scripts/audit.sh` is a textual search and cannot see axioms that enter through imports |
| Source checks: no library module imports a test or experiment; every module is covered by the lint or audit driver | `GT/scripts/audit.py:180-181`, `:229-246` | two checks: nothing under `SafeAgents/` imports `Trial.*`, `GameTheory.*` or `Responsibility.*`; every file under `SafeAgents/` is reachable from the root file |
| Version check: package version, toolchain, Mathlib tag and manifest agree | `GT/scripts/audit.py:277-287` | three lines of script |
| One lessons note per Lean upgrade | `GT/docs/Lean43*BumpLessons.md` | as plan rule 13a already says |
| Mathlib requirement last | `GT/lakefile.lean:41` | adopt when a second requirement is added |
| Options per library, not per package | `GT/lakefile.lean:48-50` | `autoImplicit = false` and, if wanted, `warningAsError` on the library `SafeAgents` only |
| Set-up script for a fresh container that links the elan shims and fetches the Mathlib cache | `GT/scripts/cloud-setup.sh` (as read by `gt-tooling.md` Section 4) | copy with attribution; it removes the need for the `export PATH` of plan rule 13 |
