# Steerability: specification of plan task 2.2 (draft, 12 December 2026)

Written before the trial files of the task (plan rule 35). The source is the steerability note
(Heitzig 2026a, `literature/steerability-note/`), cited by section, equation and proposition. Where
the short paper based on it differs, the note is followed (plan Section 3.2; question E15). The
plan's task 2.2 and task 4.5, Sections 4.4, 4.5, 5.4, 5.5 and 5.7, and the questions C11 to C16,
D11 and D18 are the frame. This note is phase 1 of the task. It contains no Lean. Phase 2 writes
the trial files after the main session has reviewed this note.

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
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. The
note's quantities S_r⁺, S_r, F, F⁰, the greedy variants, R_e and M(s) are candidates (decision 16)
or derived objects, and their doc comments say which. The note's characterisation of F is a
statement to be proved in Stage 4 (question C14, the user's decision of 3 December 2026). It is not
a requirement. Each reading of an axiom is a statement of its own.

Contents: 1. What the step delivers. 2. Part (A). 3. Part (B). 4. Building blocks, locality and the
test of L12; what the strand reads of `Models/Goals.lean` and `Power/Metrics.lean`. 5. Scalars. 6.
Open points.
7. What is not in this step. 8. Findings for the note of Checkpoint 2.

---

## 1. What the step delivers

Two trial files. Neither changes the core, `Models/Goals.lean`, `Power/Metrics.lean` or any other
trial file.

- `SafeAgents/Steer/Strategic.lean`: part (A), the strategic setting on any finite model.
- `SafeAgents/Steer/Sequential.lean`: part (B), one robot in a layered sequential model on the
  core's event game forms.

Both use the namespace `SafeAgents.Steerability`, the planned namespace of the strand (`NAMES.md`),
so that the definitions can later move to `Steerability/Metrics` unchanged. The names below are
proposals in the spirit of the candidates `prevCap`, `steer`, `prevRec`, `fleet…` of `NAMES.md`,
Section 5.3. They are fixed in phase 2 and entered in `NAMES.md` by the main session.

**When a test passes** (as in `notes/power-axiomatics.md`, Section 6.5). A test passes if its
statements can be written and proved against the core as it is. A test fails if a statement
cannot be written, or cannot be proved, without a change of the core. A failure is a finding for
the note of Checkpoint 2, together with the change that it would need, which would be a second
core batch (plan Section 1.6). The tests of this step are those of L6 (prevention goals, which refer
to actions) and of L12 (the prevention capability and the worst-path product as stage operators).
Structural lemmas (locality, defining equations, uniqueness) are proved in phase 2. The
statements of the note are written with `sorry` in phase 2, and their proofs belong to task 4.5
(plan rule 37). They are proved since; see Section 9.

### 1.1 Declarations of `SafeAgents/Steer/Strategic.lean`

K is a linearly ordered field (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`, as in the
other trial files). ℝ is used where logarithms or real powers occur (Section 5).

| Proposed name | Type, in words | Note |
|---|---|---|
| `deficit κ caps` | for a natural number κ and a list of capabilities in K: Σ_x ((x⁻¹)^κ − 1), the note's D for ζ′ = 1/κ | §7, before Prop. 9 |
| `prevCount κ caps` | 1 + `deficit κ caps`, the count-level form of (6): 2^(−S/ζ′) for ζ′ = 1/κ | (6), decision 7 |
| `steer ζ′ caps` | for real ζ′ > 0 and a list of reals: −ζ′ log₂(1 + Σ_x (x^(−1/ζ′) − 1)) | (6), (7) |
| `steerInf caps`, `steerMin caps` | Σ_x log₂ x (the case ζ′ = ∞ of (6)) and log₂ of the minimum (the limit ζ′ → 0, with the minimum of the empty list 1); their count-level forms are the product and the minimum over K | (6), Prop. 1(c) |
| `attCount n caps`, `steerAtt ζ′₊ caps` | Σ_x x^n over K, and log₂ Σ_x x^ζ′₊ over ℝ | (4) |
| `fleetCount e counts` | for an integer e and a list of count-level values in K: Σ c^e, the additive quantity of F (e = ξ′ζ′ on the values 2^(−S_r/ζ′); e = −ξ′ on the values 2^(S_r⁺)) | (5), Section 5.4 of the plan |
| `fleet0Count e counts` | Σ (c^e − 1), the additive quantity of F⁰ | (17) |
| `fleet ξ′ vals`, `fleet0 ξ′ vals` | for real ξ′ > 0 and a list of reals: F of (5) and F⁰ of (17) | (5), (17) |
| `StratSetting K Σ Ω` | a structure: a list `strats` of the overseer's strategies, a law `law σ` in `FinDist K Ω` of the outcome for each strategy, and the robots `robots`, a list whose entries are lists of events `Ω → Bool`, the cells of one robot | §1 |
| `StratSetting.WF` | a proposition: the list of strategies is not empty, every law is a probability, and the cells of every robot partition Ω | §1 |
| `cellsOf β part` | for a behaviour map `β : Ω → Bh` and a list `part` of events on the behaviours: the cells as events on Ω (`c ∘ β`) | §1 |
| `StratSetting.ofForm G base h strats x₀ robots` | the setting of a finite event game form: Ω the histories `List (Move S X)`, the law of σ the path law `G.pathLawFrom (base.update h σ) x₀`, and each robot given by a behaviour map with a partition | §1; plan task 2.2 (A) |
| `StratSetting.prob s σ g` | P_σ(g) in K, the mass of the event g under `law σ` | §1 |
| `StratSetting.cap s g` | p(g) in K: the maximum of P_σ(g) over the list of strategies, a fold of `max` over the list as in `Staged.withChoice` | (1) |
| `StratSetting.prevCap s c`, `attCap s c` | q(c) = p(complement of c) and p(c), in K | (2) |
| `steerCount κ s i`, `steerR ζ′ s i` | the count-level standard steerability of robot i, `prevCount κ` of its list of q(c), and S_r over ℝ (for `s : StratSetting ℝ Σ Ω`) | (7) |
| `attSteerCount n s i`, `attSteer ζ′₊ s i` | the same for S_r⁺ | (4) |
| `jointCells s`, `jointAttSteer ζ′₊ s` | the joint goal set G_R (conjunctions of one cell of each robot, in list order) and S_R⁺ | (4) |
| `unionCells s`, `unionSteer ζ′ s` | the union goal set (all cells of all robots) and S_R^∪ | §7, before Prop. 9 |
| `fleetSteer ξ′ ζ′ s`, `fleetSteer0 ξ′ ζ′ s`, `fleetAttSteer ξ′ ζ′₊ s` | F, F⁰ and F⁺ of a setting over ℝ: `fleet` and `fleet0` applied to the robots' values | (5), (17) |
| `OpenLoop s i` | a proposition: the probability of every cell of robot i is the same under all strategies | §1 |
| `coalition s blocks` | the setting whose robots are the blocks of a grouping of the robots, each block one robot with the conjunction cells (the coalition merge for attainment) | §6, before Prop. 7 |
| `StratSetting.prod ss` | the product fleet of a list of one-robot settings with one type of strategies and of outcomes: strategies are the lists of one strategy per component (`List.sections`), outcomes are lists, the law is the product, and the cells of robot i read coordinate i | §6, before Prop. 7 |
| statements | Section 2.3 | Props. 2, 7, 9(a), (16) |

### 1.2 Declarations of `SafeAgents/Steer/Sequential.lean`

| Proposed name | Type, in words | Note |
|---|---|---|
| `autoStaged G τ next acc` | for a type Q of automaton states, a state policy `τ q` for every q, a transition `next : Q → Move S X → Option Q` (`none`: the goal is lost) and accepting states `acc : Q → Bool`: a `Staged G (Q → K) (Q → K) (Q → K)`, the capability of a goal that a deterministic automaton reads off the moves | L6; power-axiomatics §6.5 (S3) |
| `autoStaged_local` | locality, given `(τ q).OnMenu G` for every q | L12 |
| `autoOpt G τ next acc who` | `(autoStaged G τ next acc).withChoice who pmax`, where `pmax` is the pointwise maximum on `Q → K`; with `autoOpt_local` | L12; D11 |
| `autoAccepts next acc q h` | a Boolean: running the automaton from q along the history h reaches an accepting state before it loses the goal | glossary "Cylinder set" |
| `autoValue_eq_pathLaw` | for a family that does not depend on q: the value is the mass of the accepted histories under `G.pathLawFrom` | L6, L14 |
| `PrevState C` | `Bool × List C`: a flag "the robot's moves of the current event are not counted" and the cells still to be avoided | plan 4.5 ("counted from the next state") |
| `prevNext r cellOf` | the transition of trajectory prevention goals: a counted move of the robot r with an action in the next cell loses the goal, one outside it removes that cell; a move of the robot while the flag is set changes nothing; a waypoint move clears the flag | §4; D18 |
| `OneRobotMovePerEvent G r x₀` | a proposition: every completed event of every history from x₀ contains exactly one move of r | Section 3.2 |
| `prevCap G r cellOf τ g x`, `prevCapOpt G h r cellOf τ g x` | C^g(x) in K under a given family of policies, and its maximum over the actions of the overseer h at every move of h: the values of `autoStaged` and `autoOpt` at `(true, g)` | (11); plan 4.5 |
| `prevCap_eq`, `prevCapOpt_eq` | the defining equations (from `Staged.value_eq`) | |
| `prevCap_le_prevCapOpt` | for every family legal at the draws: the given-policy value is at most the optimum (the state-wise maximum is a ceiling) | D11 |
| `prevCapOpt_attained` | if the information map of h is injective on the pre-event states of its moves, a family of state policies of h that read its information attains the optimum | D11 |
| `prevFamily cells` | the goal family of trajectory prevention goals: a `GoalFamily (List C) (List C) (List C)` whose carrier is the lists of listed cells, whose meaning is the list itself, and whose aim is the goal itself | model design §5.1; decision 6 |
| `prevCapRecord H G π h r cellOf g x` | `prevCap` under the constant family `H.aimed G π h g`, the believed behaviour of the record for this goal | plan 5.7; decision 6 |
| `goalsUpTo cells n`, `goalsUpTo_length` | the list of all lists of cells of length at most n (G(s) at the horizon n), and its length Σ_{k ≤ n} |cells|^k | §4 |
| `steerCountAt`, `steerAt`, `steerGivenAt` | 2^(−S_r(s)/ζ′) over K, S_r(s) over ℝ, and the same for a given family (Ŝ_r(s) for the greedy family) | §4 |
| `Layered G L` | a proposition: the layer function L : X → ℕ falls by one on every waypoint move, is kept by every other move, and a state is terminal iff its layer is 0 | C13 |
| `fleetSteerAt` | F applied to the values S_r(s) of several robots, each computed with the same policies of the others | C14 |
| `LayeredModel K St Ah Ar C` | the note's sequential model as a type: the number T(s) of remaining steps, the overseer's menus A_h(s), the robot's action set A_r, its policy π_r(s) in `FinDist K Ar` (also at states with T(s) = 0), the joint kernel P(s′ | s, a_h, a_r), and the partition `cellOf : Ar → C` with the list of cells | §4; D18 |
| `LayeredModel.WF` | a proposition: menus non-empty where T(s) > 0; π_r(s) a probability on A_r; the joint kernel a probability where T(s) > 0, charging only s′ with T(s′) + 1 = T(s) | §4 |
| `succ`, `avoid` | P(s′ | s, a_h), the joint kernel with the robot's action integrated out, and the probability 1 − π_r(s)(c) that the robot's action at s lies outside the cell c | §4 |
| `LayeredModel.prevCap M s c` | q(s, c) in K, the maximum over A_h(s) of Σ_{s′} P(s′ | s, a_h)·avoid(s′, c) | (9) |
| `greedy`, `IsGreedy` | the greedy action as data, `greedy : St → C → Ah`, and the hypothesis that it lies in A_h(s) and attains q(s, c) | C12; D11 |
| `sig`, `sigTilde` | σ(s, c) and σ̃(s, c) in `FinDist K St` | (10) |
| `capNote`, `capGreedy` | C^g(s) by the note's recursion (11) and Ĉ^g(s) by (12), by structural recursion on the goal | (11), (12) |
| `capExact`, `capExactGreedy` | the probability of the goal event in the note's simultaneous step (reading (iii)): for the optimal and for the greedy overseer | C11 |
| `SuccIndepRobot M`, `RobotDeterministic M` | propositions: the successor does not depend on the robot's current action (as denotations); π_r(s) is a point mass at every s | C11; E13 |
| `capExact_eq_capNote`, `capExactGreedy_eq_capGreedy` | under either proposition, the exact capabilities satisfy (11) and (12), for goals of length at most T(s); for the greedy overseer also under q(s, c) > 0 wherever T(s) > 0 | C11 |
| `goalSum cap e s` | N_e(s) = Σ_{g ∈ G(s)} cap(g, s)^e for an integer e (`zpow`), with N_e for `capNote` and N̂_e for `capGreedy` | §4 |
| `prevKernel e`, `prevRec e`, `prevRecPair e` | the kernel Σ_c q(s, c)^e σ̃(s, c) on St, R_e by `linSolve` with the rank T, and the pair (R_e, R_0) as one system over the product semiring K × K | (13); plan 5.4 |
| `prevRec_zero_eq_card` | R_0(s) = |G(s)|, for q > 0 | plan 5.4 ("to be proved"; proved since) |
| `worstPath M` | M(s) by the core's recursion on the rank (`rankFix` with the rank T), with `worstPath_local` (`RankLocal`) | Prop. 3(e) |
| `prop3a` to `prop3e` | the statements of Proposition 3 | Section 3.5 |
| `StepState St Ah`, `toGame M` | the states of the image (round states, intermediate states after the overseer's sub-move, one terminal state) and the event game form of a `LayeredModel` | Section 3.1 |
| `toGame_wf`, `toGame_layered`, `toGame_oneRobotMove`, `toGame_observes` | the image is well-formed, layered with L = T + 1 on round and intermediate states, has one robot move per event, and the overseer's information determines its pre-event state | C11, C13, D11 |
| `prevCapOpt_toGame`, `prevCap_toGame_greedy` | at round states and for goals of length at most T(s), the optimum of the image is `capExact`, and the value under the greedy family is `capExactGreedy` | C11 |
| `worstPathStaged M`, `worstPathStaged_local`, `worstPath_toGame` | M(s) as a stage operator on the image, with values in `Option C → K`; locality; agreement with `worstPath` at round states | L12 |
| examples over ℚ | the counterexample of E13 (exact capability 1/2, recursion (11) 1/4), evaluated by the core's table evaluator | E13; L15 |

---

## 2. Part (A): the strategic setting

### 2.1 Data

The note's Section 1: one overseer with a finite set Σ of pure strategies, robots with fixed
policies, each robot r with behaviours B_r and a partition G_r of them, and for each σ a law P_σ of
the joint behaviour. The setting stores the outcome type Ω and, for each robot, its cells as events
on Ω. This form keeps the behaviour map and the partition together, `{ω : β_r(ω) ∈ c}`, which the
note identifies with the cell (§1). The constructor `cellsOf` forms them from a behaviour map and
a partition of the behaviours. Two reasons support this form:

- a coalition merge (§6) gives the merged robot the conjunctions of its members' cells, and these
  are again events on Ω, so a merge does not change any type. The behaviour types do not need to
  differ between robots, and the joint behaviour need not be a dependent product;
- a robot after the merge of Prop. 7(c) has a goal set that is not a partition (the union of several
  partitions). The steerability functional (6) is therefore defined on any list of capabilities
  (Section 2.2), and the partition property is a named predicate (`StratSetting.WF`) that only the
  statements which need it assume.

On a finite model (`StratSetting.ofForm`) the outcomes are the complete histories, and the law is
the core's path law under the policy in which the overseer h follows σ and the others follow a
fixed state policy (`StatePolicy.update`). A behaviour map reads a history. Two examples are the
robot's own record (`EventGameForm.ownRecord`, its labels and actions), which is the action
trajectory of the note, and the end state. Histories record the actions taken (L14; decision C30).
The strategies are any finite non-empty list of the overseer's state policies, for example its pure
ones. The note's maximum over pure strategies (1) is then a maximum over that list. That mixing
does not help (§1, after (1)) is not stated in this step.

### 2.2 Objects

- p(g) (1), q(c) (2) and the attainment capability p(c), in K.
- The steerability functional (6) on a list of capabilities. Its count-level form is
  `prevCount κ caps` = 1 + Σ_x ((x⁻¹)^κ − 1) with κ = 1/ζ′ natural, so that 2^(−S/ζ′) is that
  value (decision 7). Over ℝ it is `steer ζ′ caps` for real ζ′ > 0. The two ends are `steerInf`
  (ζ′ = ∞, count level: the product) and `steerMin` (ζ′ → 0, count level: the minimum).
  S_r (7) is the functional applied to the robot's list of q(c). S_R^∪ is the functional applied to
  the union goal set.
- The attainment functional (4), `attCount n caps` = Σ_x x^n and `steerAtt ζ′₊ caps`. S_r⁺ and
  S_R⁺ are the functional applied to p(c) of the cells of r and of the joint cells.
- The fleet aggregates, as functions of the list of the robots' values (so (sP0) holds by
  construction): F = −(1/ξ′) log₂ Σ_r 2^(−ξ′ S_r) (5), the default, and
  F⁰ = −(1/ξ′) log₂(1 + Σ_r (2^(−ξ′ S_r) − 1)) (17), a named variant (question C14). Their
  additive quantities, with which groups are formed (plan Section 5.4), are Σ_r 2^(−ξ′ S_r) and
  Σ_r (2^(−ξ′ S_r) − 1). At count level, with m = ξ′ζ′ natural, 2^(−ξ′ S_r) = (1 + D_r)^m.
  F⁺ is `fleet` applied to the values S_r⁺, and at count level 2^(−ξ′ S_r⁺) = (2^(S_r⁺))^(−ξ′)
  for natural ξ′, an integer power (`zpow`).
- Linking lemmas over ℝ, one per functional: for ζ′ = 1/κ and positive capabilities,
  `steer ζ′ caps = −ζ′ log₂ (prevCount κ caps)`; likewise for `steerAtt`, `fleet` and `fleet0`.
- Positivity: where q(c) = 0 the note sets S_r = −∞. In the framework, positivity of the
  capabilities is a hypothesis of the statements and not a convention for division by zero
  (decision 7). No value −∞ is represented in this step (Section 7).

### 2.3 Statements of the narrow scope that belong to (A)

Each statement is written at count level over K with natural parameters, and in logarithmic form
over ℝ for real parameters (decision 15's pattern; plan Section 3.3). All of them were `sorry` in
phase 2; for their status see Section 9.

- **Proposition 2** (stated for any list of capabilities in (0, 1] and specialised to a robot's
  cells, with n ≥ 1 the length of the list).
  (a) Count level: 1 ≤ `prevCount κ caps`, with equality iff every capability is 1. Over ℝ:
  `steer ζ′ caps ≤ 0`, with equality iff every capability is 1.
  (b) Monotonicity. Count level, for natural θ ≥ 1: `prevCount (θκ) caps ≤ (prevCount κ caps)^θ`.
  Over ℝ: ζ′ ↦ `steer ζ′ caps` is antitone on (0, ∞). The bounds (8), at count level:
  `(min caps)⁻¹^κ ≤ prevCount κ caps ≤ min(n·(min caps)⁻¹^κ, (prod caps)⁻¹^κ)`. Over ℝ:
  Σ log₂ x ≤ S ≤ log₂ min and S ≥ log₂ min − ζ′ log₂ n.
  (c) Over K: if robot i is `OpenLoop` and shows cell c with probability π(c) under every
  strategy, then q(c) = 1 − π(c).
- **Equation (16)**, for `fleet` on any list of n ≥ 1 reals and hence for F and F⁺:
  min − (log₂ n)/ξ′ ≤ F ≤ min. At count level for `fleetCount`: max ≤ Σ ≤ n·max on non-negative
  values.
- **Proposition 7.**
  (a) Representative merges: for every grouping of a list of reals into blocks,
  `fleet ξ′ (blocks.map (fleet ξ′)) = fleet ξ′ blocks.flatten`, and the same at count level
  (associativity of the sum). This covers F and F⁺.
  (b) Attainment. For every function F̃ from settings to ℝ that equals S_r⁺ on settings with one
  robot and is invariant under `coalition`: F̃ = S_R⁺ on every setting, and F̃ = Σ_r S_r⁺ on
  product fleets. Two concrete statements over ℝ follow. The first is a violation of the
  reading of (sP6) in Table 1 of the note: there are two product fleets of deterministic robots
  with 4 and 1 freely selectable behaviours and with 2 and 2, whose values S_r⁺ (2, 0) and (1, 1)
  differ by a transfer from the more to the less steerable robot, and on which F̃ is equal. The
  second: on two robots with two freely selectable behaviours each, F̃ = 2 and F⁺ = 1 − 1/ξ′.
  The equation on product fleets is Prop. 8(a) composed with the first claim. Prop. 8(a) is not in
  the narrow scope, so it enters only as a lemma of 7(b), with `sorry` (Section 6.2,
  question S1).
  (c) Prevention. For ξ′ = 1/ζ′ (count level: m = 1) and every grouping of the robots into blocks,
  each block one robot with the union of its members' cells: F⁰ is unchanged. At count level this
  says that the deficit of a union is the sum of the deficits. Over ℝ, F⁰, as a function of the
  list of values, satisfies the reading of (sP6) in Table 1: moving δ > 0 of steerability from a
  more to a less steerable robot, with the order kept, raises F⁰.
- **Proposition 9(a).** S_R^∪ = −ζ′ log₂(1 + Σ_r D_r), which is F⁰ with ξ′ = 1/ζ′, and
  Σ_r S_r ≤ S_R^∪ ≤ min_r S_r. At count level: `deficit` of the union = Σ_r D_r, and
  max_r (1 + D_r) ≤ 1 + Σ_r D_r ≤ Π_r (1 + D_r) for D_r ≥ 0.

**The characterisation of F** (task 4.5; question C14, the user's decision of 3 December 2026;
decision 15). Observation 1 of the note obtains (5) from (sP0) to (sP8) by renaming the humans of
the EMPO paper's characterisation of present aggregate power to robots, and I_h to a robot-level
steerability. Its statement is therefore the following. For every reading of (P0) to (P8) under
which task 2.1 (e) states the characterisation of present aggregate power, the same statement for a
fleet functional of the robots' values, split into sufficiency (over K at count level and over ℝ),
independence and necessity (over ℝ). The note says that its proofs use only that the aggregated
values range over all reals (Observation 1). The statement is therefore made for functionals on
lists of arbitrary reals. Two further statements belong beside it, and both are results:

- the standard S_r takes values in [−∞, 0] only, and (sP4) speaks of a robot with S_r → ∞;
- for the standard S_r, (sP8) holds for F only at ζ′ = ∞ (the note, after Prop. 15), and (sP5)
  read literally can fail for ξ′ζ′ ≠ 1 (question E14, with a numerical case).

Proposal: phase 2 writes this statement as a `def … : Prop` only once the readings of (P0) to (P8)
of task 2.1 (e) are in the repository, and reuses them by renaming. Until then it stays in this note
(Section 6.3, choice 12).

---

## 3. Part (B): one robot in a layered sequential model

### 3.1 How the note's simultaneous step is written (question C11, working default (iii))

In the note (§4), the overseer chooses a_h ∈ A_h(s) in state s, while the robot draws a_r from
π_r(s) at the same time, and the successor follows P(s′ | s, a_h, a_r). The core has one mover per
move, and a simultaneous selection is written as successive sub-moves that the movers do not see of
each other (`notes/model-design.md`, Section 3.3). The image `toGame M` of a `LayeredModel` M has
these parts:

- the movers overseer and robot, both of kind player. The event types are the movers, and the
  actions are `Ah ⊕ Ar`;
- at a round state s with T(s) > 0: the overseer's sub-move, not a waypoint, with menu A_h(s),
  landing in the intermediate state (s, a_h). Then the robot's sub-move, a waypoint, with menu A_r,
  landing by P(· | s, a_h, a_r) in round states;
- at a round state s with T(s) = 0: only the robot's sub-move, a waypoint, landing in the terminal
  state. The note's robot also acts where T(s) = 0, and this one extra move is the horizon shift of
  question C13;
- information: both movers see the round state, and the robot does not see a_h. The robot's
  policy reads its information (π_r(s)). The weight of a move is not read (no discounting in the
  note). The law of the waiting time is the fixed duration 1 on waypoint moves and no wait on the
  overseer's sub-move, as in `Trial/Power/Round.lean`.

**The order of the sub-moves matters for the optimum.** For linear values under policies that read
information states, the order of hidden sub-moves has no meaning (`notes/model-design.md`,
Section 3.3). The optimal capability, however, is computed by `withChoice`, the state-wise maximum,
which is the value of an optimiser who observes the state (D11). With the overseer's sub-move
first, the state at which the overseer chooses does not yet contain a_r, and the state-wise
maximum is the value of reading (iii). With the robot's sub-move first and a state that records
a_r, the same maximum lets the overseer see a_r, which is reading (ii) (register ST-2). The image
therefore writes the overseer's sub-move first. That this gives reading (iii) is the statement
`prevCapOpt_toGame`.

**How histories record actions.** A history is a list of `Move S X`, and each move records its
action (L14). The automaton of Section 3.2 reads the robot's action from the move at the land stage,
which receives the whole move (x; e, y, a, x′). No state needs to record the action. Recording it
in the state would be reading (ii), and the register says that recording the last action as a held
control does not reproduce (9) to (13).

**Equation (11) as a theorem.** `capExact` is the probability of the goal event in the note's
game. Writing E^g(s) for the capability of g counted from the robot's action at s itself:

- C^[](s) = 1 and C^(c::g)(s) = max_{a_h} Σ_{s′} P(s′ | s, a_h) E^(c::g)(s′);
- E^[c](s) = avoid(s, c);
- E^(c::d::g)(s) = max_{a_h} Σ_{a_r ∉ c} π_r(s)(a_r) Σ_{s″} P(s″ | s, a_h, a_r) E^(d::g)(s″).

(11) is the recursion with E^(c::g)(s′) replaced by avoid(s′, c)·C^g(s′). The two agree if the
successor does not depend on the robot's current action (`SuccIndepRobot`; the working default of
C11). They also agree if π_r(s) is a point mass at every s (`RobotDeterministic`; reading (i), in
which all readings agree). Without such a hypothesis they can differ (E13: 1/2 against 1/4, an
example over ℚ in the file). Agreement of any statement with the note carries one of these
hypotheses (plan task 4.5).

### 3.2 Trajectory prevention goals on any event game form

The plan's glossary (Sections 4.5 and 5.5) defines a trajectory prevention goal (c¹, …, cᵏ) of
action cells of one fixed partition of the robot's actions (D18). It is attained if the robot's
action at step j, counted from the next state, lies outside cʲ for every j ≤ k. It is a set of
finite history prefixes, attained at the first hit. This is the open point of L6 ("meanings that
are sets of finite history prefixes, such as prevention goals"). The step represents it, without a
change of the core, by a deterministic automaton that reads moves:

- automaton states `PrevState C = Bool × List C`: a flag "the robot's moves of the current event are
  not counted", and the cells still to be avoided. The goal g at x starts in `(true, g)`, which
  implements "counted from the next state". The flag is cleared by the waypoint move that ends the
  current event;
- transition `prevNext r cellOf` at a move m: if the owner of m is the robot r and the flag is
  clear, an action in the next cell loses the goal and an action outside it removes the cell. A move
  of r while the flag is set changes nothing. If m is a waypoint move, the flag is cleared;
- accepting: no cell remains. An accepting state has the value 1. At a terminal state a goal that
  is not attained has the value 0. Under layering this value is not read for the goals of G(s).

The generic object is `autoStaged`: a staged recursion with values in `Q → K`. This is the device
of the shape test (S3) (`notes/power-axiomatics.md`, Section 6.5), which reads the landing states
of waypoint moves. Here it reads whole moves. The act stage takes the expectation under the
policy `τ q` of the current automaton state, and the land stage passes on the value of the landing
state at the next automaton state (0 if the goal is lost). `autoValue_eq_pathLaw` states the
meaning: for a family that does not depend on q, the value is the probability under the core's path
law of the histories that the automaton accepts. These histories are cylinder sets (glossary).

**Steps.** On the note's model every event contains exactly one robot move, and there "step j" is
the j-th event after the current one. On a general form an event can contain several robot moves or
none. The automaton counts the robot's moves, and the statements of this step about a general form
(defining equations, `prevCap_le_prevCapOpt`, `prevCapOpt_attained`, `autoValue_eq_pathLaw`) hold
for this count without a hypothesis on events. Under `OneRobotMovePerEvent`, which the image
satisfies (`toGame_oneRobotMove`), robot moves and events are counted alike. What a step
is without this hypothesis no source decides (Section 6.2, question S2); ruling 52 does: step j is
the j-th event, and its cells partition the robot's whole behaviour within one event
(`Steer/Event*.lean` in `SafeAgents/` and `Trial/`; status at the end of this note).

**Capabilities** (question C12, default; question D11, default; plan 4.5):

- for a given behaviour of the overseer, linear per goal (decision 6): `prevCap` with a family of
  state policies indexed by the automaton state. The plan's default, one believed behaviour per
  goal read from the record (`prevCapRecord`: `H.aimed G π h g`, the goal as its own aim), is the
  family that is constant in the automaton state. The greedy overseer of the note, which plays the
  greedy action for the next cell that its current action can still influence, is a family that is
  not constant. No analogue of Assumption T (one target at a time) is assumed for prevention goals;
- optimal: `prevCapOpt`, with the overseer's act stage replaced by the pointwise maximum over its
  menu (`withChoice`). `prevCap_le_prevCapOpt` holds on every well-formed form, without a hypothesis
  on what the overseer observes: the state-wise value is a ceiling. That the ceiling is attained by
  policies that read the overseer's information is proved under the hypothesis of D11
  (`prevCapOpt_attained`), which the image satisfies by construction (`toGame_observes`);
- q(s, c) is C^[c](s), the goal of length 1.

**Steerability.** S_r(s) is the functional (6) of Section 2.2 applied to the list of C^g(s) for g in
G(s) = `goalsUpTo cells n`, at the horizon n. Under `Layered G L` with one robot move per event,
n = L(x) − 1 at states where an event starts. Ŝ_r(s) is the same for the greedy family.
`fleetSteerAt` applies F to the values S_r(s) of several robots, each computed while the others
follow the fixed policies (question C14, default).

### 3.3 Layering (question C13, default (a))

The plan's wording, "the rank falls by one per round, and a state is terminal iff its rank is 0",
cannot hold when a round is written as two sub-moves, because each move lowers the rank (the rank
law). Layering is therefore stated with a layer function of its own (`Layered G L`): every waypoint
move lowers L by one, every other move keeps it, and a state is terminal iff L = 0. The core's rank
stays the rank. In the image, L = T + 1 on round and intermediate states and 0 at the terminal
state, and the rank is 2T + 2, 2T + 1 and 0. The horizon is shifted by one, as C13's default says:
the goals at a round state s are those of length at most T(s) = L − 1. `prevRec_zero_eq_card`
states R_0(s) = |G(s)| on the type, under the laws of the type and q > 0. This is the plan's "to
be proved" (Section 5.4).

### 3.4 The note's recursions on the type

On the `LayeredModel` the note's formulas are written as they stand. The cells take the place of
single actions (D18), and the note's case is `cellOf = id`:

- q(s, c) (9), the greedy action as data with `IsGreedy` (ties: question C12, default), σ(s, c) and
  σ̃(s, c) (10). σ̃ divides by q(s, c), so q > 0 is a hypothesis (decision 7);
- C^g(s) by (11) (`capNote`) and Ĉ^g(s) by (12) (`capGreedy`), by structural recursion on the goal,
  and the exact `capExact` and `capExactGreedy` of Section 3.1;
- N_e(s) and N̂_e(s) for an integer e (`zpow`; e = −κ for the standard form, e = 0 for |G(s)|, e ≥ 1
  for the attainment-type case);
- R_e (13): the linear system V = 1 + K_e V on St with K_e(s, ·) = Σ_c q(s, c)^e σ̃(s, c), solved
  by the core's `linSolve` with the rank T, terminal states having no row. The plan treats the pair
  (R_e, R_0) as one system with values in pairs (Section 5.4). The two components have different
  kernels (weights q^e and 1). Over K they are therefore two systems. They are one system over
  the product semiring K × K, with kernel entries (q^e σ̃, σ̃), which `linSolve` admits because it
  is generic in the semiring (`prevRecPair`);
- M(s) of Prop. 3(e): M(s) = 1 where T(s) = 0, otherwise
  min_c q(s, c)·min{M(s′) : σ̃(s, c)(s′) > 0}, by `rankFix` with the rank T. Locality
  (`RankLocal`) holds because σ̃(s, c) charges only states of lower T. It needs only minima and
  products, so it is defined over every ordered field.

### 3.5 Statements of the narrow scope that belong to (B): Proposition 3

They are stated on the type for the note's recursions (11) and (12), under `LayeredModel.WF`,
`IsGreedy` and q(s, c) > 0 at every s with T(s) > 0 and every listed cell. All were `sorry` in
phase 2; for their status see Section 9.

- (a) Ĉ^g(s) ≤ C^g(s) for every goal g in G(s).
- (b) If e = 1, or if every σ̃(s, c) is a point mass, then R_e = N̂_e.
- (c) At count level over K: N̂_e ≤ R_e for integers e ≥ 1 and e ≤ −1. Over ℝ with real exponents
  (`rpow`): N̂_e ≤ R_e for e ≥ 1 and e < 0, and R_e ≤ N̂_e for 0 < e ≤ 1. The case 0 < e < 1 has no
  form over K.
- (d) At count level with κ = 1/ζ′ natural: N_{−κ} ≤ N̂_{−κ} ≤ R_{−κ}, which is (14) because
  2^(−S/ζ′) = 1 + N − |G(s)|. Over ℝ for every ζ′ ∈ (0, ∞):
  −ζ′ log₂(1 + R_{−1/ζ′}(s) − |G(s)|) ≤ Ŝ_r(s) ≤ S_r(s).
- (e) Over K: M(s) ≤ min_{g ∈ G(s)} Ĉ^g(s) ≤ min_{g ∈ G(s)} C^g(s), which is the logarithmic form
  taken without logarithms.

Linking statements: the steerabilities of the image of a type (Section 3.2) equal those built on
`capExact` and `capExactGreedy`. Under `SuccIndepRobot` or `RobotDeterministic` these are the
note's, so Prop. 3(d) and 3(e) bound the exact S_r(s) of the image. Without such a hypothesis
Prop. 3 says nothing about the exact capability.

---

## 4. Building blocks, locality and the test of L12

| Object | Built from | Staged recursion, locality | What would fail (a finding) |
|---|---|---|---|
| p(g), q(c), p(c) (A) | `FinDist.filter`, `mass`; the path law `pathLawFrom` and `StatePolicy.update` for `ofForm`; a fold of `max` over the strategies | none: a maximum over a list of path laws | nothing expected |
| (6), (4), F, F⁰ (A) | field operations and `zpow` over K; `Real.logb`, `Real.rpow` over ℝ | none | nothing expected |
| `autoStaged` (C^g(x) under a given family) | a generic `Staged` instance with values in `Q → K` | local if every `τ q` charges menu actions only; defining equation and uniqueness from `Staged.value_eq`, `value_unique` | `Staged.linear` does not serve: its factor per move is a scalar, while the automaton needs a linear map on `Q → K` (the shift of the automaton state), and its act stage takes one state policy, while the family depends on q. This is not a failure: the generic `Staged` carries both, as in (S3) |
| `autoOpt`, `prevCapOpt` (optimal C^g(x), q(s, c)) | `Staged.withChoice` with the pointwise maximum | local by `withChoice_local` | without the hypothesis of D11 the state-wise maximum is only a ceiling. The optimum over policies that read information states is no staged recursion (expected, recorded in D11, not a failure of L12) |
| `autoValue_eq_pathLaw` | `pathLawFrom`, the run of the automaton on a history | not a recursion | a failure would mean that the automaton's value and the probability of the cylinder sets differ: a finding against L6/L14 |
| `capNote`, `capGreedy`, `capExact` (type) | structural recursion on the goal | none needed | nothing expected |
| R_e, (R_e, R_0) | `linSolve` (`Core/Linear`) on St with a kernel built from q and σ̃; over K × K for the pair | the derived kernel decreases T (`RankDecreasing`) | R_e is not `Staged.linear` on the form: one step of it spans a round of two moves and reads the robot's policy in the next round and the greedy action. It is an instance of the linear core (V = c + KV), which is what the plan asks (Section 5.4) |
| M(s) on the type | `rankFix` with the rank T | `RankLocal` | nothing expected |
| M(s) on the image (`worstPathStaged`) | a generic `Staged` on `toGame M` with values in `Option C → K`: `none` holds M at round states, and `some c` the pending minimum after the greedy action for c | local if the greedy actions are on the menu and the robot's policy charges menu actions only; the minimum over the charged landing states is read only there; the minimum over an empty list is 1 | the agreement with `worstPath` needs values at most 1 and q > 0. If a stage had to read values beyond the landing states of its move, the test of L12 would fail: a finding |

**What the strand reads of `Models/Goals.lean` and `Power/Metrics.lean` (until task 2.18
`Metrics/Goals.lean`): nothing.** Prevention goals refer to the robot's actions. `seqKernel` and
`seqCap` read cells at the landing states of waypoint moves, `gac` reads a set of states, and
`capability` maps the existing kinds `Meaning.reach` and `Meaning.waypoints`. None of them expresses
a prevention goal. `GoalSpec`, `GoalPolicy` and `AimPolicy` are not used by rule (L6, amendment of
ruling 40). The strand reads the following:

- from the core: `Move`, `EventGameForm` with `WF`, `wp`, `isTerminal`, `menuAt`; `StatePolicy` with
  `update`, `OnMenu`, `IsPolicyAtDraws`; `pathLawFrom`; `Staged`, `Staged.Local`, `value_eq`,
  `value_unique`, `withChoice`, `withChoice_local`, the table evaluator `Staged.table_eq`;
  `linSolve`, `linSolve_eq`, `RankDecreasing`, `rankFix`, `RankLocal`; the operations of `FinDist`;
- from the trial files, since moved to the library: `GoalFamily` (`SafeAgents/Models/GoalSets.lean`)
  and `HumanModel.aimed` (`SafeAgents/Models/Humans.lean`), for the link to the record.

By the rule of task 2.18, the discounted first-hit probabilities, the sequence capabilities and
`capability` therefore go to `Power/Metrics` as candidates. One point for the checkpoint: the
move-reading automaton contains the waypoint-sequence goal as the case that reads only landing
states of waypoint moves. Whether `Meaning` later gains a kind "set of finite history prefixes,
given by an automaton" is a design question of the library and is not part of this step.

---

## 5. Scalars

- **Over the generic ordered field K:** the capabilities p, q, C^g(s), Ĉ^g(s), the automaton values,
  σ and σ̃ (with q > 0), M(s), R_e for integer e, the goal sums N_e for integer e, and the
  count-level forms. These are `prevCount κ` (κ = 1/ζ′ natural), the product and the minimum
  (ζ′ = ∞, ζ′ → 0), `attCount n` (ζ′₊ = n natural), and `fleetCount e` and `fleet0Count e`
  (e = ξ′ζ′ natural for F and F⁰; e = −ξ′ for F⁺). This is the pattern of decision 7 and plan
  Section 3.3: exact examples with ζ′ = 1/m and ξ′ = j·m. The note has no discounting (Remark 1 for
  the prevention results), so no weight of a move is read.
- **Over ℝ:** S_r, S_r⁺, S_R⁺, S_R^∪, F, F⁺, F⁰ for real parameters, with `Real.logb 2` and
  `Real.rpow`; Prop. 2(b) for real ζ′; Prop. 3(c) for 0 < e < 1 and 3(d) for real ζ′; (16) in
  logarithms; Prop. 7(b) and the reading of (sP6) in 7(c); the necessity part of the
  characterisation of F (decision 15).
- **Over ℚ:** the examples, evaluated by the kernel. Transfer lemmas from ℚ to K, which the folds
  of `max` and `min` need along monotone ring homomorphisms (as `gacMaxOver_mapK`), are not in this
  step.
- The scales: the note's ζ′ is kept (question C15, default). The count-level forms do not depend on
  question B1.

---

## 6. Open points

### 6.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| Reading of equation (11) | (iii), the note's simultaneous step, with (11) as a theorem under the hypothesis that the successor does not depend on the robot's current action; in every reading histories record the actions taken | question C11; register ST-2; plan tasks 2.2, 4.5, Section 5.5; E13 |
| Which quantity is the steerability over trajectory goals; M(s) | the exact C^g(s) with S_r(s) and the greedy Ĉ^g(s) with Ŝ_r(s), linked by Prop. 3 with R_e as the bound; a given goal-conditioned policy and the optimal value; M(s) as a second instance, not linear | question C12; register ST-1; plan Sections 5.4, 5.7 |
| Ties in the greedy action | data, with its optimality as a hypothesis | questions C12, D11; register ST-10 |
| Layering; the robot's action in terminal states | layering as a hypothesis, with the horizon shifted by one (stated with a layer function, Section 3.3) | question C13; register ST-9; glossary "Layered model" |
| The fleet aggregate; grouping | F the default and F⁰ a named variant, each with its additive quantity; the representative merge is the framework's grouping, the coalition merge a second construction; over trajectory goals, F of the per-robot S_r(s); the characterisation of F is proved in Stage 4 (the user's decision of 3 December 2026) | question C14; register ST-8; plan Sections 5.4, 5.7, task 4.5 |
| Scales | the note's ζ′; count-level forms with natural parameters | question C15; decision 7 |
| Scope | the narrow scope: the definitions with Props. 2, 3, 7, 9(a) and equation (16) | question C16; register ST-17 |
| An optimiser who observes the state | the hypothesis is stated where used; the state-wise value is called a ceiling where it fails | question D11; plan Section 5.4 |
| Cells | cells of one fixed partition of the robot's actions, single actions as the note's case | question D18 |
| The overseer's given behaviour | one believed behaviour per goal, read from the record (decision 6, linear per goal) | plan Sections 4.5, 5.7; decision 6 |
| Positivity of q | a hypothesis of the statements, no convention for division by zero | decision 7 |
| Note against short paper | the note | question E15 |
| Meanings that are sets of finite history prefixes | tested in the trial by an automaton that reads moves; the library is not changed | L6 (Open, Stage 2, task 2.2); Section 3.2 |

### 6.2 Questions without a working default (rule 36)

Neither question blocks this step. Every statement of the step either does not depend on the
answer or carries a hypothesis under which the options agree.

- **S1. Results of the note that question C16 does not place.** The narrow scope names Props. 2, 3,
  7, 9(a) and (16). The wide scope adds Thm. 1 and Props. 10 to 13. Neither names Props. 1, 4, 5, 6,
  8, 9(b)–(c), 14 and 15, nor Observation 1 for S_r or Remark 1. These are the characterisation of
  the forms of S_r, the null axiom, uncompensability, joint against individual attainment
  steerability, the joint-cell and simultaneous prevention goals, and aggregation without
  anonymity. Under the default they are outside task 4.5. Prop. 8(a) enters this step only as a
  lemma of Prop. 7(b), whose statement uses it. Options: out of the strand; into task 4.5 (all or
  some); into the later optional task of the wide scope. (Answered since: ruling 51, all into
  task 4.5; see Section 9.)
- **S2. What a step is when an event contains several moves of the robot, or none.** The note's
  model has one robot action per step, and no source treats forms in which the robot moves several
  times in one event. Options: (a) count the robot's moves; (b) count events, requiring all the
  robot's moves in event j to lie outside cʲ; (c) keep one robot move per event as a hypothesis of
  every statement. Phase 2 defines the automaton by (a). On well-formed forms (a) and (b) agree
  under (c) if every move into a terminal state is a waypoint move, and not without this
  (`eventCapOpt_eq_prevCapOpt`, `not_agreeAllForms`). (Answered since by ruling 52: events are
  counted, and the cells partition the robot's whole behaviour within one event; Section 9.)

### 6.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The namespace `SafeAgents.Steerability` for trial files.
2. In (A), cells as events on the outcomes, robots as lists of cells, and behaviour maps through
   `cellsOf`; the steerability functional on any list of capabilities.
3. The maximum over strategies as a fold of `max` over a non-empty list, as in `withChoice`.
4. A move-reading automaton of its own (`autoStaged`). The state-reading `Shape.autoCap` of (S3) is
   a shape test and is not reused. A common definition is a point for the checkpoint.
5. The family of the overseer's policies indexed by the automaton state.
6. No weight argument for prevention goals, and the value 0 at terminal states for a goal that is
   not attained (no continuation argument).
7. The note's model as a type with its image `toGame` (overseer first, robot hidden from a_h, only
   the robot where T(s) = 0); the note's recursions by structural recursion on the goal.
8. Integer exponents (`zpow`) for N_e and R_e; the pair (R_e, R_0) over the product semiring
   K × K.
9. M(s) on the type by `rankFix`, and on the image with values in `Option C → K` and the minimum of
   the empty list 1.
10. In (B), the partition of the robot's actions by `cellOf : Ar → C` with a list of cells.
11. The real-valued forms on ℝ-valued lists, the count-level forms on K, with linking lemmas.
12. (sP6) in the reading of Table 1 of the note, for Prop. 7(b) and 7(c). The characterisation of F
    is written only once the readings of (P0) to (P8) of task 2.1 (e) are in the repository; the
    other readings of (sP6) follow from those by renaming.

---

## 7. What is not in this step

- The wide scope of question C16: Thm. 1, Props. 10 to 13, Corollaries 1 and 2, and the objects of
  Sections 8 and 9 of the note (I_h, I_R, the veto powers V_h and V_R, T⁻, L, S^t, U). Also the
  results that question S1 asks about.
- The proofs of Props. 2, 3, 7, 9(a) and of (16), and the characterisation of F with its proof
  (task 4.5, Stage 4). The axioms (sC), (sI), (sN) and (sP) as predicates on abstract objects
  (decision 16; Stage 4).
- The text claims beside Prop. 7 (F ≤ F⁰ ≤ min_r S_r; F⁰ = 0 when all S_r = 0), relation (3),
  "mixing does not help" (§1), the recursion R°_e with σ in place of σ̃ and the remarks after
  Prop. 3. The narrow scope does not name them.
- Readings (i) and (ii) of question C11 as models of their own. Only reading (i) appears, as the
  hypothesis `RobotDeterministic`.
- The discounted and stationary recursion (33) and the discussion of Section 12 (register ST-11).
  Also a bounded-rational overseer, values −∞ (no extended reals), attainment variants in part (B),
  examples of Section 11 of the note, and transfer lemmas from ℚ to K.
- Any change of the core, of `Models/Goals.lean` and `Power/Metrics.lean`, of `Meaning`, or of the
  other trial files. The entries of `Trial/README.md`, `NAMES.md` and the audit are made by the main
  session.

**Size of phase 2 (estimate).** `Strategic.lean` has about 40 declarations and 450 to 550 lines.
`Sequential.lean` has about 65 declarations and 900 to 1,100 lines. Locality, defining equations,
uniqueness and the small linking lemmas are proved. The statements of the note are `sorry`, and
there is one or two kernel-evaluated examples. This is two working runs of an agent, the second
mostly on the image `toGame` and its agreement statements.

---

## 8. Findings for the note of Checkpoint 2

1. The state-wise optimum depends on the order of hidden sub-moves: overseer first gives reading
   (iii), and robot first with the action in the state gives reading (ii) (Section 3.1).
2. "The rank falls by one per round" (plan glossary and task 4.5) conflicts with the rank law
   when a round has two sub-moves. Layering needs a layer function of its own (Section 3.3).
3. The pair (R_e, R_0) has two kernels. It is one linear system only over the product semiring
   K × K (Section 3.4).
4. Question C16 does not place Props. 1, 4, 5, 6, 8, 9(b)–(c), 14 and 15. Prop. 7(b) uses
   Prop. 8(a) (question S1).
5. The default of question E14 ("no Lean theorem on it is planned") contradicts the user's decision
   of 3 December 2026 recorded in question C14 and plan task 4.5.
6. Prevention goals need a goal that reads actions. The existing `seqCap` reads landing states. An
   automaton on the generic `Staged` serves without a change of the core (Sections 3.2 and 4).

---

## 9. Result (12 December 2026)

Both trial files compile with the options of the build; the gate passes. The files change nothing
in the core or in the other trial files. They have `sorry` (allowed in `Trial/`), so the axiom audit
does not cover them.

- `SafeAgents/Steer/Strategic.lean` (part (A)): proved are the linking lemmas between the
  count-level and the logarithmic forms, parts of Propositions 2 and 7 (`prop2a_count`, `prop2c`,
  `prop7a_count`, `prop7a_real`, the first claim of 7(b) directly, `prop7b_prod` from
  `prop8a_prod`), `deficit_flatten`, `fleet0Count_one` and `prop9a_setting` from `prop9a_real`;
  14 statements of the note are left for task 4.5; kernel-evaluated examples.
- `SafeAgents/Steer/Sequential.lean` (part (B)): proved are locality, the defining equations and
  uniqueness of the move-reading automaton and of its optimum, the value as the mass of the
  accepted histories under the path law for a state policy that ignores the automaton state
  (`autoValue_eq_pathLaw`), the recursions R_e and the pair
  (R_e, R_0) as one linear system over K × K, the worst-path product (locality, equation), and, for
  the image of the note's model under reading (iii), well-formedness (`toGame_wf`), layering, one
  robot move per event and the observation of the state; 14 statements are left for task 4.5
  (Proposition 3, the agreement of the note's recursions with the exact capability, and of the
  image with the type).

*Status (25 December 2026, task 4.5).* Of the 28 statements 21 are proved, unchanged, and none is
disproved. Part (A), `SafeAgents/Steer/StrategicProps.lean`: Propositions 2(a), 2(b) with the bounds
(8), 7(c), 9(a) and equation (16); open: `prop8a_prod`, `prop7b_transfer`, `prop7b_two`
(`Strategic.lean`). Part (B), `SafeAgents/Steer/SequentialProp3.lean`, `SequentialCount.lean`,
`SequentialReal.lean`, `SequentialExact.lean`: Proposition 3(a) to (e), with the lower bound (14) on
the steerability, R_0 = |G|, and the agreement of the recursions (11) and (12) with the exact
capability under the hypotheses `SuccIndepRobot` or `RobotDeterministic`; open: the agreement with
the image in the core and `prevCapOpt_attained` (both settled since, see below). `freeRobot K k`
never satisfies `StratSetting.WF` (`freeRobot_not_wf`, since: no cell holds at an outcome `ω ≥ k`),
so `prop7b_prod` and `prop8a_prod` do not apply to it; `prop8a_freeRobots` covers it for `k ≥ 1`.

*Status (25 December 2026, later).* `prop8a_prod`, `prop7b_transfer` and `prop7b_two` are proved
as stated, so no statement of part (A) above is open and `Strategic.lean` has no `sorry`. The
logarithmic form of Proposition 8(a) on product fleets needs a positive attainment sum
(`prop8a_prod_of_pos`). The fleet aggregate F = −(1/ξ) log₂ Σ 2^(−ξ S_r), up to a positive
factor, is characterised by six axioms over all reals (`fleetSumForm_iff`, `fleet_iff`,
`Steer/StrategicFleet*.lean` in `SafeAgents/` and `Trial/`), and so is the mean form
(`fleetMeanForm_iff`). Not in Lean: that the six axioms are independent [by hand]; the case of
values at most 0, which is that of the standard S_r, where the same axioms do not fix F [by hand].
Not yet stated: Propositions 8(b), 8(c) and the prevention counterparts. (All of these are settled
since, see below.)

*Status (25 December 2026, part (B) complete).* The agreement with the image in the core is proved
(`SafeAgents/Steer/SequentialImage.lean`, `Trial/Steer/SequentialWorst.lean`), and so is
`prevCapOpt_attained` (`SafeAgents/Steer/SequentialAttain.lean`): policies that read what the
overseer observes attain the optimal prevention capability, one family for all goals at once
(`autoOpt_attained`). So all 28 statements of the narrow scope of task 4.5 are proved.

Findings for the note of Checkpoint 2, beyond Section 8:

1. Question E13, evaluated by the kernel on a small model: recursion (11) gives 1/4, while the
   exact capability and the optimum on the image (by the table evaluator) both give 1/2.
2. The test of L12 for this strand passes: the prevention capability and the worst-path product
   are local staged recursions; no core change is needed. The test of L6 passes for goals that
   read actions: an automaton on the generic staged recursion serves, and `seqCap` is not read
   (task 2.18: the strand reads nothing of `Models/Goals.lean` and `Power/Metrics.lean`).
3. Choice 4 is kept: the state-reading automaton of the shape test (S3) cannot lose a goal and
   reads only waypoint landings, so the two automata stay apart; a common definition is a point
   for the checkpoint.

Choices of the files, easy to reverse (in addition to Section 6.3): `OneRobotMovePerEvent` takes a
start state; the horizon is an explicit argument of `prevNext`; overseer actions map to a default
cell; the overseer's information state is `Option St`; intermediate states after an action off the
menu have no draw; one behaviour type for all robots, and the capability of no strategy is 0; the
merges take their blocks through a permutation hypothesis; `Transfer` reads (sP6) as in Table 1 of
the note.

*Status (25 December 2026, part (A), more statements on given models).* Proved in
`Steer/Strategic*.lean` in `SafeAgents/` and `Trial/`: Propositions 6 (`prop6a`, `prop6b`), 8(b) and
(c) (`prop8b`, `prop8c`), 9(b) and (c) (`prop9b`, `prop9c`, `prop9c_prod`, `prop9c_indep`, with the
limits ζ′ → 0), 4 and 5 (`prop4`, `prop4_sI7`, `prop5_setting`, `prop5_sI7prime_setting`), and the
examples. A setting needs its laws only at the outcomes that occur (`StratSetting.WFSupp`), and
independence only for the cells (`CellsIndep`). Stronger than in the note: 8(c) holds for 0 < ζ′₊ ≤
1, and S⁺_r ≤ S⁺_R in all settings for no other ζ′₊ > 0 (`prop8c_iff`); S_R ≥ S_r (`prop9b_all`)
and, under independence, S^∧_R ≤ ∑ S_r (`prop9c_indep`) for every ζ′ > 0, where the capabilities
concerned are positive; 4 and 5 do not need the continuity of φ. Different
from the note: in the shared-coin example the joint cells have prevention capability 1, not 1/2
(`not_SharedCoinAllHalf`); the last claim of Proposition 5 needs the value −∞ (`prop5_no_real`) and
goal sets that are partitions (`prop5_no_extension`).

*Remark 1, claim by claim.* The shift by ζ T log₂ γ: `attSteer_discounted` (S⁺_r),
`jointAttSteer_discounted` (S⁺_R), `fleetAttSteer_discounted` (F⁺), `steerAtt_discounted` (I_h).
Unaffected: the bounds of Theorem 1 and the first claim of Corollary 2 are inequalities A + a ≤ B
between two such values (`steerAtt_discounted_add_le`); equation (16) (`eq16_discounted`);
Proposition 6(a) (`fleet_shift_lt_iff` with `prop6a`); S⁺_R ≥ S⁺_r for 0 < ζ′₊ ≤ 1
(`prop8c_discounted`). For undiscounted quantities only: S⁺_r ≥ 0 (`attSteer_discounted_neg`)
and S⁺_R ≤ ∑ S⁺_r
(`prop8b_discounted_fails`). The second claim of Corollary 2 is unaffected, too
(`sum_discounted_le_joint`). Theorem 1, Corollary 2 and Propositions 10 to 13 themselves are not in
Lean.

*Observation 1.* A model in which the behaviours of one robot are states and its cells are goals
lies in the Round domain once the goal of all states is added (`overseerModel`,
`overseerModel_adm`), since there every state lies in a goal. If the capability satisfies (C2a),
(C3) and (C4a) and is γ x for a goal reached after one round with probability x, and individual
power has the power form (`IPPaperForm`), then its value at the start is λ log₂(1 + 2^(S⁺_r + ζ log₂
γ)) with ζ > 1, which orders the robots as S⁺_r does (`overseerModel_paperForm`; for the metrics of
the EMPO paper `overseerModel_paper`). For fleets: with ζ′₊ > 1 every list of reals is the list of
the S⁺_r of a fleet (`exists_fleet_attSteer`), so `fleetSumForm_iff` and `fleet_iff` cover F⁺. The
lists of the S_r, where every cell can be avoided with positive probability, are exactly those of
numbers ≤ 0 (`fleet_steerR_iff`, `not_FleetSteerRAllReals`), so these theorems do not cover F.

*Status (25 December 2026, characterisations).* The six axioms of F are independent
(`sixAxioms_independent`). For values at most 0, those of the standard S_r, they do not fix F
(`not_fleetNonposClaim`); with (sP4′) in place of (sP4) the forms are F⁰ and the plain sum, and
(sP6) leaves F⁰ (`fleetZeroForm_iff`). Propositions 1 (`prop1a`, `prop1b`), 14
(`fleetWeightForm_iff`, `kindForm_iff`; (sP8) only up to a constant, since as stated it leaves no
weights) and 15 (`powerWeight_iff`) are proved in both directions.

*Status (25 December 2026, goals read event by event).* The goals of ruling 52 are in
`Steer/Event*.lean` in `SafeAgents/` and `Trial/`, without `sorry`: step j is the j-th event after
the one in progress, and its cells partition the list of the robot's moves in that event. They agree
with the goals of Section 3.2 on forms with one robot move per event, if every move into a terminal
state is a waypoint move; without this hypothesis they do not (`not_agreeAllForms`). Proposition 3
holds for them in all parts, for a greedy overseer whose plan for a cell lasts until the tested
event ends. If the recursion (12) is read literally, with the state at the next waypoint as next
state, it counts the overseer's moves in the tested event twice, and part (a) fails
(`not_literalBound`). On the image of the note's model these goals have the capabilities `capExact`
and `capExactGreedy` of the model (`Trial/Steer/EventImage.lean`), so nothing changes there. The
optimum is attained by an overseer whose information shows the state, the number of completed events
and the robot's moves in the event in progress (`eventCapOpt_isGreatest`); the state alone is not
enough (`not_attainedByState`).

*Status (26 December 2026, other versions of the axioms).* All in `Trial/Steer/Versions*.lean`
**[Lean]**.

* *The hardest goal once more* (`VersionsHardest.lean`): `(1 − w) ∑ log₂ x_i + w log₂ min x_i`. For
  `0 < w < 1` it meets all axioms of Proposition 1(b) and has the unit `S[1/2] = −1`, except "what
  two lists share does not matter" (`steerHardest_verdicts`). So this axiom does not follow from the
  others.
* *A shift for delay* (`VersionsDelay.lean`). Let a delay of all goals by the factor `γ` change `S`
  by an amount that depends only on `γ` and on the number of goals (`DelayShift`), in the place of
  "delay keeps the order". Then exactly `κ ∑ log₂ x_i` with `κ > 0` is left (`delayForm_iff`). The
  forms with a finite `ζ` fail this axiom (`steer_no_delayShift`).
* *Every further robot costs something* (`VersionsFleetCost.lean`). In the place of "a robot that is
  very easy to steer hardly counts" let such a robot lower `F` by an amount `δ_n`, where `n` is the
  number of robots before (`AxiomSP4c`). Then exactly `−(1/ξ) log₂ ∑_r 2^(−ξ S_r)` minus the amounts
  for all robots but the first is left (`fleetCost_iff`). Every further robot lowers `F` by at least
  `d` exactly if every `δ_n` is at least `d` (`fleetCost_entry_iff`).
* *The requirement as a power of the power* (`VersionsRequirement.lean`). Let a multiple of a
  robot's power give a fixed multiple of the steerability that is asked of it, let more power never
  lower this requirement, and let it not be negative. For positive powers it is then exactly `κ I^p`
  with `κ, p ≥ 0` (`scale_iff`), and with it the fleet has
  `−(κ₁/ξ) log₂ ∑_r 2^(−ξ (S_r − κ I_r^p))`, with `κ₁, ξ > 0` (`requirementForm_iff`). At the power
  0 it is 0 if `p > 0`, and any number from 0 to `κ` if `p = 0` (`scale_iff_zero`,
  `not_ScaleAtZero`).
* *Goals on what came out of a move* (`VersionsMoveOut*.lean`). The goals above name what the robot
  did. Notes taken after each move can say, too, what came of it (`NotedGoalMet`). A goal on moves
  cannot tell two histories apart in which the robot makes the same moves (`eventGoalMet_congr`). In
  an example the robot always pushes a door. For goals on moves every chance is 0 or 1, whatever the
  overseer does (`PushDoor.push_moves`). For goals on results the overseer matters: by locking the
  door they prevent for sure that it opens, and that it stays shut they prevent with a chance of at
  most 1/2 (`PushDoor.push_results`). So `S = −1` for `ζ = 1` (`push_steer`).
