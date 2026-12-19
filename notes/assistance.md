# Assistance games: specification of plan task 2.4 (draft, 18 December 2026)

*19 December 2026: the paths of declarations moved by task 2.18 were updated; no statement changed.
`SafeAgents/Metrics/Goals.lean` was split into `SafeAgents/Models/Goals.lean` (`Meaning`,
`GoalSpec`, `GoalPolicy`, `AimPolicy`) and `SafeAgents/Power/Metrics.lean` (`hit`, `gac` and the
other first metrics, with their lemmas); where this document names the old file in describing what a
step did or read, it describes the state at that time.*

Written before the trial file of the task (plan rule 35). The frame is the plan: task 2.4 of Stage
2 with the Done paragraphs of tasks 2.5, 2.6 and 2.10; Section 5.7, the items "Assistance games"
and "World-model updating (the AI player's view)"; Section 5.4 (values as expected discounted
sums; L5); Section 5.5 (goals; utility functions); design principles 4, 8 and 9 (Section 5.1); the
glossary entries "Principal", "Belief", "Filter", "Goal-conditioned policy", "Actual goal";
decisions 4, 6 and 10 with their amendments; L6, L9, L12 and L14 with their results; Stage 5
(tasks 5.1 to 5.6). `DECISIONS.md`, rulings 21 to 27 and 46; questions C18 to C20, C34, C35, B9,
D10 and D11; `notes/model-design.md`, Sections 2.6, 5.1, 7.3 and 11.1; `notes/mind.md`, all of it.
The code read: `Trial/Models/Goals.lean`, `Trial/Models/Humans.lean`, `Trial/Mind/*.lean`,
`SafeAgents/Core/Fin.lean` (`Staged`, `linValue`, `closeWith`, `ReadsInfo`),
`SafeAgents/Metrics/Goals.lean` (`gac`, `gacBelow`). This note is phase 1. It contains no Lean
file. Phase 2 writes the trial files after the main session has reviewed this note. Items marked
**[checked]** were elaborated in a scratch file outside the repository against the current code.

**What the task tests.** Can the existing types carry an assistance game without a change of the
core or of a trial file: the principal's utility as a goal of the utility kind in the common
`GoalFamily`, without a volume, with the principal's own discounting inside the goal (ruling 21);
the actual utility label as an optional state component (decision 6); the AI player's belief
about it as the conditional probability given its information (decision 4 with its amendment);
and the value as an expected discounted sum (Section 5.4)?

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen. The
assistance value is a metric and the assisting policy that maximises it is a candidate decision
rule: the note states what holds of them (linearity, locality, independence of the AI player's
own policy, the ceiling of the state-wise optimum), never that either is preferred.

Contents: 1. The step and its files. 2. Relation to existing declarations. 3. The tests.
4. Scalars. 5. Open points. 6. What is not in this step. 7. Findings for the note of
Checkpoint 2.

Notation. h is the principal, a believed player; r is the AI player, the modeller's own mover
(ruling 17). Γ is the type of utility labels. `actual : X → Γ` is the actual utility label, a
function on the states. σ is a full state policy. A *record* is r's list of (label, action) pairs
(`Record S` of `Trial/Mind/Belief.lean`).

---

## 1. The step and its files

Two trial files, in the folder of tasks 2.5, 2.6 and 2.10, because the step builds directly on
the belief of task 2.5:

- `Trial/Mind/Assist.lean`: everything below marked def or P. It imports `Trial/Mind/Belief.lean`
  and `Trial/Models/Humans.lean` (the two import together without a clash: **[checked]**). It has
  no `sorry` and can enter the audit.
- `Trial/Mind/AssistOpen.lean`: the two theorems that rest on the statements of task 5.2
  (`bayesFilter_isPosterior`, `belief_eq_bayesFilter` of `Trial/Mind/Open.lean`), which it
  imports. Nothing imports it, as for `Open.lean`.

Alternative paths, not taken: `Trial/CIRL/` after the library `CIRL` of plan Section 7.3. The
trial is small and its substance is the belief of task 2.5; the move to `CIRL/` is the main
session's when Stage 5 sets up that library.

Namespace `SafeAgents`, with constructions on a form under `SafeAgents.EventGameForm` and the
example under a namespace `Mind.Assist` (phase 2: `SafeAgents.Mind.TeaCoffee`). The names are
proposals, fixed in phase 2 and entered in `NAMES.md` by the main session.

**When a test passes** (as in `notes/mind.md`, Section 1). A test passes if its statements can be
written and proved against the core and the trial files as they are. It fails if a statement
cannot be written, or not proved, without such a change; the failure is a finding, with the
change it would need.

### 1.1 Declarations of `Trial/Mind/Assist.lean`

Marks: def (a definition); P (proved in phase 2); S (a statement that may stay `sorry`, in the
open file). K is a semiring where nothing more is needed (Section 4).

| Proposed name | Type, in words | Mark | Plan |
|---|---|---|---|
| `UtilityMeaning S X K` | the kind of meaning of a utility goal: a structure with `reward : Move S X → K` (what the move adds to the utility), `factor : Move S X → K` (with which the value of the landing state passes on; 0 ends the accumulation) and `weight : Move S X → K` (the principal's own discount weight of the move) **[checked]** | def | ruling 21; Section 5.4; `model-design.md` 5.1, 11.1 item 2 |
| `GoalFamily.utility goals u` | listed utility goals as a `GoalFamily Γ Γ (UtilityMeaning S X K)`: carrier the list, meaning `u`, aims `[g]`; no volume **[checked]** | def | ruling 21; L6 |
| `utility_record_wf` | a record `HumanModel S (GoalFamily Γ Γ (UtilityMeaning S X K)) Γ X K` has its laws `H.WF G id`, which read no volume (an `example`, as in `Humans.lean`) **[checked]** | def | ruling 8 |
| `utilValue G σ u cont` | the value of one utility goal: `G.linValue u.weight σ u.reward u.factor cont`, the expected discounted sum with the goal's own weights **[checked]** | def | Section 5.4 |
| `utilStaged`, `utilStaged_local`, `utilValue_eq_staged` | the computing form `Staged.linear G σ (w • reward) (w * factor) cont`; local given `σ.OnMenu G`; equal to `utilValue` for commutative scalars (`Staged.linear_value`) | def; P; P | L12; L15 |
| `utilOfReach G g w`, `utilValue_ofReach` | a reach goal as a utility goal (reward the hit indicator, factor 0 after a hit, weight `w`); its value is `gacBelow` by `rfl` **[checked]** | def; P | decision 6 |
| `gac_eq_utilValue` | at a state outside the goal, `gac` is the value of `utilOfReach` **[checked]** | P | decision 6; Section 7, item 2 |
| `actualMeaning U actual` | the per-move data of the actual utility: each field of `U (actual m.dst)` read at the move **[checked]** | def | decision 6 |
| `assistValue G σ U actual cont` | `utilValue G σ (actualMeaning U actual) cont`: the expected discounted sum of the principal's actual utility, with its own discounting **[checked]** | def | Section 5.7 |
| `assistStaged`, `assistStaged_local` | its computing form, local **[checked]** | def; P | L12 |
| `DrawsPrior G x₀ actual prior` | the law of `actual` at the landing of the move from `x₀` is `prior`: `Meas.map actual (G.step σ x₀).toFinsupp = prior.toFinsupp`, with the draw at `x₀` a chance move (`DrawsHypothesis` of `Belief.lean`) | def | decision 4; ruling 21 |
| `Assistance S X K Γ` | the data of an assistance game: principal `h`, AI player `r`, the utility family, the prior `FinDist K Γ`; `Assistance.WF`: the prior is a probability with support in the carrier | def | ruling 21 ("belongs to `CIRL`") |
| `assistValue_eq_util` | after the draw (rank below that of `x₀`, `DrawsHypothesis G x₀ actual`), `assistValue … x = utilValue G σ (U (actual x)) cont x` | P | Section 5.7 |
| `assistValue_start` | at `x₀`: the defining equation of `linValue`, which under `DrawsPrior` is the prior mixture of the values of the single utility goals at the landing states | P | design principle 4 |
| `actualPolicy G H π h actual` | the closed policy in which the believed players follow `H.cond h (actual y)` and the others follow π: the principal acts on its actual utility **[checked]** | def | decision 6 |
| `SeenByBelieved G H actual`, `actualPolicy_readsInfo` | the believed players' tuple of information states determines `actual`; then `actualPolicy` reads their information (`StatePolicy.ReadsInfo`), so it is the lift of a joint policy | def; P | L11 |
| `utilBelief G σ r x₀ actual rec l` | `G.credence σ r x₀ actual rec l`: r's belief about the utility after its record, the image of the filter **[checked]** | def | decision 4; design principle 4 |
| `utilBelief_update` | r's own policy is not read: `utilBelief` under `σ.update r σ'` is `utilBelief` under σ, from `bayesFilter_update`, no hypothesis of recall **[checked]** | P | C19 |
| `IsPosterior.map` | the product-form posterior is kept under the image of a map: `IsPosterior J β → IsPosterior (Meas.map f J) (Meas.map f β)` (over a semiring) **[checked: statement]** | P | C34 |
| `beliefQ G σ … β e a` | r's action value at a belief: `Meas.expect β fun y => Q y a`, with `Q` the land stage of `assistStaged` at a pre-event state | def | ruling 23; Section 2, item 3 |
| `assistProc tie` | the procedure that puts the weight of the tie rule `tie` on the actions of largest `beliefQ` at the filter of r's record | def | D10 |
| example | Section 1.3 | P (kernel) | task 5.3 (preview) |

### 1.2 Declarations of `Trial/Mind/AssistOpen.lean`

| Proposed name | Type, in words | Mark | Rests on |
|---|---|---|---|
| `utilBelief_isPosterior` | under the hypotheses of `bayesFilter_isPosterior` (`G.WF`, σ legal at the draws, σ agrees with a profile at r's moves): `IsPosterior (Meas.map actual (G.recordJoint r σ x₀ rec l)) (utilBelief …)`, the belief is the conditional probability of the utility given the record and the label | proved from S | `bayesFilter_isPosterior` (task 5.2), `IsPosterior.map` |
| `utilBelief_eq_atLabel` | under `G.PerfectRecall x₀ r` as well: the belief at r's label (the image of `labelJoint`) is the belief of the record that reaches it, so it is a function of r's information state alone | proved from S | `belief_eq_bayesFilter` (task 5.2) |

No new statement with `sorry` is needed: both are proved from the two statements of task 5.2 that
`Open.lean` already holds.

### 1.3 The worked example (over ℚ, by the kernel): tea or coffee

- **Movers and moves.** Chance draws the principal's utility, tea or coffee, with the prior 1/2
  each (`DrawsPrior`). The principal h, who sees its utility, says "tea" or "coffee"; its
  believed behaviour (`cond h g`) says the right word with probability 3/4. r sees the word and
  brings tea, brings coffee, or asks. After asking, h answers truthfully (a forced move), and r
  brings what it is told.
- **Utilities.** Each utility rewards the right drink with 1 at r's bringing move. The principal's
  own weight is γ_g on every move but the draw, with γ_tea = 9/10 and γ_coffee = 1/2: the
  tea-lover is patient, the coffee-lover is not. Asking costs two moves, so the right drink after
  asking is worth γ_g⁴ and without asking γ_g².
- **What the kernel evaluates.**
  1. `wfB` of the form, the laws of the record (`H.WF G id`), `Assistance.WF`.
  2. The belief after the word: `utilBelief` gives 3/4 to the utility the word names (by
     `bayesFilter_apply`, as `grid_eq_filter_here` of `Code.lean` does, so that only the
     semiring forms and ℚ's own division are evaluated). The product identity of
     `utilBelief_isPosterior` at every state, read off `recordJoint_apply` (an instance, not a
     proof).
  3. The assistance values at the start of r's nine pure policies (one action for each word)
     by `Staged.value` of `assistStaged`. The best is "bring tea after 'tea', ask after
     'coffee'", worth 1023/2500.
  4. `assistProc` at the filter. After "coffee" the belief is 3/4 coffee, and the action values
     from r's move on are 9/40 (tea), 3/8 (coffee) and 69/250 (ask); after "tea" they are 27/40,
     1/8 and 289/500. So the procedure follows the word, which is worth 159/400 < 1023/2500 at
     the start. The two differ because the value at the start weights each utility also by
     the principal's own weight of the moves already made (the word: 9/10 or 1/2). The filter
     weighted by these weights (after "coffee": 3/8 tea, 5/8 coffee) gives back "ask". This is
     question A2 (Section 5.2) and finding 6.
  5. The same model with one weight 9/10 for both utilities: the best policy is "always ask",
     worth 6561/10000, and here the procedure of item 4 agrees with it. So the principal's own
     discounting, which sits in each utility goal (ruling 21), changes the assisting policy.
  6. The state-wise optimum over r's actions (`withChoice` with `max`) is 53/100 > 1023/2500: it
     reads the hidden utility, so it is a ceiling (question D11).

All numbers above were computed by hand for this note; phase 2 confirms them by the kernel.

---

## 2. Relation to existing declarations

**Reused unchanged.**

- `GoalFamily` (`Trial/Models/Goals.lean`): the utility goals are a goal family whose kind of
  meaning M is `UtilityMeaning`, as `Goals.lean` and `model-design.md`, Section 5.1, leave to
  this task. `GoalSet` is not used: no volume (ruling 21).
- `HumanModel` with `cond`, `joint`, `WF`, `closeWith` (`Humans.lean`): the believed behaviour
  given a utility is `cond h g`, the record's behaviour given an aim, with the aim of a utility
  goal the goal itself. The named properties (`OthersIgnoreAim`, `UncorrelatedAtDraws`) apply
  unchanged.
- `linValue`, `Staged.linear`, `Staged.linear_local`, `Staged.linear_value`, `withChoice`
  (`Core/Fin.lean`); `gacBelow`, `gac` (`Metrics/Goals.lean`).
- `DrawsHypothesis`, `credence`, `bayesFilter`, `bayesFilter_update`, `bayesFilter_apply`,
  `recordJoint`, `recordJoint_apply`, `IsPosterior` (`Trial/Mind/Belief.lean`);
  `bayesFilter_isPosterior`, `belief_eq_bayesFilter` (`Trial/Mind/Open.lean`, in the open file
  only).

**New.** `UtilityMeaning` and its listed family; `utilValue`, `assistValue` and their computing
forms; `DrawsPrior`, `Assistance`; `actualPolicy`; `utilBelief` (a name for `credence` with the
utility label); `IsPosterior.map`; `beliefQ`, `assistProc`; the example.

**Considered and not used.** `atBelief` (`Trial/Models/Inputs.lean`) takes a `FinDist`; the filter
is a `Meas`, so `beliefQ` uses `Meas.expect` (Section 7, item 3). `EventGameForm.augment`
(`Trial/Aspiration/Rule.lean`) and `withRecord` (`Belief.lean`): the example's AI player needs no
augmentation, since the filter takes its record as an argument; `withRecord` is needed where a
policy must read the record (`notes/active-inference.md`, Section 1). `Embedded.lean`'s
`linear_le_withChoice_max` would give the ceiling of item 5 in general; it is not imported, so
that the file stays off the tree-view sketch, and the example states the numbers (a choice to
revisit, Section 5.4).

**Would need a change: none found.** The scratch check compiled `UtilityMeaning`, the listed
family, `H.WF G id` over it, `utilValue`, `utilValue_ofReach` (by `rfl`), `gac_eq_utilValue` (by
`simp`), `assistValue`, `assistStaged_local`, `actualPolicy`, `utilBelief` and
`utilBelief_update` (proved), and the statement of `IsPosterior.map`, against the current core
and trial files.

---

## 3. The tests

| Test | What phase 2 shows if it passes | What would show that a change is needed | Bears on |
|---|---|---|---|
| T1. Utility goals in the common type | `GoalFamily.utility` and `H.WF G id` over it compile; no field of a volume is read | a law of the record that reads a volume | ruling 21; L6 |
| T2. The principal's discounting in the goal | `assistValue` reads every weight from the meaning of the actual utility; the form carries no rate; the example has two weights for two utilities | a discount that has to sit in the form or in an argument of the metric | ruling 21; ruling 27 |
| T3. A goal is the special case | `utilValue_ofReach` and `gac_eq_utilValue` | a reach goal that no `UtilityMeaning` represents below the start state | decision 6 |
| T4. The value is a linear metric | `utilStaged_local`, `utilValue_eq_staged`, `assistValue_eq_util` | an assistance value that is not an instance of `Staged.linear` | L5; L12; Section 5.4 |
| T5. The label is an optional component | `actual` is a function on the states with `DrawsHypothesis` and `DrawsPrior`; nothing in the form names it | a field of a fixed record of the framework | L2; decision 6 |
| T6. The belief | `utilBelief_update` without recall; `utilBelief_isPosterior` and `utilBelief_eq_atLabel` proved from the two statements of task 5.2; the example's 3/4 | a belief about the utility that needs a filter other than that of task 2.5 | decision 4; C19; L9 |
| T7. The principal acts on its utility | `actualPolicy_readsInfo` under `SeenByBelieved` | a believed behaviour given the utility that is no lift of a joint policy although the believed players see the utility | L11 |
| T8. No case splits | no statement splits cases on the action or information type | more than a few such statements | L3 |
| T9. The ceiling | the example's 53/100 against 1023/2500 | none expected | D11 |
| T10. Two criteria of the assisting AI player | the example's numbers of Section 1.3, items 3 to 5: the optimum at the start and the procedure at the filter differ with two weights and agree with one | none expected; the result informs question A2 | Section 5.7; task 5.3 |

The plan names no test for task 2.4 beyond its Done criterion at Checkpoint 5 ("the
assistance-game example", task 5.3). L14 does not bear on the step: the values are linear staged
recursions, which `linear_value_eq_pathLaw` already relates to the list path law.

---

## 4. Scalars

| Declaration | Scalars |
|---|---|
| `UtilityMeaning`, `GoalFamily.utility`, `utilStaged`, `assistStaged`, `utilOfReach`, `actualMeaning`, `actualPolicy`, `DrawsPrior`, `IsPosterior.map` | any type, or a semiring |
| `utilValue`, `assistValue` (through `linValue`), `utilValue_eq_staged` | a semiring; a commutative semiring for the agreement with the staged form |
| `utilBelief`, `utilBelief_update`, `beliefQ` | a field (the filter divides) |
| `Assistance.WF`, `utilBelief_isPosterior`, `utilBelief_eq_atLabel`, `assistProc` | the generic linearly ordered field (`assistProc` compares values; its computing form asks `[Ring K] [Inv K] [LinearOrder K]`, as `Embedded.lean`'s procedure does) |
| example | ℚ, by the kernel, through the semiring forms (`bayesFilter_apply` for the belief) |

Nothing needs ℝ: utilities, weights and beliefs are field operations. No transfer from ℚ is
needed, since every general statement is over K.

---

## 5. Open points

### 5.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| Who optimises | the principal's behaviour is fixed by the record (`cond h g`); r's policy is open, and r faces a partially observed decision problem | plan Section 5.7 ("once the human model is fixed") |
| The prior | one probability over the utility labels, held by the assistance game and realised by an initial chance move of the model; that the two agree is the named property `DrawsPrior` | ruling 21; decision 4 |
| A set of priors | an ambiguity move at the start gives the credal filter of task 2.5 (`credal`); not in the example | decision 4; glossary "Filter" |
| Visibility of the label | set by the information maps; the example's principal sees its utility, r does not; statements that need it carry `SeenByBelieved` | decision 6 |
| The belief | relative to a full state policy; given the record it does not read r's own policy; at a label it is a function of r's information state under perfect recall | decision 4, amendment; C19 |
| Continuation values | an argument `cont` of the value, read at terminal states only, not part of the meaning | ruling 16; plan Section 5.3 |
| The weight of a move | a weight for each move, computed by whoever builds the meaning (from the durations: `G.weight δ`) | `model-design.md` 11.1 item 2; ruling 27 |
| Ties of the procedure | the tie rule is a parameter; the example takes the first of the best | D10 |
| The state-wise optimum | a ceiling where r does not observe the state | D11 |
| Ambiguity moves in the assistance value | none in this step; a rule for them is the rule of a metric or a procedure | ruling 24 |
| Probability zero | every belief statement in the product form, which holds without a hypothesis on the mass | C34 (no default; the form does not depend on it) |

### 5.2 Questions without a working default (rule 36)

None blocks the step.

- **A1. Does a utility goal have a term at the start state?** Decision 6 makes a goal the special
  case u_h = U_h(·, g_h), and GAC at a start state inside the goal is 1 (Section 5.5, equation
  (1) of the paper). A utility accumulated over moves has no term at the start state, so the two
  agree at start states outside the goal only (`gac_eq_utilValue`). Options: (a) no start term;
  the special case holds below the start state, and the indicator is GAC's own convention; (b) a
  field `init : X → K` of the meaning, added at the state where the value is taken, with a flag
  that ends the accumulation there, so that U_h(·, g_h) is GAC at every state. *Proposal:* (a)
  for the trial, since no statement of phase 2 depends on the answer; to be put to the user with
  the result of task 2.4.
- **A2. Which value does the assisting AI player's decision rule use at a later decision point,
  when the utility goals discount differently?** The example (Section 1.3, item 4) shows two
  candidates that rank r's actions differently: (a) the value at the start, which at a
  decision point equals the optimum against the filter weighted by the principal's own weights
  of the moves already made (a new forward mass with these weights as factors); (b) the value
  from the decision point on against the filter, the reading of the partially observed decision
  problem of plan Section 5.7 and task 5.3 (`assistProc`). They agree when the accumulated
  weight is the same on all paths that agree with r's record, for instance with one constant
  weight. (b) is not time-consistent with (a); (a) needs the extra mass. No default: phase 2
  computes both on the example and decides neither (ruling 46). Task 5.3 cannot state its
  theorem for different weights before the answer.

### 5.3 Normative parameters left free (for `notes/normative-parameters.md`)

- **The principal's own discounting inside a utility goal** (`UtilityMeaning.weight`): the
  analogue of N1 (γ_h), but a part of the goal by ruling 21. The example shows that it changes
  the assisting policy. Whether the row is normative or descriptive (the principal's own
  preference, as K4 treats believed behaviour) is for the main session to classify.
- **The family of utility goals** (which utilities the principal might have): the analogue of C1.
- **The prior over utility goals**: the AI player's belief before any observation; epistemic, of
  the kind of K4.
- **The assisting AI player's decision rule** (the optimum of the assistance value against a fixed
  principal model, its tie rule, or a softmax with a precision; with weights that depend on the
  utility also the criterion of question A2): an entry under C8.

### 5.4 Choices to revisit (made by this note for the trial; easy to reverse)

1. `UtilityMeaning` has three fields per move, mirroring `linValue`. Alternatives: two fields
   (reward and factor, with the weight folded into both, as `Staged.linear` takes them); the
   weight as a function on laws of waiting times (`D → K`), which cannot read the landing state
   (`model-design.md`, 11.1 item 2); a reward on states instead of moves.
2. The actual utility is read at the landing state of a move (`m.dst`). After the draw it is the
   same at the source, pre-event and landing states (`DrawsHypothesis`); at the draw only the
   landing state carries it.
3. The aim of a utility goal is the goal itself (`aims g = [g]`), as for state-set goals.
4. One record entry `cond h g` for each utility label. A record per principal and utility for
   several principals waits for tasks 5.5 and 8.3.
5. The prior is a `FinDist K Γ` in `Assistance`, not a field of the record (ruling 21 puts it in
   `CIRL`, not in the collection of goals).
6. `Embedded.lean` is not imported; the ceiling is stated by numbers on the example.
7. The files live in `Trial/Mind/`, not in `Trial/CIRL/`.

---

## 6. What is not in this step

- **Stage 5.** The filter theorem itself (task 5.2): the two open theorems of Section 1.2 rest on
  it. The assistance game as a partially observed decision problem with its theorem, that the
  value of r's information-reading policy is a recursion on r's beliefs (task 5.3): the example
  previews it with `beliefQ` at two beliefs. The record-level recursion of task 2.7
  (`notes/active-inference.md`, Section 1) is a candidate form for it, with its cost generalised
  to the discounted reward collected between r's moves. The augmentation of a model by a memory
  type and its Markov property (task 5.1). Several AI players and several principals (task 5.5;
  question C20). Model uncertainty at the level of LP (task 5.6; question C18).
- **Rules.** The constrained assistance-game policy of the module of rules (plan Section 7.3,
  `Rules/`), and the joint (team) optimum of cooperative inverse reinforcement learning
  (Hadfield-Menell et al. 2016), in which the principal's behaviour is optimised too. Plan Section
  5.7 fixes the principal's model; the joint optimum would be a candidate of its own.
- **Learning guarantees** (Laidlaw et al. 2025): not planned.
- **Utilities that are not additive over moves.** R8 (plan Section 9.6) allows utilities that are
  general functions of event histories. The assistance value of Section 5.7 is an expected
  discounted sum, so the step treats additive utilities; a general function of the history needs
  the history in the state (an augmentation) and is not written.
- **Stage 8.** The interpretation of the AI player's model in the analyst's model; the
  misspecification of the principal's model.
- Any change of the core or of another trial file. Entries in `Trial/README.md`, `NAMES.md` and
  the audit are the main session's.

**Size of phase 2 (estimate).** `Assist.lean`: about 30 declarations and 400 to 550 lines, most
of it the example's data, `assistValue_eq_util` (strong induction on the rank with
`DrawsHypothesis`) and `actualPolicy_readsInfo`. `AssistOpen.lean`: about 50 lines. One working
run of an agent. Risk: the kernel time of the nine policy values, which is small (the example has
fewer than 30 states).

---

## 7. Findings for the note of Checkpoint 2

1. **Utility goals fit the common type.** `GoalFamily` with M = `UtilityMeaning` and the record's
   laws `H.WF G id` serve utility goals with no volume and no change (**[checked]**). The
   principal's discounting is a field of the meaning; the form has no rate (rulings 21 and 27).
2. **Decision 6, "a goal is the special case".** It holds below the start state by definition
   (`utilValue_ofReach` is `rfl`). At a start state inside the goal GAC is 1 by the indicator of
   Section 5.5, and an additive utility has no counterpart. Question A1 (Section 5.2).
3. **Beliefs are over pre-event states.** The filter of task 2.5 is a belief over the pre-event
   states of r's move. An action value at a belief (`beliefQ`) is then well defined only if the
   move's reward, factor and weight do not read the source state beyond the pre-event state, or
   with a belief over pairs of source and pre-event states. The example's utilities read only the
   move's type, action and landing. `atBelief` of `Inputs.lean` takes a `FinDist`, the filter is
   a `Meas`; `Meas.expect` serves, and no change is needed.
4. **Plan Section 5.7 and cooperative inverse reinforcement learning.** The plan's assistance game
   fixes the principal's model, so the AI player faces a partially observed decision problem.
   The source's game optimises both players jointly. This is a reading of the plan, not an error;
   the joint optimum is a candidate of its own, outside the step (Section 6).
5. **Ruling 21 has consequences for behaviour.** With the principal's own discounting inside each
   utility goal, two utilities may discount differently, and in the example this changes the best
   assisting policy (Section 1.3, items 3 and 5).
6. **Different discounting splits the assisting criterion.** With weights that depend on the
   utility, the optimum of the value at the start and the optimum at each decision point
   against the filter are different policies (Section 1.3, item 4: 1023/2500 against 159/400).
   The value at the start weights each utility also by the weights of the moves already made,
   which the filter does not carry. Plan Section 5.7 ("the AI faces a partially observed
   decision problem") reads as if the two agreed, which holds for one common weight. Question
   A2.

**Main session, at the review (18 December 2026).** Reviewed and accepted as the specification of
phase 2. The questions without a default are registered as C39 (A1) and C40 (A2) in
`notes/questions.md`; the normative parameters of Section 5.3 are recorded as pending entries in
`notes/normative-parameters.md`, Section 6. The citations of `SafeAgents/Metrics/Goals.lean` here
and in the trial followed the batch move of task 2.18 (19 December 2026).

---

## 8. Result (phase 2, 19 December 2026)

**Files.** `Trial/Mind/Assist.lean`: 624 lines, no `sorry`, no warning (17 s, peak 7.0 GB, of which
about 6.6 GB are the imports). It imports `Trial.Mind.Belief`, `Trial.Models.Humans` and
`SafeAgents.Power.Metrics` (for `gac` and `gacBelow`; until task 2.18 `Metrics/Goals.lean`), and
neither `Open.lean` nor an open file. `Trial/Mind/AssistOpen.lean`: 49 lines, imports `Assist.lean`
and `Open.lean`; no `sorry` of its own. Its two theorems are proved from `bayesFilter_isPosterior`
and `belief_eq_bayesFilter`, which rest on the two statements of task 5.2. Both files are untracked
in the public tree. The four new files of tasks 2.4 and 2.7 import together without a clash of
names.

**Tests.**

| Test | Result | Declarations |
|---|---|---|
| T1 | pass | `UtilityMeaning`, `GoalFamily.utility`; the `example` with `H.WF G id`; example: `H_wf` |
| T2 | pass | `actualMeaning` reads reward, factor and weight from `U (actual m.dst)`; the form has no rate; the example's `util` has the weights 9/10 and 1/2 |
| T3 | pass | `utilValue_ofReach` (`rfl`), `gac_eq_utilValue` |
| T4 | pass | `utilStaged_local`, `utilValue_eq_staged`, `assistStaged_local`, `assistValue_eq_util`, `assistValue_start` |
| T5 | pass | `actual` is a function on the states; `DrawsHypothesis` (example: `draws`), `DrawsPrior` (example: `drawsPrior`) |
| T6 | pass | `utilBelief_update`, `utilBelief_apply`, `IsPosterior.map` (over a semiring); `utilBelief_isPosterior`, `utilBelief_eq_atLabel` in the open file; example: `belief_after_word` |
| T7 | pass | `actualPolicy_readsInfo` under `SeenByBelieved`; example: `seen`, `pol_readsInfo` |
| T8 | pass | no statement splits cases on, or injects, the action or the information type; in the example only the model's definition `drinkOf` (the drink an action brings) matches on actions |
| T9 | pass | `ceiling`: 53/100 against 1023/2500 |
| T10 | pass | `values_nine`, `q_values`, `proc_follows_word`, `values_same`, `proc_same` |

**The kernel's numbers.** All equal the hand computations of Section 1.3; the note needed no
correction.

1. `game_wf` (by `wfB_iff`), `H_wf`, `hPol_legal`, `pol_legal`, `assist_wf`.
2. The belief after either word: 3/4 for the utility the word names (`belief_after_word`, by
   `utilBelief_apply`). The forward weights equal `recordJoint` at every state for the label
   after "coffee" (`fwd_eq_recordJoint_here`: the identity under `utilBelief_isPosterior`, an
   instance, not a proof).
3. The nine values (weights 9/10 and 1/2), in the order tea/coffee/ask after "tea" times the same
   after "coffee": 81/200, 159/400, 1023/2500, 53/400, 1/8, 1367/10000, 3551/10000, 869/2500,
   3593/10000. The best is "tea after 'tea', ask after 'coffee'", 1023/2500.
4. The action values at the filter: after "coffee" 9/40, 3/8, 69/250; after "tea" 27/40, 1/8,
   289/500. The procedure follows the word (`proc_follows_word`), worth 159/400. The filter
   weighted by the principal's weights (3/8, 5/8), which gives back "ask", is a hand computation
   and not in the file.
5. One weight 9/10: 81/200, 243/400, 3159/5000, 81/400, 81/200, 4293/10000, 4293/10000,
   3159/5000, 6561/10000; the best is "always ask", and the procedure asks after either word.
6. The state-wise optimum (`withChoice` with `max`): 53/100.

**Deviations from the specification.**

1. The example's namespace is `SafeAgents.Mind.TeaCoffee` (proposed: `Mind.Assist`).
2. Added: `filterQ`, the computing form of `beliefQ` at the filter (a semiring with division, so
   that the kernel evaluates ℚ without `Field ℚ`), with `beliefQ_bayesFilter`; `bestOf`,
   `tieFirst`; `utilBelief_apply`. `assistProc` is defined on `filterQ`; `beliefQ_bayesFilter`
   says that this is `beliefQ` at the filter.
3. `DrawsPrior` is checked for one policy (`pol .tea .ask`). The draw at the start is a chance
   move and the same under every policy, but no lemma states this in general.
4. `utility_record_wf` is an anonymous `example`, as Section 1.1 allows.

**Findings for Checkpoint 2.**

1. Findings 1, 2, 5 and 6 of Section 7 are confirmed on the example by the kernel; for finding 6:
   1023/2500 at the start against 159/400 for the procedure at the filter with two weights, and
   agreement ("always ask") with one weight. Question C40 (A2) stands as registered.
2. `IsPosterior.map` holds over a semiring, so the belief about the utility inherits the
   posterior property of the filter with no order hypothesis. The open part of task 2.4 is
   exactly the open part of task 5.2: no new statement was needed.
3. Kernel practice: `IsProb` and equalities of ℚ-valued lists need `decide +kernel` (plain
   `decide` gets stuck on `Rat`); an equality of `FinDist`s is checked on `entries`, since
   `FinDist` has no decidable equality.

**Left undone.** Nothing of Sections 1.1 to 1.3, apart from the weighted filter of item 4 of
Section 1.3, which stays a hand computation.
