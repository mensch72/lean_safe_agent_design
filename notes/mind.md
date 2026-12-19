# The AI player's mind: specification of plan tasks 2.5, 2.6 and 2.10 (draft, 18 December 2026)

Written before the trial files of the three tasks (plan rule 35). The frame is the plan: tasks
2.5, 2.6 and 2.10 of Stage 2; Section 5.7 ("Assistance games", "World-model updating (the AI
player's view)"); Section 5.10 (provisional, decision 14); Section 5.11, extension point A; the
glossary entries "Information map", "Decision rule", "Closing a model", "Perfect recall",
"Belief", "Filter", "World-model updating", "Message action", "Interpretation map", "Model code";
decisions 4, 12, 13 and 14; L2, L3, L6, L9 to L15; Stages 5 and 8; the row `Models/Agents` of
Section 7.3. Questions C18 to C20, C26, C32 and D8, registers ST-14 and HX-4, and
`notes/model-design.md`, Sections 0, 7.3 and 7.5 (rulings 9, 10, 17, 23 to 25, 32 and 45). This
note is phase 1. It contains no Lean. Phase 2 writes the trial files after the main session has
reviewed this note. One scratch file, outside the repository, checked the types of two
constructions (Section 9, item 2).

**Method (ruling 46; plan rule 41).** No axiom is required, kept, dropped, wanted or chosen.
Filters and learning updates are candidates. For each, this note states what holds: exactness
against the posterior, finiteness of the reachable beliefs or codes, and under which hypothesis
of recall it depends on the AI player's own policy. It never says which candidate is preferred.
Readings are marked as readings, and each is a statement of its own.

Contents: 1. What the step delivers. 2. Task 2.5: memory and the Bayes filter. 3. Task 2.6:
model codes. 4. Task 2.10: an embedded AI player. 5. Building blocks, locality and the tests of
L2, L3, L6, L12 and L14. 6. Scalars. 7. Open points. 8. What is not in this step. 9. Findings
for the note of Checkpoint 2. 10. Result (phase 2).

Notation. r is the AI player, a mover of kind `player`. x₀ is a start state. σ is a full state
policy (`StatePolicy`), the policy that generates the path law. A *label* is the pair (e, b) of
an event type and the owner's information state (`GameSig.Label`). A *record* is a list of pairs
(label, action) of one mover, the shape of the core's `ownRecord`.

---

## 1. What the step delivers

Three trial files, in a new folder `Trial/Mind/`. None changes the core or another trial file.

- `Trial/Mind/Belief.lean` (task 2.5): the memory as a state component, the exact belief, the
  Bayes filter as a function of the record and as a finite list of reachable beliefs, the
  statements of the filter theorem, hypotheses ϑ, and the test of L14. It imports
  `SafeAgents.Core.Fin` only, as the row `Models/Agents` of plan Section 7.3 asks of the finite
  part.
- `Trial/Mind/Code.lean` (task 2.6): model codes with a meaning map, learning updates (counts),
  the finiteness of reachable codes, and the order on codes that evaluations of inner models
  assume. It imports `Trial/Mind/Belief.lean`.
- `Trial/Mind/Embedded.lean` (task 2.10): a toy reality with an embedded AI player, its decision
  procedure as its policy, and the reopening of its choice. It is an example: it imports
  `Trial/Mind/Code.lean`, `Trial/CoreSketch/Views.lean` (`treeView`) and `Trial/Models/Inputs.lean`
  (`atBelief`, `WithinInfo`).

Namespace: `SafeAgents`, with constructions on a form under `SafeAgents.EventGameForm` (as
`nextWaypointAt`) and the examples under `SafeAgents.Mind`. The names below are proposals. They
are fixed in phase 2 and entered in `NAMES.md` by the main session.

**When a test passes** (as in `notes/power-axiomatics.md`, Section 6.5, and
`notes/steerability.md`, Section 1). A test passes if its statements can be written and proved
against the core as it is. It fails if a statement cannot be written, or cannot be proved,
without a change of the core. A failure is a finding for the note of Checkpoint 2, with the
change that it would need. The tests of this step are those of L14 (task 2.5's path-level
quantities on a model whose paths meet again), L2 (optional state components: memory, sensor,
code; states that are lists), L3 (beliefs and memory without case splits on the action type),
L6 (beliefs and codes as labels with meaning maps) and L12 (the new stage operators are local).
Structural lemmas (locality, defining equations, uniqueness, transfer of well-formedness) are
proved in phase 2. The filter theorem and the exactness of the grid code are written with
`sorry`; their proofs belong to tasks 5.2 and 5.4 (plan rule 37).

### 1.1 Declarations of `Trial/Mind/Belief.lean`

K is a semiring where no division or order is needed, and otherwise a linearly ordered field
(`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`), as in the other trial files (Section 6).

| Proposed name | Type, in words | Plan |
|---|---|---|
| `GameSig.withRecord S` | the signature whose information states are pairs of an information state of S and a record `List (S.Label × S.A)`; the menu reads the first part; reducible (Section 9, item 2) | task 5.1; L3 |
| `EventGameForm.withRecord G who` | the form on `X × List (S.Label × S.A)`: a draw keeps the record; the landing of a move of a mover in `who` appends the move's label in G and its action; the information state of mover i is its information state in G together with the entries of its own moves (the empty list for movers outside `who`); laws of waiting times, waypoint flags and rank are read at the underlying state | decision 4 (memory as the observation history); Section 5.10 |
| `withRecord_menuAt` | the menu at an augmented pre-event state is the menu of G (by `rfl`) | L3 |
| `withRecord_isMove`, `withRecord_rankLaw`, `withRecord_wf` | moves project to moves of G; the rank law and well-formedness carry over from G | L2 |
| `withRecord_perfectRecall` | for every i with `who i`: `(G.withRecord who).PerfectRecall (x₀, []) i` | C19; D8 |
| `PerfectRecall.nodup_labels` | under `G.PerfectRecall x₀ i`, the labels of the moves of i along any history from x₀ are pairwise distinct | D8 |
| `ComponentFollows G r comp init upd x₀` | a proposition on a state component `comp : X → M`: it is `init` at x₀; draws and the moves of the others keep it; after a move of r with label l and action a it is `upd (comp y) (l, a)`, y the pre-event state | L2; Section 5.10 |
| `ComponentFollows.eq_foldl` | along a history h from x₀, `comp` at the end state is `(G.ownRecord r h).foldl upd init` | L6 |
| `hitRecord G r rec l h` | in `Option X`: the pre-event state of the move of r on the history h whose own record before it is `rec` and whose label is `l`; there is at most one | |
| `recordJoint G σ r x₀ rec l` | in `Meas K X`: the expectation under `G.pathLawFrom σ x₀` of the point mass at `hitRecord` (zero if there is none), the joint law of "r's record is rec and its next label l" and the pre-event state | decision 4; L14 (the list as reference) |
| `labelJoint G σ r x₀ l` | in `Meas K X`: the expected occurrence measure, under the path law, of the pre-event states of the moves of r with label l | glossary "Belief" |
| `occStaged G σ r l`, `occStaged_local`, `occ_eq_labelJoint` | the computing form of `labelJoint`: a `Staged` with values in `Meas K X` whose draw stage adds the point mass at y for every draw (e, y) of r with label l; local given `σ.OnMenu G`; equal to `labelJoint` under `G.WF` and `σ.LegalAtDraws G` | L12; the test of L14 |
| `occAt G σ r l y`, `occAt_eq` | the same with values in K for one target state y, so that the kernel evaluates it; equal to `occStaged` read at y (`Staged.value_map`) | L15 |
| `IsPosterior J β` | for measures J, β on X: `∀ y, β y * Meas.mass J = J y` (the product form) | L9, option (c) |
| `belief J`, `isPosterior_belief` | `(Meas.mass J)⁻¹ • J`; for J not negative, `IsPosterior J (belief J)` | L9 |
| `joint_info` | every state charged by `labelJoint … l` or `recordJoint … rec l` has the information state `l.2` of r (the belief lies within one information state) | ruling 23 (`WithinInfo`) |
| `nextOwnStaged G σ r`, `nextOwn G σ r` | the law in `Meas K (S.E × X)` of the event type and pre-event state of the next move of r from a state; the moves of r end the recursion, so σ is read only at the moves of the others | the pattern of `nextWaypointAt` |
| `nextOwn_local`, `nextOwn_eq`, `nextOwn_update` | locality given `σ.OnMenu G`; the defining equation; `nextOwn G (σ.update r σ') r = nextOwn G σ r` | C19 |
| `nextOwnAt G σ r p` | values in K for one target pair p, for the kernel | L15 |
| `fwdInit`, `fwdStep`, `fwdMass G σ r x₀ rec l` | the unnormalised forward measure on pre-event states: start from `nextOwn x₀` restricted to the first label of the record; one step takes the current measure, the landing law of the recorded action and `nextOwn` at each landing state restricted to the next label; by recursion on the record | decision 4 |
| `bayesFilter G σ r x₀ rec l` | `belief (fwdMass G σ r x₀ rec l)`: the Bayes filter as a function of the record and the current label | Section 5.7 |
| `bayesFilter_update` | `bayesFilter` under `σ.update r σ'` equals `bayesFilter` under σ: r's own policy is never read | C19 |
| `ownWeight π rec` | the product over the record of `(π l.1 l.2).weight a`: r's own probabilities of its recorded actions under a profile π | |
| `fwdMass_eq_recordJoint` | statement: if `G.WF`, `σ.LegalAtDraws G`, and σ agrees with `G.lift π` at the moves of r, then `ownWeight π rec • fwdMass … rec l = recordJoint … rec l` | task 5.2 (`sorry`) |
| `bayesFilter_isPosterior` | under the same hypotheses, `IsPosterior (recordJoint … rec l) (bayesFilter … rec l)`; proved from the previous | task 5.2 |
| `PerfectRecall.record_unique` | under `G.PerfectRecall x₀ r`, two histories from x₀ that end with moves of r of one label have the same own record before them | C19 |
| `labelJoint_eq_recordJoint` | statement: under `G.PerfectRecall x₀ r`, for a history `h ++ [m]` from x₀ with m a move of r of label l, `labelJoint … l = recordJoint … (G.ownRecord r h) l` | task 5.2 (`sorry`) |
| `belief_eq_bayesFilter` | under the same: `IsPosterior (labelJoint … l) (bayesFilter … (G.ownRecord r h) l)`; proved from the two statements | decision 4 amendment |
| `fwdOn`, `coversB`, `fwdOn_eq` | the computing form of the filter, on a given list of candidate states with values in K; agreement with `fwdMass` where the Boolean check `coversB` (the list covers every support met) passes | L15 |
| `ownPoints G r x₀`, `reachableBeliefs G σ r x₀`, `bayesFilter_mem_reachable` | the pairs (record, label) of the moves of r on the histories from x₀ (`histories (rank x₀) x₀`, without repetitions); the list of their filters; every filter reached from x₀ is in the list | decision 4 |
| `DrawsHypothesis G x₀ θ` | a proposition on a component `θ : X → Θ`: every draw at x₀ is a move of chance or of the ambiguity agent, and every move from a state other than x₀ keeps θ at its pre-event and landing states | decision 4 |
| `credence G σ r x₀ θ rec l` | `Meas.map θ (bayesFilter …)`, r's credence over ϑ | design principle 4 |
| `credal G σ r x₀ amb rec l` | the list of the filters under the resolutions of an ambiguity move at x₀ (`σ.update amb` with each action of its menu) | glossary "Filter" |
| `credal_isPosterior` | every member is the posterior under its resolution (from `bayesFilter_isPosterior`) | decision 4 amendment |
| examples over ℚ | Section 2.8 | L14; C19 |

### 1.2 Declarations of `Trial/Mind/Code.lean`

| Proposed name | Type, in words | Plan |
|---|---|---|
| `CodeSpec S₀ X₀ K C` | a structure with the meaning map `meaning : C → EventGameForm S₀ X₀ K`: the model that a code means, over the AI player's own signature S₀ and state type X₀, fixed in advance | Section 5.11, extension point A; L6 |
| `CodeSpec.ofFamily family param` | the code spec of a parametric family `family : Θ → EventGameForm S₀ X₀ K` and a map `param : C → Θ` | Section 5.11 ("a parameter vector") |
| `coinUpd` | the update of counts `ℕ × ℕ` by one observed outcome (heads or tails), read off the AI player's label | Section 5.11 ("Dirichlet counts") |
| `laplace α β c` | the predictive probability of heads `(c.1 + α)/(c.1 + c.2 + α + β)` for pseudo-counts α, β > 0 in K | candidate |
| `gridPosterior hyps prior c`, `gridPredictive hyps prior c` | for a finite list of hypotheses `hyps : List K` (probabilities of heads) with prior weights: the posterior weights, proportional to `prior i · p_i^c.1 · (1 − p_i)^c.2`, and the predictive probability of heads | candidate |
| `laplaceCode`, `gridCode` | two code specs over `ℕ × ℕ`, whose meaning is the AI player's one-toss model with the predictive of `laplace` or of `gridPosterior` | candidates |
| `coinModel hyps prior N` | an event game form: an initial chance move draws the hypothesis i with the prior weight, then N tosses with probability p_i of heads, each observed by r, which moves after each | decision 4 |
| `gridPosterior_eq_filter` | statement: on `coinModel`, the credence of `bayesFilter` over the hypothesis at r's move after a record rec is `gridPosterior` of the counts of rec (exact, and the counts are a sufficient statistic) | task 5.4 (`sorry`) |
| `laplace_ne_gridPredictive` | an example over ℚ in which the two predictives differ for a grid prior | candidates |
| `countsUpTo N`, `countsUpTo_length`, `foldl_coinUpd_mem` | the list of the pairs with sum at most N; its length (N + 1)(N + 2)/2; the counts of every record of length at most N lie in it | task 5.4 (finiteness) |
| `reachableCodes G r x₀ init upd`, `code_mem_reachableCodes` | the list of the folds of `upd` over the records of `ownPoints G r x₀`; with `ComponentFollows`, every code reached from x₀ is in it | task 5.4 |
| `NestedSpec C β` | a structure: a depth `depth : C → ℕ` and an evaluation `eval : C → (C → β) → β`, the value of a code given the values of the codes that its model refers to | HX-4 |
| `NestedSpec.Local`, `NestedSpec.value`, `value_eq`, `value_unique` | `RankLocal depth eval` (eval reads only codes of lower depth); `rankFix depth eval bot`; the defining equation and uniqueness, from `rankFix_eq` and `rankFix_unique` | HX-4; task 5.4 |
| `SelfReferent spec c`, `not_local_of_selfReferent` | eval at c reads the value at c itself; then `Local` fails | HX-4 (fixed points are separate) |
| `levelK` | example: codes are levels k; level 0 is a fixed behaviour, level k a best response, in a small 2 × 2 game, to the policy of level k − 1; policies at levels 0 to 3 by the kernel | Section 5.10 (level-k) |
| `CodePack S₀ K`, `packCode` | a meaning map into pairs of a state type and a form (`Σ X₀ : Type, EventGameForm S₀ X₀ K`, in `Type 1`), while the code type stays in `Type` | Checkpoint 5 (codes without universe problems) |

### 1.3 Declarations of `Trial/Mind/Embedded.lean`

| Proposed name | Type, in words | Plan |
|---|---|---|
| `Mind.Mv`, `Mind.Ev`, `Mind.Ac`, `Mind.St` | the movers (nature and the sensor, of kind chance; the human h; the AI player r), the event types, one action type for all, and the states: a structure with the hidden bias ϑ, the round, the last toss, the sensor reading, h's permission, r's record, r's code (counts) and the score | Section 4.1 |
| `Mind.sig`, `Mind.reality` | the signature, whose information states are states, as in `SafeAgents/Examples/Toy.lean` (r's information state is the state with ϑ, the toss and the score blanked); the form over K, with the example over ℚ | Section 5.10 |
| `Mind.sensor`, `Mind.mem`, `Mind.code` | the components, as functions on the states | L2 |
| `reality_wf` | well-formedness, proved by hand (no enumeration of the states exists) | L2 |
| `mem_follows`, `code_follows` | `ComponentFollows` for the record (update: append) and for the code (update: `coinUpd`) | Section 5.10 (perception and updating in the landing kernels) |
| `Mind.proc tie` | the decision procedure: from the sensor reading, the record and the code, the value of each action in the model that the code means (`laplaceCode`), computed there, and the law on the actions of largest value given by the tie rule `tie` (a parameter) | Section 5.10; D10 |
| `Mind.procPolicy tie`, `ReadsComponents`, `procPolicy_reads` | the procedure as a state policy at r's moves; the proposition that a state policy reads at r's moves only the three components; it holds | brief of 2.10 |
| `readsComponents_iff_readsInfo` | in `reality`, reading the three components at r's moves is reading r's information state (`StatePolicy.ReadsInfo`) | L11 |
| `Mind.procProfile tie`, `lift_procProfile` | the procedure as a profile entry at r's labels; its lift equals `procPolicy` at r's moves | L11 |
| `Mind.closed tie τ` | `reality.closeWith own (procProfile tie) τ`, with r the analyst's own mover and h a believed player with joint behaviour τ | closing; ruling 17 |
| `Mind.value σ` | a linear metric (`Staged.linear`, the expected score), with its table | L15 |
| `cfValue σ x e y a` | the value of the state–action pair: r's choice at this move replaced by a, σ elsewhere (its land stage) | Section 4.3 (opening) |
| `reopen_eq` | the value under σ at x is the expectation, under the draw and σ's law at the move, of `cfValue` (from `Staged.value_eq`) | |
| `hypValue σ'` | the value under a hypothetical policy of r, `σ.update r σ'` | decision 13 |
| `reopenMax`, `value_le_reopenMax` | `withChoice` over r with `max`: the state-wise optimum over r's actions, and that the value under every legal σ is at most it (a ceiling, since r does not observe the state) | D11 |
| `treeView_update_opened` | if r is opened, `treeView reality opened (π.update r π') x₀ = treeView reality opened π x₀` | the link to task 2.3 |
| `reality_noAbsentMindedness` | the label condition for r and h from the start state, by the kernel checker | D8 |
| examples over ℚ | the closed value; a counterfactual at r's first move; the reopened maximum | Section 4.3 |

---

## 2. Task 2.5: memory and the Bayes filter

### 2.1 Where the memory and the belief live

Two places, which ruling 23 and Section 5.10 keep apart.

- **In the AI player's own model.** A world model holds no present state. The AI player's belief
  about it is a separate item of its state, one for each model it holds (ruling 23;
  `model-design.md`, Section 7.3). The belief MDP is a derived object: the model, the full state
  policy and the AI player's record determine the belief, and the filter of this step computes
  it. So in the AI player's own model the belief is the meaning of a label, the record, and no
  component of the model's states (L6).
- **In the analyst's model, or in a model augmented by a memory type.** In reality the AI
  player's memory and code are components of the state (Section 5.10; rulings 9 and 25), written
  by the landing kernels. Task 5.1 defines the augmentation of a model by a memory type; this
  step previews it by the record augmentation `withRecord` (Section 2.2).

*Reading* of Section 5.7's sentence "the memory or belief m_r of an AI player is a component of
x": a component of the states of the analyst's model or of an augmented model, not of the states
of the model the belief is about. A belief about states that contain that belief is
self-referential. Ruling 23 avoids it by keeping the belief beside the model (Section 9, item 1).

### 2.2 What the AI player perceives, and the memory as a state component

**Perception (working default; decision 12 and the glossary).** What r perceives at a state is
its information state there ("its observations and memory", glossary "Information map"). Its
policy reads it at its own moves only. What r perceives between its own moves enters its
information state at its next move only if the model puts it there, for example a sensor log
in the state. The memory is therefore the record of r's own labels and actions. This is the
glossary's "own record of (label, action) pairs" (entry "Perfect recall"), written at the
landings of r's own moves.

The alternative, a memory written at every move from the information state at the landing,
gives r the number of moves, which its information state need not show. Question C32 raises the
same issue for the aspiration rule, whose memory is written at every draw and landing
(`EventGameForm.augment`). The alternative is not in this step (Section 8).

**The record augmentation.** `G.withRecord who` puts the record into the state and into the
information states of the movers in `who`:

- the state is `(x, rec)` with `rec : List (S.Label × S.A)`, the record of the moves of all
  movers in `who`, in order;
- a draw keeps `rec`; the landing of a move of a mover i with `who i` appends `(label, a)`, with
  the move's label in G (so the record does not contain records);
- the information state of i is `(G.info i x, entries of rec owned by i)`, so it has the empty
  list for i outside `who`;
- the signature `S.withRecord` pairs the information states with records; menus read the first
  part. So the menus, the rank, the laws of waiting times and the waypoint flags are those of G.

Statements: the menu at `(y, rec)` is the menu of G at y (`rfl`); moves project to moves of G;
the rank law and `WF` carry over (`withRecord_wf`, proved, with no check and no enumeration of
the states, which are lists: L2); and every i in `who` has perfect recall from `(x₀, [])`
(`withRecord_perfectRecall`). Several AI players are served by one construction (task 5.5).

**Reuse considered (rule 35).** `EventGameForm.augment` (`Trial/Aspiration/Rule.lean`) puts a
memory into the state but keeps the information maps: "the memory is not in the information
states, so a rule on it is a state policy of this form". For a belief that is all r knows, the
memory must lie in r's information state, or the recall statements would speak of a different
information structure. So `augment` does not serve here. Its pattern (draws and landings mapped,
waiting laws read through the projected move, rank of the underlying state) is copied.
`GameSig.withMemoryFor` (route A) is not used: the memory is written by the landing (route M),
and the decision procedure is a policy (question C26, default).

**Memory and code as components (L2).** `ComponentFollows G r comp init upd x₀` states of any
component `comp : X → M` that it starts at `init`, is kept by draws and by the moves of others,
and is updated by `upd` from the label and action of each move of r. Then it is a fold of `upd`
over r's own record (`ComponentFollows.eq_foldl`, proved by induction on the history). The
record (the update "append"), the belief (the update "one filter step") and a code (the update
"add one count") are three instances. The record is the most informative of them: every other
component that follows r's moves is a function of it.

### 2.3 The exact belief

Following the amendment of decision 4 (question C19, option (a), the default), the exact belief
is defined relative to a full state policy σ and a start state x₀. It is a belief over the
**pre-event states of r's moves**: at a move of r the event type is drawn, and r acts at the
pre-event state y, which its label reads. Beliefs at other states (source states, or between
r's moves) are not defined in this step (Section 7.3, item 4).

Two events can be conditioned on:

- **the label** l = (e, b), r's current information state: `labelJoint G σ r x₀ l`, the expected
  occurrence measure of the pre-event states of r's moves with label l. If no label of r recurs
  on a history, this is the joint law of "r reaches l" and the state;
- **the record and the label**: `recordJoint G σ r x₀ rec l`, the joint law of "r's record before
  its move is rec, and its label is l" and the state.

Both are defined from the core's path law `pathLawFrom` (the list as the reference meaning,
L14). Both put weight only on states y with `G.info r y = l.2` (`joint_info`). So the belief lies
within one information state of r, the named property `WithinInfo` of ruling 23. In the
glossary's sense ("probability distribution … given its information") the belief at a label is
a conditional probability only where the label does not recur. The label condition is therefore
a hypothesis of the statements on it, as for the extensive-form view (D8; Section 7.1).
`PerfectRecall.nodup_labels` shows that the core's `PerfectRecall` gives the label condition for
r at all its moves.

### 2.4 The filter, as a function of the record and as a finite list of reachable beliefs

- **The next own move.** `nextOwn G σ r x` is the law of the event type and pre-event state of
  r's next move from x. It is a staged recursion with values in `Meas K (S.E × X)`. Its draw
  stage puts the point mass at (e, y) for a draw of r and passes on the value of the pending move
  otherwise. So r's own moves end the recursion and σ is read only at the moves of the others.
  The scratch check proved in five lines that its one-step operator under `σ.update r σ'` is the
  one under σ (`nextOwn_update`). `nextWaypointAt` (`Trial/Power/Waypoints.lean`) is the
  pattern; it is a `linValue` and would read r's policy at r's moves, so a generic `Staged` is
  used.
- **The forward measure.** For a record [(l₁, a₁), …, (l_k, a_k)] and a current label l,
  `fwdMass` starts with `nextOwn x₀` restricted to l₁ and mapped to its pre-event states. Step j
  takes the measure α_j on pre-event states, the landing law of a_j at each y, and `nextOwn` at
  each landing state restricted to the next label (l_{j+1}, and l at the end):
  α_{j+1}(y′) = Σ_y α_j(y) Σ_{x′} L_{e_j}(y, a_j; x′) · nextOwn(x′)(e_{j+1}, y′)
  · [label(e_{j+1}, y′) = l_{j+1}].
  No division is needed, so it is defined over a semiring. It never reads r's own action
  probabilities: r's actions come from the record.
- **The filter.** `bayesFilter … rec l = belief (fwdMass … rec l)`, the normalised measure. This is
  the filter "as a function of the observation history" of decision 4. It is independent of r's
  own policy by construction (`bayesFilter_update`, proved from `nextOwn_update`).
- **The finite list of reachable beliefs.** `ownPoints G r x₀` lists the pairs (record before,
  label) of r's moves on the histories from x₀, from the core's `histories (rank x₀) x₀`;
  `reachableBeliefs` maps the filter over it. Every filter reached from x₀ is in the list
  (`bayesFilter_mem_reachable`, proved from `mem_histories` and `isHistory_length_le`). Finiteness
  holds by construction. The list can grow exponentially with the depth (plan Section 5.7), and
  computing it walks the histories, so it is a statement of finiteness, not a computing form.
  An index into the list, with the list's entries as meanings, is a finite label for the belief
  (L6).

### 2.5 The filter theorem: statements and hypotheses

| Statement | Hypotheses | Where proved |
|---|---|---|
| `fwdMass_eq_recordJoint`: `ownWeight π rec • fwdMass … rec l = recordJoint … rec l` | `G.WF`; `σ.LegalAtDraws G`; σ agrees with `G.lift π` at r's moves (r's policy reads its information) | task 5.2 (`sorry`) |
| `bayesFilter_isPosterior`: `IsPosterior (recordJoint … rec l) (bayesFilter … rec l)` | the same | phase 2, from the previous |
| `bayesFilter_update`: r's own policy is not read | none | phase 2 |
| `labelJoint_eq_recordJoint`: at a label l reached after the record `ownRecord r h`, the two joints are equal | the same, and `G.PerfectRecall x₀ r` | task 5.2 (`sorry`) |
| `belief_eq_bayesFilter`: `IsPosterior (labelJoint … l) (bayesFilter … (ownRecord r h) l)` | the same, and `G.PerfectRecall x₀ r` | phase 2, from the previous |
| example: without recall, the belief at a label changes with r's own policy | a forgetful r | phase 2, by the kernel |

What this says about question C19 and decision 4. Given the **record**, the posterior does not
depend on r's own policy, and no hypothesis of recall is needed: r's own probabilities enter
`recordJoint` as the factor `ownWeight`, which the normalisation removes. This needs only that
σ agrees with a profile at r's moves. Given only the **label**, the posterior is a mixture over
the records that reach the label, weighted by r's own probabilities, unless the label fixes the
record. Recall of own play makes the label fix the record (`PerfectRecall.record_unique`), and
then the belief is a function of r's information state alone and independent of r's own policy.
This is the amendment of decision 4, with option (b) of C19 as a named hypothesis. The forgetful
example shows that the hypothesis is not idle.

**Zero probability (L9).** Every statement is in the product form (option (c) of L9): it holds
vacuously where the joint has mass zero and determines the belief where it is positive. At
positive mass, `belief J` is the conditional probability (option (a)), as an immediate
corollary. Options (b) and (d) are not used. No statement of the step depends on the convention.
L9 has no working default in the plan (Section 7.2).

### 2.6 Hypotheses ϑ by an initial chance or ambiguity move

A hypothesis is a component `θ : X → Θ` of the states of the AI player's model, drawn at x₀ and
kept afterwards (`DrawsHypothesis`; decision 4: "a finite set of priors chosen by an initial
chance or ambiguity move"). With a **chance** move the prior is its landing law. The filter is a
belief over states that carry θ, so the credence over (ϑ, x) is the filter itself and the credence
over ϑ its image (`credence`; design principle 4, Section 5.7). With an **ambiguity** move the
resolution at x₀ is part of the full state policy σ (decision 4, amendment). Each resolution
gives one exact belief. The list of them over the menu of the ambiguity move (`credal`) is
prior-by-prior updating, the credal filter of the glossary, and every member is a posterior
(`credal_isPosterior`). Priors under which the record has probability zero give members that the
product form leaves undetermined (L9). Resolutions are per true state, so statements on ambiguity
carry `AmbiguityObservesState` (L10). The dilation pitfall of Stage 5 is not shown in this step.

### 2.7 The test of L14

L14's test: "A path-level quantity of Stage 2 on a model whose histories cannot be listed, such as
the likelihood of an event on a model whose paths meet again (task 2.5); then the path law is
defined on the reference layer by recursion on the rank, with the list as its computing form."

What phase 2 does:

1. **The quantities.** The likelihood of r's record and label (the mass of `recordJoint`), the
   belief at a label (`labelJoint`), and `nextOwn`. Each is defined from the list `pathLawFrom`
   as the reference meaning, and computed by a local staged recursion on states (`occStaged`,
   `nextOwnStaged`) or by the forward measure built from them.
2. **The agreement.** `occ_eq_labelJoint` and the agreement of `nextOwn` with the law of the first
   move of r under the path law are proved by induction on the fuel. The proof of
   `autoValue_eq_pathLaw` (`Trial/Steer/Sequential.lean`) is the pattern; that file is not
   imported.
3. **The model.** `Ex.ladder n`: a hidden coin ϑ (fair or biased) is drawn by chance at x₀, then n
   tosses. The state holds ϑ, the number of tosses and the number of heads, so paths meet again:
   2 · 2ⁿ histories reach 2 · (n + 1)(n + 2)/2 states. At the end r moves, with the number of
   heads as its information state. The posterior over ϑ is computed by `occAt` with the table
   evaluator over a generated list of states (the core's `reachableStates` does not evaluate in
   the kernel: the result of task 2.17 under L15). It is compared with the closed form
   prior · pᵏ(1 − p)ⁿ⁻ᵏ, for n up to about 20; `pathLawFrom` is never evaluated.

The test passes if (2) is proved without a path law on the reference layer and (3) evaluates.
Then the trigger does not occur and the list stays the reference meaning. It fails if an
agreement cannot be stated or proved against the list, for example because the proof needs the
law of the histories that extend a prefix as a measure (`PrefixWeightAgrees` is unproved,
Open (Stage 1)). Then the remedy of L14 is the finding: `pathMeas` on the reference layer by
`rankFix`, with `pathLawFrom` as its computing form. Expected outcome, not a result: the trigger
does not occur, since `autoValue_eq_pathLaw` already relates a local recursion to the list
without listing.

### 2.8 Examples (over ℚ, by the kernel)

1. `Ex.ladder n` (Section 2.7): the test of L14, and the counts as a sufficient statistic (the
   link to task 2.6).
2. `Ex.forgetful`: r chooses L or R, a chance move follows, and r moves again with an information
   state that does not show its first action. Under two own policies (1/2, 1/2) and (1, 0) the
   belief at the second label differs. So the belief given the label depends on r's own policy
   without recall (C19). With `withRecord` applied, the beliefs agree.
3. `Ex.twoStep`: a record of two moves of r with an unobserved chance move between them. The
   filter by `fwdOn` equals the posterior read off `occAt` at the second label.

---

## 3. Task 2.6: model codes

### 3.1 A code, its meaning map, and where it lives

A **code** is a value of a type C with decidable equality: a finite label or a parameter vector
such as counts. A **meaning map** `meaning : C → EventGameForm S₀ X₀ K` turns it into the
single-level model that it means (Section 5.11; L6: "models are never stored directly inside
states"). In the trial the signature S₀ and the state type X₀ of the meant models are fixed, as
for a parametric family (`CodeSpec.ofFamily`). A meaning map into forms with varying state types
(`CodePack`, `Σ X₀ : Type, EventGameForm S₀ X₀ K`) lives in `Type 1`. The code type and the state
type of the model that stores the code stay in `Type`, and this is what avoids universe problems
(Section 5.11; Checkpoint 5). Phase 2 records that both compile.

The code **lives** in a state component `code : X → C` of the analyst's model or of an augmented
model (L2). It is updated at the landings of the AI player's moves from what it perceives
(`ComponentFollows`, with the update reading the label and the action). So it is a fold over the
record (`ComponentFollows.eq_foldl`) and a function of the memory. Hierarchical models as
meanings wait for Stage 6, which designs hierarchies anew (rulings 11, 13 to 16): the trial means
single-level forms only. The weight Ψ (ruling 25) and the record of the other players (Section
5.10) are further meaning maps where a procedure reads them; the trial has none (Section 7.3).

### 3.2 Learning updates: counts, and two meanings

The update `coinUpd` adds one to the count of the outcome that the AI player's label shows. Two
candidates give the counts a meaning. Each is a statement of its own:

- `laplaceCode`: the predictive (h + α)/(h + t + α + β) with pseudo-counts α, β > 0, Laplace's
  rule for α = β = 1. It is the predictive of a Beta(α, β) prior over a continuous parameter.
  That exactness is an integral identity over ℝ and is not stated in the finite layer
  (Section 7.2, M2).
- `gridCode`: the predictive under the exact posterior over a finite list of hypotheses with
  prior weights. On `coinModel`, the exact filter of task 2.5 has, at r's move after a record,
  the credence `gridPosterior` of the counts of that record (`gridPosterior_eq_filter`, statement
  for task 5.4). So the counts are a sufficient statistic of the exact filter, and `gridCode` is
  exact against the posterior.

`laplace_ne_gridPredictive` gives a grid prior for which the two predictives differ. So the
Laplace meaning is not the exact posterior predictive of a finite set of hypotheses. Variational
updates are allowed by Section 5.11, and the theorems specific to Bayesian updating do not cover
them; none is in this step.

### 3.3 Finiteness of reachable codes

- **Generic.** `reachableCodes` folds the update over the records of `ownPoints`. Every code
  reached from x₀ is in this finite list (`code_mem_reachableCodes`, from `eq_foldl` and
  `bayesFilter_mem_reachable`'s argument).
- **Counts.** The counts of every record of length at most N lie in `countsUpTo N`, which has
  (N + 1)(N + 2)/2 entries, against up to 2ᴺ records. Proved. On `Ex.ladder` this is the number
  of reachable beliefs too: the belief is a function of the counts.

### 3.4 The order on codes that evaluations of inner models assume (task 5.4; register HX-4)

A code's model may contain other AI players whose behaviour the model derives from their codes,
for example its model of another robot's model (Section 5.10, level-k reasoning). An evaluation
of inner models is a function on codes defined through the values at the codes that a code's
model refers to. `NestedSpec` takes a depth `depth : C → ℕ` and an evaluation
`eval : C → (C → β) → β`, with locality `RankLocal depth eval`: eval reads values only at codes
of lower depth. The value is `rankFix depth eval bot`. Its defining equation and uniqueness are
the core's `rankFix_eq` and `rankFix_unique`, so no new recursion is needed. The depth is the
form of the "well-founded order on codes" of HX-4 that the core's recursion takes (Section 7.3,
item 7). A self-referent code, whose evaluation reads its own value, has no depth with
`RankLocal` (`not_local_of_selfReferent`). A fixed-point construction for it is separate and
marked as such (Section 5.11), and is not in this step. The example `levelK` computes level-0 to
level-3 policies in a 2 × 2 game by the kernel.

---

## 4. Task 2.10: an embedded AI player

### 4.1 The toy reality

The analyst's finest model in the toy (Section 5.10). Movers: nature and the sensor (kind
chance), the human h and the AI player r (kind player). One round: r acts, a toss follows with
probability of heads given by the hidden ϑ, then the sensor shows the toss correctly with
probability 4/5. The round ends with the sensor's move (a waypoint). At the start nature draws ϑ
(fair or biased; prior 1/2 each), and h allows r to bet or forbids it. Two rounds. r's menu is
{bet heads, bet tails, pass} if allowed and {pass} otherwise. So h's choice restricts
availability through a state component that shows in r's label (the commitment device of L3).
The score counts won bets minus lost ones.

The components are functions on the states: `sensor`, `mem` (r's record) and `code` (counts of
sensor readings). They are written at the landings of r's moves (perception and model updating
in the landing kernels, Section 5.10): `mem_follows` and `code_follows`. The information states
are states, as in `SafeAgents/Examples/Toy.lean`. r's information state is the state with ϑ, the
toss and the score blanked, that is h's permission, the round, the sensor reading, the record
and the code. h sees its own choice and the round. The states hold lists, so there is no
enumeration and `wfB` does not apply (L13). `reality_wf` is proved by hand, and its length is
recorded (L2).

### 4.2 The decision procedure as the AI player's policy

`proc tie` reads the sensor reading, the record and the code. It computes, in the model that the
code means (`laplaceCode`: a one-toss model with the predictive of the counts updated by the
current reading), the expected gain of each action, by that model's table or as the mean over
the AI player's belief in it (`atBelief`, ruling 23). It puts its weight on the actions of
largest value according to the tie rule `tie`, a parameter (D10). The analyst does not need it to
be optimal in reality (Section 5.10, Consequences). In reality its estimate differs from the true
odds, because reality's ϑ is fixed and the code's model averages over it; measuring that gap is
the interpretation map's work (Stage 8, Section 8).

- As a **state policy**, `procPolicy tie` is `proc` at r's moves and anything given elsewhere. It
  reads only the three components (`ReadsComponents`, `procPolicy_reads`). In `reality` this is
  the same as reading r's information state (`readsComponents_iff_readsInfo`; L11: "a
  state-dependent rule is a profile only if it depends on the state through the information
  map"). (S4) of `Trial/Power/Shape.lean` shows a rule that reads more and is no profile.
- As a **profile**, `procProfile tie` is the procedure at r's labels; its lift is `procPolicy` at
  r's moves.
- **Closing.** `reality.closeWith own (procProfile tie) τ` with own = {r} and h believed with τ.
  For the analyst the own movers are those whose policies the analyst varies (decision 13, Open
  paragraph on ruling 17, working default). Reopening varies r's policy.

### 4.3 Reopening the choice for a counterfactual

Closing plugs r's procedure in as its policy. The form itself is unchanged: `reality` takes no
procedure as an argument, and r's events keep their menus (Section 5.10). So the choice can be
opened again (glossary "Closing a model") in four ways, each a statement of its own:

1. **A hypothetical policy** (decision 13): `σ.update r σ'`, with the core's deviation lemma
   `step_update`. The memory and code updates stay, since they are part of the dynamics (Section
   5.10; working default, Section 7.1). The counterfactual is "r acts otherwise and perceives and
   learns as before".
2. **One move reopened**: `cfValue σ x e y a` is the land-stage value of the linear recursion at
   (x; e, y, a): r chooses a at this move and its procedure acts at later moves, reading a memory
   that has recorded a. `reopen_eq`: the value is the expectation of `cfValue` under the draw and
   the procedure's law (from `Staged.value_eq`, proved). The example compares this one-shot
   counterfactual with the hypothetical policy "always a".
3. **Opened in the recursion**: `withChoice` over r with `max` (and `min`) gives the state-wise
   best (worst) value. r does not observe ϑ, so this is a ceiling, not the optimum over policies
   that read r's information (D11; `value_le_reopenMax`, as `autoStaged_le_autoOpt` of the
   steerability trial).
4. **The unfolding of task 2.3**: `treeView reality opened π x₀` with r opened makes r's moves
   decision nodes labelled by (e, info r y). Its information sets are those of the AI player with
   its memory and code. The view reads no part of π at r's labels (`treeView_update_opened`).
   Responsibility then takes minima and maxima over r's alternatives, and the procedure enters
   only where r is closed (a chance node with its law). The label condition for r holds by
   construction, since r's label contains its record (`reality_noAbsentMindedness`, by the
   kernel). This is the hypothesis under which task 2.3 proved its view well formed against the
   library's own trees, without perfect recall (`treeView_wf` in `Trial/Resp/Unfold.lean`, done
   on 18 December). The statement is written against `Trial/CoreSketch/Views.lean`, which has the
   same definitions and does not import the responsibility library. So `Trial/Mind/` builds
   without the library. Restating it for `SafeAgents.Resp.treeView` and evaluating degrees on the
   toy is left to the main session (Section 7.3, item 12).

---

## 5. Building blocks, locality and the tests of L2, L3, L6, L12 and L14

| Object | Built from | Recursion, locality | What would be a finding |
|---|---|---|---|
| `withRecord` | `GameSig` (a structure update with a new decidable equality, as `withMemory`), `FinDist.map`, `Move` | none | a clause of `WF` that does not transfer (not expected) |
| `ComponentFollows`, `eq_foldl` | `IsHistory`, `ownRecord`, `labelOf` | induction on the history | none expected |
| `recordJoint`, `labelJoint` | `pathLawFrom`, `FinDist.expect`, `Meas.pure` | none (the list as reference) | none |
| `occStaged`, `nextOwnStaged` | a generic `Staged` with values in `Meas K X`, `Meas K (S.E × X)` | local given `σ.OnMenu G`; defining equation and uniqueness from `Staged.value_eq`, `value_unique` | an agreement with the path law that needs a law of the path law beyond the list: the trigger of L14 |
| `occAt`, `nextOwnAt` | the same with values in K | local; equal to the measure-valued values read at one point (`Staged.value_map`); table evaluator `Staged.table_eq` | none |
| `fwdMass`, `bayesFilter` | `Meas.bind`, `Meas.map`, `Finsupp.filter`, `nextOwn`, `FinDist.toFinsupp` of the landing law | recursion on the record (a list), not on the rank | none |
| `fwdOn` | lists of candidate states, `nextOwnAt` | recursion on the record | a cover check that cannot be decided on the listed states |
| `reachableBeliefs`, `reachableCodes` | `histories`, `mem_histories`, `isHistory_length_le` | none | none |
| `NestedSpec.value` | `rankFix`, `RankLocal`, `rankFix_eq`, `rankFix_unique` | local by hypothesis | none |
| `procPolicy`, `closed` | `StatePolicy`, `lift`, `closeWith`, `ReadsInfo` | none | a procedure that is a profile only with a case split on the information type |
| `cfValue`, `reopenMax` | `Staged.linear`, `withChoice`, `withChoice_local` | local | none |
| `treeView_update_opened` | `treeView`, `unfold` of `Views.lean` | induction on the fuel | if the view read a closed mover's policy where r is opened |

**L2 (optional components; states that are lists).** Memory, sensor and code are functions on the
states, with `ComponentFollows` as their named property; nothing is a field of a fixed record of
the framework. The record augmentation has list states; its well-formedness is proved once from
G's (`withRecord_wf`), not checked. The toy reality's is proved by hand, since `wfB` needs an
enumeration of the state type (L13) and the core has no check of `WF` on the listed reachable
states. Phase 2 records the length of `reality_wf`. A long proof is a finding for L2: a check of
well-formedness on the reachable states from x₀ would be a new named predicate of the core.

**L3 (beliefs and memory without case splits on the action type).** The memory is written by the
landing (route M), so the action type carries no memory. The information type carries it: in
`withRecord` every mover's information state is paired with a record (empty outside `who`), so
nothing is split on the mover. In the toy the information states are states, so h's and r's
policies read one type without a sum. Phase 2 counts the statements with a case split or an
injection on the action type or the information type. The test passes if there are no more than a
few.

**L6.** The belief is the meaning of the record (`bayesFilter`) and of an index into the
reachable beliefs. A code is a label with a meaning map into models.

**L12.** `occStaged`, `nextOwnStaged`, `withChoice` over r and the linear value of the toy are
local stage operators.

**L14.** Section 2.7.

---

## 6. Scalars

- **Over a semiring** (no division, no order): `withRecord`, `ComponentFollows`, `recordJoint`,
  `labelJoint`, `occStaged`, `occAt`, `nextOwn`, `nextOwnAt`, `fwdMass`, `ownWeight`, `fwdOn`,
  `NestedSpec`, and the statement `fwdMass_eq_recordJoint`. Task 2.9 measured that kernel
  evaluation over a generic `[Field K]` instantiated at ℚ is far slower than over
  `[Semiring K]` (plan L1, result). So the computing forms ask for a semiring, and the division
  comes last.
- **Over the generic ordered field K**: `belief`, `bayesFilter`, `IsPosterior` with
  `isPosterior_belief` (non-negativity gives zero mass only for the zero measure), the posterior
  statements, `credence`, `credal`, `laplace`, `gridPosterior`, `gridPredictive`, the toy's
  definitions.
- **Over ℚ**: the examples, by the kernel. Transfer lemmas from ℚ to K are not needed, because
  every general statement is made over K.
- **Over ℝ**: nothing in this step. The exactness of the Laplace meaning against a Beta prior
  needs integrals (Section 7.2, M2).
- Values in `Meas K X` are noncomputable (`Finsupp`; the scratch check needed `noncomputable` for
  `nextOwnStaged`, as `nextWaypointAt` has). The examples therefore evaluate the scalar forms at
  listed points.

---

## 7. Open points

### 7.1 Open points with a working default (the step uses the default)

| Point | Working default | Source |
|---|---|---|
| The exact belief and r's own policy | defined relative to a full state policy; independence of r's own policy and dependence on the information state alone under recall of own play, as a named hypothesis (`PerfectRecall`) | question C19; decision 4, amendment; register ST-14 |
| What r perceives; when its memory is written | its information state at its own moves; the memory is the record of its own (label, action) pairs, written at the landings of its moves | decision 12; glossary "Information map", "Perfect recall" (reading) |
| The belief at a label whose label recurs | the label condition (or recall) as a hypothesis of the statements on the belief at a label; recurring labels are outside, as for the extensive-form view | glossary "Belief"; D8 (reading by analogy) |
| Hypotheses ϑ | an initial chance move (with a prior) or ambiguity move (a credal list over resolutions, prior by prior) at x₀; ϑ a component kept afterwards | decision 4; glossary "Filter"; L10 |
| Where the belief and the memory live | the belief beside the AI player's own model, as the meaning of the record; memory and code as components of the analyst's model or of an augmented model | ruling 23; Section 5.10; rulings 9, 25 (reading of Section 5.7, Section 2.1) |
| A decision rule with memory | a policy plus a memory update written by the landing (route M); route A is not used | question C26; decision 13, amendment |
| The meaning of a code | single-level forms; hierarchies wait for Stage 6 | Section 5.11; rulings 11, 13 to 16; decision 14 |
| Nesting of codes | a well-founded order as the standing hypothesis; self-reference separate and marked | register HX-4; Section 5.11 |
| The analyst's own movers in reality | those whose policies the analyst varies: r | decision 13, Open paragraph (ruling 17), working default |
| What reopening varies | r's policy only; its memory and code updates stay, as part of the dynamics | Section 5.10 (reading) |
| Ties in the procedure | the tie rule is a parameter of the procedure | question D10 |
| The state-wise optimum over r's actions | a ceiling where r does not observe the state | question D11 |
| Ambiguity resolved per true state | `AmbiguityObservesState` as a hypothesis of the statements on ambiguity | L10; question B6 |
| No rule for ambiguity in a procedure | the toy's procedure meets no ambiguity (ϑ is drawn by chance) | ruling 24 |

### 7.2 Questions without a working default (rule 36)

None blocks this step: every statement either does not depend on the answer or carries a
hypothesis under which the options agree.

- **M1 (question C34). L9: the exact belief after an observation history of probability zero.** The
  plan marks L9 open: "propose options in Stage 2 and ask the user". The options are those of L9:
  (a) beliefs only at positive probability; (b) a default belief; (c) no convention, a predicate "is
  a posterior" in product form, true at mass zero; (d) a conditional probability system. The step's
  finding: under (c) the filter theorem holds without a hypothesis on the mass, and (a) follows as a
  corollary. (b) would make a statement depend on the chosen default belief. (d) needs conditional
  probabilities given events of probability zero, which the path law does not provide. *Proposal, to
  be put to the user with C19 at Checkpoint 2 (as C19's default says):* (c) as the form of every
  statement, (a) as its corollaries, (b) and (d) not in the finite layer.
- **M2 (question C35). Is the exactness of Dirichlet counts against a continuous prior to become a
  theorem, and where?** The plan names "Dirichlet counts" as the example of a learning update (task
  2.6). Over a finite list of hypotheses the counts are exact (Section 3.2). Against a Beta or
  Dirichlet prior on a continuous parameter, the Laplace predictive is exact by an integral identity
  over ℝ, which the finite layer cannot state. Options: a theorem over ℝ in task 5.4 (if Mathlib's
  Beta integrals suffice); in the measurable layer (Stage 7); motivation only. The step states the
  finite-grid statement and leaves this out.

### 7.3 Choices to revisit (made by this note for the trial; easy to reverse)

1. The namespace `SafeAgents` with `EventGameForm.` prefixes; the examples in `SafeAgents.Mind`.
2. `withRecord` for a set of movers, with one record for all of them and each information state
   holding its own entries. The alternatives are one record per mover in the state, or a record
   for one mover only.
3. The record entries are the core's `(S.Label × S.A)` (the shape of `ownRecord`), not the
   sensor readings alone.
4. The belief is over the pre-event states of r's moves. A belief over source states, or between
   r's moves (after the landing of its move: the predicted law), would be a statement of its own.
5. The belief at a label in the occurrence form (`labelJoint`). A first-occurrence form agrees
   with it under the label condition and is not written.
6. The computing forms at one target state with values in K (`occAt`, `nextOwnAt`, `fwdOn`),
   rather than list-valued copies with `FinDist.normal`. Task 2.9 found that a list-valued table
   needs a check that reads entries of zero weight too (`notes/two-level-models.md`, Section 8,
   item 4).
7. The well-founded order on codes as a depth in ℕ, so that the core's `rankFix` applies. A
   general well-founded relation (`WellFounded.fix`) would be a statement of its own.
8. Codes mean event game forms only, without the weight Ψ (`WorldModel`) and without the record
   of the other players (`HumanModel`). This keeps `Models/Agents` on `Core/Fin` alone.
9. Counts for two outcomes (`ℕ × ℕ`) in phase 2; counts over `Fin n` later.
10. The toy's information states are states, with blanked components (the pattern of
    `Examples/Toy.lean`), rather than a sum type of information states.
11. The procedure in the toy evaluates its own model at the start state of that model with the
    current reading folded into the counts. A belief over the model's states (`atBelief`) is used
    if the model has more than one start state.
12. The link to task 2.3 is written against `Trial/CoreSketch/Views.lean`, not against
    `Trial/Resp/Unfold.lean`, so that `Trial/Mind/` does not import the responsibility
    library.

---

## 8. What is not in this step

- **Stage 5's proofs:** `fwdMass_eq_recordJoint` and `labelJoint_eq_recordJoint` (task 5.2);
  `gridPosterior_eq_filter` (task 5.4). The augmentation as a definition of the library, and the
  Markov property of the augmented state (task 5.1): `withRecord` is a candidate for it, and
  `augment` of task 2.16 is a second candidate. The partially observed decision problem of the AI
  player and the assistance-game example (tasks 2.4 and 5.3). Several AI players with messages
  (task 5.5; question C20): `withRecord` for a set of movers prepares it. Capabilities computed
  per ϑ, and the "shared" case of question C18 (task 5.6). The dilation pitfall of credal
  updating (Checkpoint 5).
- **The alternative memory** written at every move from the information state at the landing
  (Section 2.2). This is also where question C32 (the aspiration across unobserved moves) would
  get an answer; the step proposes none.
- **Stage 8:** interpretation maps from reality's states to the states of the AI player's model,
  exactness when they commute with the dynamics, and a misspecification bound (task 8.2); several
  AI players with a shared objective (task 8.3); decision 13 revisited (task 8.4). An analyst who
  is unsure of an AI player's program (Section 5.10, "possibly uncertain to the analyst") could
  draw the code by an initial chance or ambiguity move, as ϑ is drawn. This is not written.
- Self-referent codes as a fixed-point construction; variational updates; codes that mean
  hierarchical models (Stage 6); the measurable part of `Models/Agents` (Stage 7); active
  inference (task 2.7).
- Any change of the core or of another trial file. The entries in `Trial/README.md`, `NAMES.md`
  and the audit are the main session's.

**Size of phase 2 (estimate).** `Belief.lean`: about 50 declarations and 700 to 900 lines. Most
of the proof effort goes into `withRecord_wf`, `withRecord_perfectRecall`, `eq_foldl`,
`occ_eq_labelJoint` and the ladder example. `Code.lean`: about 30 declarations and 350 to 500
lines. `Embedded.lean`: about 35 declarations and 500 to 700 lines, mostly the toy's data,
`reality_wf` by hand and the examples. In all about 1,600 to 2,100 lines with five statements
left `sorry`. That is three working runs of an agent, one per file, in the order Belief, Code,
Embedded. Two risks: the kernel time of `Ex.ladder` at n ≈ 20 (n is lowered if needed, and the
value recorded), and the length of `reality_wf`.

---

## 9. Findings for the note of Checkpoint 2

1. **Plan Section 5.7 and ruling 23.** "The memory or belief m_r of an AI player is a component
   of x" holds for the analyst's model and for an augmented model. In the AI player's own model the
   belief stays beside the model, as the meaning of the record (ruling 23; P5 of ruling 32). The
   sentence needs this qualification at the next correction of the plan (Section 2.1).
2. **`augment` does not serve for beliefs.** The memory of `EventGameForm.augment` (task 2.16) is
   not in the information states. The record augmentation needs a signature whose information
   states carry records, `GameSig.withRecord`, analogous to `withMemoryFor` for actions. No core
   change is needed. A scratch file outside the repository compiled `withRecord` and
   `nextOwnStaged` with the proof that its step does not read r's own policy; it needed
   `@[reducible]` on the signature, or instance resolution fails on the signature's fields. Task
   5.1 has two augmentations to compare.
3. **C19, refined.** The record filter never reads r's own policy, so given the record the
   posterior is independent of it without any hypothesis of recall. Recall of own play is what
   makes the information state fix the record (Section 2.5). This agrees with decision 4's
   amendment and says where its hypothesis enters.
4. **The core's `PerfectRecall` covers all moves of the mover,** forced moves included, while the
   glossary and D8 say "at the agent's decision points", which the tree view takes as moves with
   at least two actions. For the filter the core's form is the right one, since forced own moves
   are perceived and recorded. It implies the label condition for the mover at all its moves
   (`PerfectRecall.nodup_labels`). The wording in the glossary or the docstring may need aligning
   (D8).
5. **L14, expected.** The path-level quantities of task 2.5 are local staged recursions on states,
   related to the list path law by induction on the fuel. If phase 2 confirms this, L14's trigger
   does not occur for task 2.5 (Section 2.7).
6. **L2.** For models whose states hold lists, well-formedness is either transferred along a
   construction (`withRecord_wf`) or proved by hand. The core has no check of `WF` on the
   reachable states, and `wfB` needs an enumeration of the state type. Phase 2 measures the cost of
   the proof by hand (Section 5).

---

## 10. Result (18 December 2026)

Phase 2 wrote the three trial files in the order of Section 1. Each was checked with
`scripts/check.sh` and built as a module before the next imported it. The core and the other
trial files are unchanged. No axiom is added and `autoImplicit` stays off.

### 10.1 Files, sizes and `sorry`

| File | Lines | `sorry` (each marked with its task) | Check (time; memory above the imports) |
|---|---|---|---|
| `Trial/Mind/Belief.lean` | 1278 | `fwdMass_eq_recordJoint`, `labelJoint_eq_recordJoint` (task 5.2) | 36 s; about 1 GB |
| `Trial/Mind/Code.lean` | 423 | `gridPosterior_eq_filter` (task 5.4) | 5 s; negligible |
| `Trial/Mind/Embedded.lean` | 675 | none | 20 s; about 0.4 GB |

In all 2,376 lines with three statements left `sorry`. Section 8 estimated 1,600 to 2,100 lines
with five. Two of the three statements are checked on an instance by the kernel: the statement
`fwdMass_eq_recordJoint` at all 72 states of `Mind.TwoStep` (`fwd_eq_recordJoint_here`), and
`gridPosterior_eq_filter` on a two-hypothesis coin (`grid_eq_filter_here`: 8/17 and 9/17).
`labelJoint_eq_recordJoint` is not checked on an instance. Imports:
`Belief.lean` imports `SafeAgents.Core.Fin` only; `Code.lean` imports `Belief.lean`;
`Embedded.lean` imports `Code.lean` and `Trial/CoreSketch/Views.lean`.

### 10.2 The tests

| Test | Verdict | Evidence |
|---|---|---|
| L14 | passes; the trigger does not occur | `linear_value_eq_pathLaw` (proved by induction on the fuel): the value of every linear staged recursion with factor 1 and continuation 0 is the expectation, under the list path law, of the sum of its contributions, for a well-formed model and a policy legal at the draws (scope corrected on 19 December 2026). Hence `occ_eq_labelJoint` and `occAt_eq`. No path law on the reference layer is needed. `Mind.Ladder` at N = 20: the joint law at the label after 7 heads in 20 tosses, `ladder_biased` and `ladder_fair` (the closed forms with `Nat.choose 20 7 = 77520`), by the table evaluator over a generated list of states, while the path law has 2 · 2²⁰ histories |
| L2 | passes | Memory, sensor and code are functions on the states with `ComponentFollows` (`mem_follows`, `code_follows`). `withRecord_wf` is proved by transfer, with no check. The toy's `reality_wf` is proved by hand: about 100 lines (lines 285 to 383 of `Embedded.lean`, with the helpers `pre_charges`, `land_cases`, `rank_eq`, `reality_rankLaw`, `menu_ok'`) for five event types, almost all of it the case analysis of the draw and landing kernels |
| L3 | passes | No statement splits cases on the action type or on the information type. One action type `Mind.Act` serves the bet model and the toy; the toy's information states are states with blanked components. One statement uses the injectivity of the state constructor on information states: `readsComponents_iff_readsInfo` |
| L6 | passes | The belief is the meaning of the record (`bayesFilter`), with a finite list of reachable beliefs (`bayesFilter_mem_reachable`). A code is a label with a meaning map (`CodeSpec`, `laplaceCode`, `gridCode`, `packCode`). In the toy, record and code are folds over `r`'s own record (`mem_eq_foldl`, `code_eq_foldl`) |
| L12 | passes | `occStaged_local`, `occAtStaged_local`, `nextOwnStaged_local`, `NestedSpec.value_eq` under `Local` (`levelK_local`); the toy's value is `Staged.linear`, and `reopen_eq` uses `Staged.linear_local` |

### 10.3 Proved statements

- **Belief.lean.** The record augmentation: `withRecord_menuAt`, `withRecord_infoAt`,
  `withRecord_isTerminal`, `withRecord_isMove`, `withRecord_rankLaw`, `withRecord_wf`,
  `withRecord_perfectRecall`. Histories and recall: `isHistory_append`, `isHistory_snoc`,
  `ownRecord_cons`, `ownRecord_append`, `PerfectRecall.label_ne`,
  `PerfectRecall.noAbsentMindedness`. Components: `ComponentFollows.eq_foldl`, `eq_foldl_at`. L14:
  `linear_value_moveLaw`, `linear_value_eq_pathLaw`, `occStaged_local`, `occ_eq_labelJoint`,
  `occAtStaged_local`, `occAt_eq`, `labelJoint_info`. Posteriors: `isPosterior_smul`,
  `isPosterior_belief`, `IsPosterior.eq_belief`. The filter: `nextOwnStaged_local`, `nextOwn_eq`,
  `nextOwn_update`, `nextOwnList_toFinsupp`, `fwdMass_update`, `fwdList_toFinsupp`,
  `bayesFilter_update` (no hypothesis of recall), `bayesFilter_apply`, `recordJoint_nonneg`,
  `recordJoint_apply`; from the two `sorry` statements: `bayesFilter_isPosterior`,
  `belief_eq_bayesFilter`, `credal_isPosterior`. Reachable beliefs: `mem_ownPoints`,
  `bayesFilter_mem_reachable`; `DrawsHypothesis.const`.
- **Code.lean.** `mem_countsUpTo`, `countsUpTo_length` (2 · length = (N + 1)(N + 2)),
  `coinUpd_foldl_sum`, `countUpd_mem`, `code_mem_reachableCodes`, `NestedSpec.value_eq`,
  `value_unique`, `not_local_of_selfReferent`, `levelK_local`, `laplace_ne_gridPredictive`.
- **Embedded.lean.** General: `EventGameForm.unfold_congr`, `treeView_update_opened` (the tree view
  does not read the profile at an opened mover), `Mind.linear_le_withChoice_max` (the state-wise
  optimum over a mover's actions bounds the linear value under every policy legal at the draws;
  D11). The toy: `reality_wf`, `reality_rankLaw`, `mem_follows`, `code_follows`, `mem_eq_foldl`,
  `code_eq_foldl`, `proc_meaning`, `procPolicy_reads`, `readsComponents_iff_readsInfo`,
  `lift_procProfile`, `procProfile_legal`, `hAllow_legal`, `closed_legal`, `reopen_eq`,
  `value_le_reopenMax`, `toy_treeView_update`, and by the kernel `reality_noAbsentMindedness`
  (from the start state).
- **Examples over ℚ, by the kernel.** `Ladder` (above). `Forgetful`: under the own policies
  (1/2, 1/2) and (1, 0) the belief at the second label is (1/2, 1/2) and (1, 0)
  (`even_belief`, `left_belief`, `not_perfectRecall`); given the record the filter is 1 under
  both (`filter_record`). `TwoStep`: the filter 4/7, 3/7 (`filter_values`). Code: the bet model
  at 3/4 gives 1/2, −1/2, 0; `(countsUpTo 20).length = 231`; `levelK` levels 0 to 3 play 0, 1, 0,
  1. Toy: the closed value 13/40 (`closed_value`); the procedure bets heads at `r`'s first move
  and tails after the reading tails (`proc_first`, `proc_after_tails`); at the first move with the
  biased coin, heads, tails and pass are worth 13/20, −7/20 and 3/20 (`cf_first`); the policy
  "always pass" is worth 0 from the start and from that move (`pass_value`); the reopened optimum
  is 1/2 (`reopenMax_value`); `TreeViewWF` of `Views.lean` holds from `r`'s first move
  (`toy_treeViewWF`, with 7 labels and 144 leaves).

### 10.4 Deviations from Sections 1 to 7

1. **Computing forms (Section 1.1; Section 7.3, item 6).** `nextOwnAt` and `fwdOn`/`coversB` are
   replaced by list-valued forms, `nextOwnList` and `fwdList`, with unconditional agreement
   (`nextOwnList_toFinsupp`, `fwdList_toFinsupp`). The agreement goes through `toFinsupp`, which
   ignores entries of weight zero, so no cover check is needed.
2. **Recall (Section 1.1).** `PerfectRecall.record_unique` is not written: it is the core's
   definition of `PerfectRecall`. `PerfectRecall.nodup_labels` is written as
   `PerfectRecall.label_ne` and `PerfectRecall.noAbsentMindedness`.
3. `joint_info` is written for `labelJoint` only (`labelJoint_info`).
4. `ComponentFollows G r comp upd` has no `init` and no `x₀`. `eq_foldl` holds from every state,
   starting from the component's value there.
5. The argument order is `recordJoint G r σ x₀ rec l`. `fwdInit` is part of `fwdGo`.
6. **L14 (Section 2.7, item 2).** The agreement of `nextOwn` with the law of `r`'s first move
   under the path law is not written. The agreement for the belief at a label is the generic
   `linear_value_eq_pathLaw`.
7. **Examples (Section 2.8).** They are in `Mind.Ladder`, `Mind.Forgetful` and `Mind.TwoStep`.
   `Forgetful` compares the record filter under the two policies without applying `withRecord`.
   `TwoStep` checks the statement `fwdMass_eq_recordJoint` at every state, not the comparison
   with `occAt`.
8. **Code.lean (Section 1.2).** The one-toss bet model that counts mean (`betModel`, `betScore`,
   `betPol`, `betValue`) and the shared action type `Mind.Act` are defined in `Code.lean`.
   `gridPosterior` takes a list of pairs (probability of heads, prior weight), and
   `coinModel hyps N` takes the same list. `foldl_coinUpd_mem` is written as
   `coinUpd_foldl_sum` and `countUpd_mem`. `levelK` is an anti-coordination game with pure levels.
9. **Embedded.lean (Section 1.3 and Section 4).**
   - The declarations are under `Mind.Toy`, and the actions are `Mind.Act`, not `Mind.Ac`.
   - The state has no score component: the gain is the contribution `gain` of the moves to the
     linear recursion. It has a phase and the bet. The sensor component is the field `reading`.
   - `r`'s information state keeps the permission, the reading, the record and the code, and
     blanks the round. The round is the length of the record.
   - `Mind.value` is `toyStaged` and `toyValue`, without a table: the kernel evaluates
     `Staged.value` directly.
   - The procedure evaluates the model of its code at that model's start state
     (Section 7.3, item 11). So `Trial/Models/Inputs.lean` (`atBelief`) is not imported.
   - `reopenMax` uses `max` only. `hypValue` is defined without the core's `step_update`.
   - `treeView_update_opened` is stated for every form and every opened mover
     (`toy_treeView_update` for the toy).
   - Added: `linear_le_withChoice_max`, `mem_eq_foldl`, `code_eq_foldl`, `proc_meaning`,
     `procProfile_legal`, `hAllow`, `hAllow_legal`, `closed_legal`, `toy_treeViewWF`.
10. **Scalars (Section 6).** The toy's definitions ask for `[Semiring K] [Inv K]`, or
    `[Ring K] [Inv K] [LinearOrder K]` where the procedure compares values. Its laws are proved
    over the ordered field K.
11. **Working defaults taken for the toy (Section 7.1, rows "Ties" and "The analyst's own
    movers").** The tie rule of the examples is `tieFirst` (the first of the best). `h` is
    believed and allows bets (`hAllow`). `r` is the analyst's own mover. The default of question
    D10 itself stays open.

### 10.5 Findings for Checkpoint 2

1. **L14 confirmed for task 2.5** (Section 9, item 5). The statement `linear_value_eq_pathLaw`
   relates every linear staged recursion with factor 1 and continuation 0 to the list path law,
   for a well-formed model and a policy legal at the draws, and is a candidate for the core. (Scope
   corrected on 19 December 2026 at the claims audit of Checkpoint 2; it said "general".)
2. **C19 confirmed** (Section 9, item 3). `bayesFilter_update` holds with no hypothesis of
   recall. In `Forgetful`, the belief at a label depends on `r`'s own policy without recall, and
   the record filter does not.
3. **L2, measured.** For the toy, well-formedness by hand takes about 100 lines for five event
   types. Their length grows with the number of event types and branches of the kernels, not with
   the number of states. The core has no check of `WF` on a listed set of reachable states;
   `wfB` needs an enumeration of the state type.
4. **D11 on the toy.** The closed value is 13/40, while the state-wise optimum over `r`'s actions
   is 1/2. The optimum reads the hidden coin, which `r` does not see, so it is a ceiling
   (`value_le_reopenMax`, proved for every form as `linear_le_withChoice_max`).
5. **Two counterfactuals of Section 4.3 differ on the toy.** Passing once at `r`'s first move is
   worth 3/20. The hypothetical policy "always pass" is worth 0 from the same move. After a
   single pass, `r`'s later moves read a record that has recorded the pass, and `r` still bets
   in the second round.
6. **D10 on the toy.** At `r`'s first move the code means the Laplace predictive 1/2, and all
   three actions have value 0 there. So the first bet is decided by the tie rule alone
   (`proc_first`), and 13/40 is the closed value under `tieFirst`.
7. **Kernel limit of the tree view.** From `r`'s first move the kernel checks `TreeViewWF`
   (`toy_treeViewWF`). From the start state it does not finish `occLabels` or `treeView`:
   `decide +kernel` fails to reduce. The concatenation of the 1,670 decision labels of the
   histories reduces, and `List.dedup` reduces on short lists. The cause is not identified.
   Compiled evaluation (`#eval`, not a theorem) gives 8 labels, 320 leaves and `wfB = true` from
   the start state. `reality_noAbsentMindedness` from the start state is checked by the kernel in
   about 1.5 s. This matters for task 2.3's view on models with more histories than the toy.
8. **L11 on the toy.** With information states as blanked states (Section 7.3, item 10), reading
   the components is reading `r`'s information state (`readsComponents_iff_readsInfo`). So the
   procedure is a profile entry without a case split, and `closeWith` plugs it in
   (`closed_legal`).

### 10.6 Open, for the main session

- Restating `treeView_update_opened` for `SafeAgents.Resp.treeView` and evaluating degrees on the
  toy (Section 7.3, item 12). The kernel limit of 10.5, item 7, applies from the start state.
- Entries in `Trial/README.md`, `NAMES.md` and the audit (Section 8).
- None of the points needs a decision before task 2.11 or Checkpoint 2. Questions C34 and C35
  are unchanged.

**Main session, at the review (18 December 2026).** The three statements left `sorry`
(`fwdMass_eq_recordJoint`, `labelJoint_eq_recordJoint`, `gridPosterior_eq_filter`), and the three
theorems proved from them (`bayesFilter_isPosterior`, `belief_eq_bayesFilter`,
`credal_isPosterior`), were moved unchanged to `Trial/Mind/Open.lean` (113 lines), which imports
`Code.lean` and which nothing imports. `Belief.lean` (now 1,222 lines), `Code.lean` (409) and
`Embedded.lean` (675) have no `sorry` and are in the audit (`Audit/Sketch.lean`); no other
declaration read the moved ones. The headers of `Belief.lean` and `Code.lean` say where the
statements are. The filter theorem in form (c) of question C34 is therefore, for now, a statement
of `Open.lean`; what is proved without it is that the filter does not read `r`'s own policy
(`bayesFilter_update`) and that it is checked at every state of `Mind.TwoStep`.
