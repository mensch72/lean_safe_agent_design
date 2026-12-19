# Checkpoint 2: trial definitions and design counterexamples

*Written on 18 and 19 December 2026, after the batch move of task 2.18 and the claims audit. The
text names declarations without their namespaces; Section 11 gives every full name with its file
and line.*

Stage 2 of the plan (Section 7.4, tasks 2.1 to 2.19) is finished up to this checkpoint, except
for the items marked open in Section 1. Work on Stage 3 starts after the user has answered the
questions of Section 7 and approved the freeze of the core interface (version 0.1).

## 1. The criteria of Checkpoint 2

| Criterion (plan Section 7.4, Checkpoint 2) | State |
|---|---|
| Every trial file typechecks against the unchanged core, or the core was changed once, in one batch, and everything was checked again | Two batches changed the core in Stage 2. First the batch that applied the model design (the rulings of 3 to 10 December 2026, started by the user's ruling 37; commits `82b17e1` and `38dbf6c` of 9 December, `0782ec7` (ruling 38) and `9601bae` (line lengths) of 10 December: laws of waiting times on moves, state and joint policies, legs of sequence goals); the trial files of tasks 2.1 and 2.14, written before it, were brought into line with it. Then the batch of ruling 48 (a general type of duration law, task 2.19 (a)), checked independently and in the library since 12 December 2026, before the trials of tasks 2.2 to 2.17. Since then `SafeAgents/Core/` is unchanged. The plan's wording of the criterion names only the batch of ruling 48. Every trial file typechecks against the core: `scripts/gate.sh`, GATE-OK on 19 December 2026 (1,498 `SafeAgents` declarations and 5,160 `Trial` declarations in the axiom audit, after tasks 2.18 and 2.19 (b)). The changes of the core that the trials call for are listed in Section 5 for a second batch; none is made. |
| The user has reviewed the statements of task 2.1 (b) to (e) | Awaited (the statements were sent on 12 December 2026). |
| The representation of domains is fixed by the criterion of question 13, and this note states the comparison | Section 6: applied as worded, the criterion gives the type. The counts were made by an agent and are not checked independently. |
| The batch move of task 2.18 | Done on 19 December 2026 (Section 2, item 2.18). |
| Claims audit (rule 34) | Section 8: done; the corrections are made. |
| Every awkward spot, and how it was resolved | Section 4. |
| The result of the test that task 0.5 named for each representation choice | Section 3. |
| Options for L9 | Section 7.1 (question C34, with C19). |
| The questions of class B are answered, except B1, B2 and B4 | Section 7.2: B3 waits for the user's answer to a proposal to move it to Stage 3; B8 has its default. |
| The user approves the freeze | Awaited. |

No trial work is open. Parts (c) and (d) of task 2.19 (the agreement with the synchronous product
at the ends of the rounds; the composition axioms on the product) belong before task 3.8.

## 2. What Stage 2 did, task by task

Names are given without their namespaces (the full names, with files and lines, are listed in
Section 11); files are under `Trial/` and in the axiom audit (only `propext`, `Classical.choice`,
`Quot.sound`) unless a file is said to hold statements without proof or to import such a file.
The proved statements cited from files outside the audit also use only these three axioms
(checked with `#print axioms` at the claims audit). Each item cites the note with the specification
and the result.

- **2.1 The power strand, statements only** (`notes/power-axiomatics.md`, Sections 6.1 to 6.5).
  (a) the data: `Trial/Power/Data.lean`, later the world model and the modeller's record of the
  other players (`Trial/Models/`); (b) the first domain both as a type (`SyncModel`) and as a
  predicate (`IsSync`), `Trial/Power/Sync.lean` (five statements without proof, the interpretation
  of the type, among them `SyncForm.toGame_wf`), `Waypoints.lean`; (c) the objects,
  `Trial/Power/Objects.lean` (no statement without proof, but it imports `Sync.lean`, so it is not
  in the audit); (d) the operations (adding a goal or a human, a delay, the product
  along a matching), `Trial/Power/Operations.lean`, with `IsSync.prod` proved and four statements
  left for task 3.8 (b); (e) the paper's axioms as compiled predicates, every reading its own
  predicate (kept privately until the user's review); (f) five shape tests,
  `Trial/Power/Shape.lean`, all passed against the core as it is, and the comparison of
  question 13 (Section 6).
- **2.2 Steerability** (`notes/steerability.md`): `Trial/Steer/Strategic.lean`, `Sequential.lean`.
  Goals that read actions are given by an automaton; the prevention capability is local for policies
  on the menu (`autoStaged_local`, `autoOpt_local`), and the worst-path product for a well-formed
  layered model (`worstPath_local`, `worstPathStaged_local`). The strand reads nothing of what task
  2.18 moved to `Power/Metrics`. 28 statements of the note are left for task 4.5.
- **2.3 Responsibility, both directions** (`notes/responsibility-bridge.md`, Section 10; ruling
  49): `Trial/Resp/Unfold.lean`, `Embed.lean`, `Examples.lean`, against the library itself, which
  is imported module by module and not changed. The unfolding, for the finite family of laws over a
  linearly ordered field, every opened set and start state: `treeView_noUnary` with no hypothesis;
  `treeView_leaves` for a profile on the menu; `treeView_terminal` and `treeView_posProb` for a
  well-formed model and a legal profile; `treeView_wf` for these under the label condition; none
  needs perfect recall. The embedding:
  `embed_wf`, `embed_noAbsentMindedness`, `embed_treeShaped`; the round trip gives the tree back
  up to renaming for well-formed trees with `PosProb` and `NoUnary` (`roundTrip_renaming`), and
  only for them (`roundTrip_needs`, for a legal profile). On the round trips of four library
  examples the degrees of variant 3 (`odquws`) and of variants 0 to 2 (`clbodm`, `lbods`,
  `quwods`) equal the tree's at every position, by the kernel over ℚ (`rt_Rb_odquws_i` and the
  like, in `Examples.lean`; not every variant on every tree); on the toy model's view variant 3
  forward depends on the opened movers (`Rf_odquws_h`).
- **2.5, 2.6, 2.10 The AI player's mind** (`notes/mind.md`, Section 10): `Trial/Mind/Belief.lean`,
  `Code.lean`, `Embedded.lean`; three statements for tasks 5.2 and 5.4, and three theorems that rest
  on them, are in `Trial/Mind/Open.lean`, which only the other `*Open.lean` files import. Memory is
  the record of the player's own labels and actions (`withRecord`); given the record the Bayes
  filter does not read the player's own policy, without a hypothesis of recall
  (`bayesFilter_update`); on an example without perfect recall the belief at a label reads the
  player's own policy (`even_belief`, `left_belief`, `not_perfectRecall`, namespace
  `Mind.Forgetful`). Codes with a meaning map, with finitely many reachable codes
  (`code_mem_reachableCodes`); on an example the Laplace predictive differs from that of a finite
  grid (1/2 against 5/8 before any toss, `laplace_ne_gridPredictive`). The embedded player's closed
  value is 13/40 (`closed_value`) against the reopened ceiling 1/2 (`reopenMax_value`; a ceiling in
  general by `linear_le_withChoice_max`).
- **2.8, 2.16 Aspiration** (`notes/aspiration.md`): `Trial/Aspiration/SetValued.lean`, `Rule.lean`.
  The set-valued recursion is local, with its equation and uniqueness, under the rank law
  (`stages_local`, `feas_eq`, `feas_unique`); over a linearly ordered field the feasibility sets are
  convex if the continuation sets are (`feas_convex`), not empty if the continuation sets and the
  free movers' menus are not (`feas_nonempty`), and sound for a policy legal at the draws
  (`linear_mem_feas`); the rule with memory and its invariant theorem (`value_mem`).
  `SetValued.lean` holds statements without proof; the cited ones are proved. 7 statements of the
  paper are left for task 9.2.
- **2.9, 2.13 Two-level models** (`notes/two-level-models.md`, Section 9):
  `Trial/Levels/Hierarchy.lean`, `Entity.lean` (no statement without proof, but it imports
  `Trial/Steer/Strategic.lean`, so it is not in the audit); one statement without proof in
  `Trial/Levels/MacroWeight.lean`. Elimination in two orders agrees under the rank law
  (`elimKernel_comm`, `elimConst_comm`, `elimination_comm`); elimination and exact lumping commute
  for a saturated eliminated set, under rank laws on both kernels (`elimKernel_lump`); the
  eliminated model is defined as an event game form (`macroForm`, with its closed kernel
  `macroForm_step`) over any type of laws with no wait, concatenation and mixture (`NoWait`,
  `WaitSummary`); it is well formed on the example (`coarse_wf`), and not shown in general.
  Realisability of a coarse player per reading (`RealisesOutcome`, `RealisableProfile`,
  `RealisableJoint`), and the reader `addWith`.
- **2.11 The measurable layer in signature** (`notes/measurable-layer.md`, Section 9):
  `Trial/Measurable/Signatures.lean`, with 14 statements without proof for tasks 7.1 and 7.2 (so
  not in the audit). Tests M1, M2 and M4 to M7 passed with the core unchanged (M6: the agreement
  statements elaborate; their proofs are among the open ones); M3 measured sixteen copied
  definitions (Section 4).
- **2.12, 2.17 Design counterexamples and a large model** (`notes/design-examples.md`, Section 8):
  `Trial/Examples/Design.lean`, `Grid.lean`. The counterexamples (a) to (d) and the three pitfalls
  over ℚ, with proofs; a grid of 2,440 states checks in about two minutes (Section 3, L15).
  The remedy (Section 9): `Trial/Eval/Layers.lean`, `Trial/Examples/GridLayers.lean`. A table by
  layers of the rank with a keyed trie per layer equals `tableValue` with no condition
  (`layerValue_eq_tableValue`); a check by a mask of keys equals `closedB` for an injective key
  (`closedKB_eq_closedB`), an exact check with no condition (`closedLB_eq_closedB`); a listing by
  layers evaluates in the kernel and passes `closedB` under the rank law for an injective key
  (`closedB_reachableLayers`; the exact listing under the rank law alone,
  `closedB_reachableLayersExact`). On the grid: check 7 s (before 38 s), table 30 s, listing 8 s.
- **2.14 A bridge into GameTheory** (3 December 2026): `Trial/GameTheoryBridge.lean`, one
  statement without proof.
- **2.15 Model revision at one blind spot** (`notes/model-revision.md`, Section 9):
  `Trial/Levels/Revision.lean`. The value of one resolution of a sub-model is one input of the
  replacement form (`subValue_eq_input`, `refined_eq_repl`); for well-formed forms with
  non-negative weights, factors and entry law, over an ordered semiring, the guarantee and the
  ceiling bound the refined value of every resolution legal at the draws (`readValue_bracket`), are
  exact without unresolved choices (`readValue_exact`), and on an example the guarantee is no input
  of the replacement form (`guar_not_input`).
- **2.19 (a) A general type of duration law** (ruling 48): the core batch of 12 December 2026
  (`notes/model-design.md`, Section 2.14).
- **2.19 (b) The parallel product** (ruling 47; `notes/parallel-product.md`, Section 7):
  `Trial/Power/Parallel.lean`; one statement in `Trial/Power/ParallelOpen.lean` (`par_split`,
  independence, checked on the example by `ex1_split`). Event types and actions are sums; the state
  holds the pending draw of the other component; a race of the drawn times with an order at ties; a
  guard on the pending draws (`parOK`); the information map is an argument (question C43). For any
  type of laws with no wait (`NoWait`) over a linearly ordered ring, states with decidable equality,
  and an information map that agrees with the components' (`ParInfoAgrees`): the product is well
  formed for well-formed components whose event times are read from the state, matched owners of the
  same kind and well-formed laws of the fixed durations, over an ordered ring (`par_wf`), has the
  rank law for components with the rank law (`par_rankLaw`, the sum of the ranks), keeps the time in
  the state (`par_timeInState`), has instant sub-moves if both components have
  (`par_instantSubmoves`), takes a component's law for a waypoint move of that component from a
  state where it is not behind (`par_hold_inl`, `par_hold_inr`), and its guard cuts no state
  reachable from a start with equal times (`par_reach_ok`, with `TimeInState`, `EventTimeAt` and
  `EventNotEarly` of both). On the example the order at ties changes a pair goal (1 against 1/2,
  `ex1_pairGoal`).
- **2.18 The batch move** (decision 17): `SafeAgents/Metrics/Goals.lean` is split into
  `SafeAgents/Models/Goals.lean` (goal labels and meaning maps) and `SafeAgents/Power/Metrics.lean`
  (`hit`, `gac` and the other first metrics, as candidates), with root files
  `SafeAgents/Models.lean` and `SafeAgents/Power.lean`; no statement changed and no rename; the
  layer rules are a source check (`scripts/check_sources.py`, check 4); the gate gave the same
  counts before and after.
- **2.4 Assistance games** (`notes/assistance.md`, Section 8): `Trial/Mind/Assist.lean`; two
  theorems resting on the statements of task 5.2 in `Trial/Mind/AssistOpen.lean`. Utility goals
  are a `GoalFamily` whose meaning carries the reward, the factor and the principal's own weight of
  each move (`UtilityMeaning`), with no volume; its computing form is a local linear staged
  recursion (`assistStaged_local`) and computes the assistance value over a commutative semiring
  (`utilValue_eq_staged`); a reach goal is the special case below the start state
  (`utilValue_ofReach`, `gac_eq_utilValue`); the belief about the utility does not read the AI
  player's own policy (`utilBelief_update`). On the example the principal's own discounting
  changes the assisting policy (`values_nine`, `values_same`).
- **2.7 Active inference** (`notes/active-inference.md`, Section 8): `Trial/Mind/Inference.lean`;
  one statement in `Trial/Mind/InferenceOpen.lean` (`sophFixed_eq_linear`, checked on the example by
  `sophFixed_eq_linear_start`). The observation model from the form (`obsLaw`, `predObs`), the
  update (`bayesFilter_snoc`), risk and ambiguity for a logarithm parameter (`efeCost`), the
  sophisticated recursion on records for any cost (`soph`), the classical EFE of a closed policy
  (`classicalEFE`); on the example the classical EFE is below the sophisticated (3 against 4,
  `classical_three`, `sophFixed_four`).

## 3. The tests of the representation choices (plan Section 6.2)

An item "fixed in Stage 0; tested by the trial definitions of Stage 2" stands unless its test
failed. "Passed" means that the trigger named by the test did not occur; "applies" means that it
did.

| Item | Test (plan Section 6.2) | Result | Verdict |
|---|---|---|---|
| L1 Finite distributions | a list copy whose agreement lemma is longer than about ten lines or needs a law (task 2.9); measures as components of states (task 2.4) | six list copies with agreement lemmas of 2 to 12 lines, one over ten (`macroForm_step`, 12), none needs a law; tasks 2.4 and 2.7 keep beliefs as functions of the record, never as components of states, and their list forms each have an agreement lemma | passed; core-design question 1 keeps its default |
| L2 States and carriers | a model with thousands of states whose well-formedness cannot be stated, proved or checked at acceptable cost | the grid (2,440 states) passes the check of the table (`Grid.closed`) and has the rank law (`Grid.rankLaw`); its well-formedness is neither proved nor checked (its states `ℕ × ℕ` have no enumeration for `wfB`); the toy reality of task 2.10 by hand in about 100 lines; the measurable image needs countable states (D6) | passed for the table; finding: no check of `WF` on a listed set of reachable states, so the well-formedness of a model with thousands of states is not checked at acceptable cost |
| L3 Actions and availability | injections or case splits on the action type in more than a few statements (tasks 2.4, 2.16) | `GameSig.withMemory` gives every move a memory, so a form with a chance draw is well formed only with one memory (`GameSig.withMemory_not_wf`); the variant for a set of movers serves; the mind trials need one injection; tasks 2.4 and 2.7 split no cases on the action or information type | applies to `withMemory`; change for the second batch (Section 5) |
| L4 Rates and kernels (as amended: `pre` and `hold`) | a rate that changes the support; the measurable layer cannot share the shape (task 2.11) | the measurable layer shares it in part: `pre` is the image of κ, `hold` its conditional law; the pair is the counterpart of κ only with `DrawOnly` (C37) | passed in part; questions C37, C38 |
| L5 Values | a metric of Stage 2 that is not V = c + KV with a rank law | the shape tests are staged recursions (L12); none needs another solver | passed |
| L6 Labels and meaning maps | a waypoint-sequence metric not linear on states and cells passed; prevention goals | goals by an automaton are staged recursions in functions of the automaton state (`autoCap_seq`); beliefs and codes are labels with meaning maps | passed |
| L7 Laws as predicates | cancelling or zero-weight entries break well-formedness of a lawful model; a view needs an unstated law | the eliminated model of the example is well formed (`coarse_wf`) although one exit list has 280 entries of weight zero out of 302 (`zeroEntries`); the GameTheory bridge needs no further law; every clause of the finite `WF` has a clause in the measurable layer or holds there by type (`pre_nonneg`, `hold_wf`) | passed |
| L8 Versions and dependencies | (no test; measured facts) | Mathlib `v4.36.0` lacks σ-algebras on `Option` and `List`, `MeasureSpace ℝ≥0` and sub-probability kernels; `Kernel.map` is zero for maps that are not measurable | recorded |
| L9 Beliefs at probability zero | (open; options asked at this checkpoint) | the filter theorem is stated in product form, so no statement of Stage 2 depends on the answer | Section 7.1 |
| L10 Kinds of movers | minima over resolutions per state and per history differ for a quantity of the responsibility strand (task 2.3) | not run: the comparison of the view's likelihoods with the path law is task 4.1 | not run |
| L11 Policies and profiles | rules of the AI players that do not factor through the information state (task 2.1) | the induced rule of decision 13 is a state policy where the scores do not read the source state of a move (`inducedRule_eq_policy`), and on an example where they do it is none (`induced_not_statePolicy`), while the recursion stays local (`spec_local`; S5) | passed with a finding (decision 13; D11) |
| L12 The recursion on the rank | a stage operator that is not local although its value is well defined | the joint recursion of decision 13 is local under two conditions on the rule (`RuleOnList`, `RuleMenuLocal`) and for believed behaviour on the menu (`joint_local`); the prevention capability (`autoStaged_local`), the worst-path product (`worstPath_local`), the set-valued operator (`stages_local`) and the new operators of the mind trials (`occStaged_local`, `nextOwnStaged_local`, `assistStaged_local`, `endStaged_local`) are local; a self-referent evaluation is not (`not_local_of_selfReferent`) | passed |
| L13 Enumerations | a definition, not a checker, that needs a sum over a whole carrier | the tree view needs no enumeration (`occLabels`) | passed |
| L14 Histories and the path law | a path-level quantity on a model whose histories cannot be listed (task 2.5) | every linear staged recursion without factor and continuation value is the expectation of the sum of its contributions under the list path law, for a well-formed model and a policy legal at the draws (`linear_value_eq_pathLaw`), so the belief at a label is a local recursion (`occAt_eq`); on 20 tosses the table gives the belief while the path law has 2 · 2²⁰ histories (`ladder_biased`, `ladder_fair`) | passed; `linear_value_eq_pathLaw` a candidate for the core |
| L15 Evaluation | a generated model of at least 2,000 states for which the list cannot be produced at acceptable cost, or the lookup dominates | both: the lookups take about 35 of the 60 s of the table; `reachableStates` does not evaluate in the kernel (its sort is defined by well-founded recursion); the remedy: check 7 s, table 30 s (21 s of it the step's arithmetic), listing 8 s, each growing at most 1.2 times as fast as the states | applies; the remedy passes (task 2.17); the kernel stops tables at about 100 layers |
| L16 Views and bridges | the view's well-formedness needs a hypothesis the core cannot state, or the view's likelihoods disagree with the path law (task 2.3) | the first half does not occur (`treeView_wf` without perfect recall); the second was not run (task 4.1); the instances of `NoWait` and `WaitWF` for probability measures sit in `Bridges/Mathlib.lean`, which the planned `Core/Measurable` would read (D5) | passed in part; finding for D5 |
| L17 File format | revisited when a contribution to Mathlib is prepared (B8) | no contribution prepared | not run |

## 4. Awkward spots and how they were resolved

1. **Memory for every mover** (task 2.16): `GameSig.withMemory` pairs every action of every move
   with a memory. Resolved in the trial by `GameSig.withMemoryFor`, for a set of movers; the core
   change is proposed for the second batch.
2. **Lists grow along stretches** (task 2.9): `bind` keeps one entry per path, up to 8,192 entries
   after four rounds. Resolved by listing landing laws in canonical form (`FinDist.normal`); the
   waiting-time laws of coarse moves stay the largest data.
3. **Kernel evaluation over a field** (task 2.9): a check over `[Field K]` at ℚ took about three
   minutes against under a second over `[Semiring K]`. Resolved by stating evaluated definitions
   over a semiring.
4. **The lookup in the table** (task 2.17): it scans the list as far as the successors and
   dominates the table on large models. Resolved in the trial by the table by layers
   (`layerValue`, equal to `tableValue` with no condition); the lookups fall from about 35 s to
   9 s on the grid. The core is not changed (Section 5).
5. **The list of reachable states** (task 2.17): `reachableStates` does not evaluate in the
   kernel. Resolved in the trial by a generated list, whose check the kernel evaluates
   (`Grid.closed`; the list `reachableStates` passes the check by the general theorem,
   `reachable_closed`, but cannot be evaluated), and by the listing by layers
   (`reachableLayers`), which the kernel evaluates (8 s on the grid) and which passes `closedB`
   under the rank law for an injective key (`closedB_reachableLayers`).
6. **Copies in the measurable layer** (task 2.11): sixteen definitions that read only the
   information map, the menu or the law of a move are copied, since they take the finite form as
   an argument. Not resolved; a core that parameterises them by the signature and the menu would
   avoid them (Section 5).
7. **Waits that read the action or the landing** (task 2.11): the finite pair `pre`, `hold` is the
   discrete case of the measurable form only with `DrawOnly`. Recorded as question C37.
8. **Choices that read the source state** (task 2.15): `withChoice` optimises at each move
   (x; e, y), source state included, while a state policy reads (e, y); the ends are attained by
   state policies under `OneSource`, for a well-formed sub-model and a policy legal at the draws
   (`subGuar_attained`, `readValue_attained`), and need not be otherwise (`guar_not_attained`, 0
   against 1/2). Recorded under question D11.
9. **Well-formedness by hand** (task 2.10): about 100 lines for five event types; the core has no
   check of `WF` on a listed set of reachable states.
10. **The tree view of the embedded toy** (task 2.10): the kernel does not finish it from the start
    state, for a reason not found; it is checked from the first move.
11. **Small copies from the responsibility library** (task 2.3): `GTree.PosProb` and a few others
    are copied into the trial (question D24; `DECISIONS.md`, Section 6, plan rule 28).
12. **Witnesses of the predicate** (question 13): statements on the first domain as a predicate are
    about 70 % longer, since every situation carries the witnesses of `IsSync` (Section 6).
13. **Laws of waiting times for elimination** (task 2.9): the general type of laws of ruling 48
    has no mixture or concatenation, which the eliminated model needs. Resolved in the trial by the
    class `WaitSummary`, of which `WaitLaw K` is an instance; probability measures on [0, ∞) carry
    the same operations (convolution and mixture), with no Lean proof yet.
14. **The inputs of the replacement form** (task 2.15): `Trial/Models/Inputs.lean` is stated for
    the finite family `WaitLaw K` only, so the coarse model of a revision must use it.
15. **Action values at a belief** (task 2.7): an EFE rule needs the value of an action at a belief,
    which mixes states, so it is no act stage of `Staged` on the model or on `withRecord`; it
    recurses on records (`soph`). For a fixed policy it is a linear value on the record
    augmentation (`sophFixed_eq_linear`, stated).
16. **The logarithm in the kernel** (task 2.7): the kernel cannot evaluate `Real.log`; the example
    uses a base-2 table that equals `Real.logb 2` on the powers of 2 that occur (`lg2_logb`), and
    the costs over ℝ are not derived (they need the game over ℝ and lemmas that the filter and the
    costs commute with the cast).
17. **Model files that read candidate metrics** (found while preparing task 2.18; corrected at the
    claims audit): the trial files `Trial/Models/Humans.lean` (`HumanModel.capability` reads `gac`
    and `seqCap`) and `Trial/Models/Inputs.lean` (`seqKernelRepl`, `seqCapRepl`, `gacRepl` read
    `Leg`, `seqConst`, `seqKernel`, `seqCap`, `gac` and `hit`) use declarations that task 2.18 moved
    to `Power/Metrics` as candidates; `Trial/Models/Goals.lean` reads only `Meaning`. When the trial
    models move into `SafeAgents/Models/`, the sequence kernel either moves to `Models/` under a
    name that belongs to no strand, or that part stays with `Power` (decision 17). In the same way
    the assistance trial `Trial/Mind/Assist.lean` reads `hit` (in `utilOfReach`) and `gac` (in
    `gac_eq_utilValue`): a file of `SafeAgents/CIRL/` could import neither under the layer rule, so
    `hit` would sit in `Models/` and the bridge lemmas above both strands. Not resolved; recorded.
18. **State-wise optima of the parallel product are clairvoyant** (task 2.19 (b), finding 3):
    the state of the product holds the pending draw of the component that did not land, so an
    optimum over state policies reads the other component's future (on the example 1 against
    1/2, `ex3_clairvoyant`); by the analysis of the specification, not stated in Lean,
    `AmbiguityObservesState` fails for it. The information map of
    the product is an argument of the trial (question C43); a product with fresh draws is not
    specified.
19. **The rank of the product** (task 2.19 (b), finding 4): the rank is the sum of the ranks of
    the components only under a guard on the pending draws (`parOK`), which needs decidable
    equality of the states; this corrects the proposal in `notes/model-design.md`, Section 2.14.
    No race of duration laws is needed: the race is decided on the drawn times.
20. **A component that ends inside an event** (task 2.19 (b), Section 7, finding 2): there the
    product stops and the other component's pending draw is lost; the product stays well formed,
    but independence (`par_split`, stated) needs `WaypointBeforeEnd` of both components, and
    commutative scalars. Recorded as question D27, with the trial's definition as default.

## 5. Changes of the core: the batch made, and candidates for a second batch

Made: the batch that applied the model design (9 and 10 December 2026; Section 1), and the batch
of ruling 48 (12 December 2026; plan task 2.19 (a); `notes/model-design.md`,
Section 2.14). The type of duration laws is a parameter of the event game form, with the finite
family as default; the core asks of it only the classes `NoWait` and `WaitWF`. The independent
check found one error before the batch entered the library (`TimeInState`, corrected).

Candidates that the trials call for. None is made; each would be a second batch, through the
proposal of plan Section 9.3.

| Candidate | Found by | What it would change |
|---|---|---|
| `withMemory` restricted to a set of movers | task 2.16 (L3) | `GameSig.withMemory` takes the set of movers whose actions carry memory |
| `linear_value_eq_pathLaw` into the core | task 2.5 (L14) | a theorem moves from `Trial/Mind/` to `Core/` (for linear recursions without factor and continuation value, a well-formed model and a policy legal at the draws) |
| `WaitSummary` (concatenation, mixture) as a class on the type of laws | task 2.9 | the eliminated model over any type of laws with these operations; an instance for probability measures |
| definitions parameterised by the signature and the menu, not the finite form | task 2.11 | removes the sixteen copies of the measurable layer |
| the instances of `NoWait` and `WaitWF` for probability measures | task 2.11 (L16) | they move into `Core/`, or `Core/Measurable` sits above the bridges (D5) |
| `withChoice` per pair (e, y) | task 2.15 (D11) | the ends would, we expect, be attained by state policies without `OneSource` (not stated in Lean); the present form stays the value of an optimiser who observes the state |
| a table indexed by layers of the rank; a check by a mask of keys; a listing that the kernel evaluates | task 2.17 (L15) | `Core/Eval.lean`: `Trial/Eval/Layers.lean` moves in (the remedy works); the mask or the exact variants (the exact ones take about twice as long and need no injective key) |
| `Trial/Models/Inputs.lean` for a general type of laws | task 2.15 | not a core change; recorded with the others |

## 6. The representation of domains (question 13)

The criterion is the user's: the representation in which parts (c) to (e) of task 2.1 need less
code beyond the mathematical statements (casts, transport lemmas, auxiliary definitions); if the
two do not differ in this, the predicate is taken (`notes/power-axiomatics.md`, Section 6.5).
Counted on parts (c) and (d), the parts of `Sync.lean` and `Waypoints.lean` that they use, and a
compiled sample of part (e) on the predicate (25 predicates) against the same predicates on the
type, in lines of code without comments. Code beyond the mathematical statements, type against
predicate: 49 against 420 lines with helper lemmas, 36 against 90 without them, 36 against 42 in
definitions alone. The difference lies in part (d), where the predicate proves closure under
adding a goal and under the product clause by clause, while the type has most clauses by
construction and states `SyncModel.prod_wf` without proof. In part (e) the auxiliary definitions
correspond one to one, and the statements on the predicate are about 70 % longer. **Applied as
worded, the criterion gives the type.** What would change it: the interpretation of the type in
the general layer (325 lines of `Sync.lean`, five statements without proof). The counts were made
by an agent and are not checked independently; the user can overrule the outcome here.

## 7. What the user is asked to decide

A default to which the user does not object stands. Details are in `notes/questions.md`.

### 7.1 Beliefs after histories of probability zero (L9; questions C34 and C19)

- **C34.** Options: (a) beliefs only at positive probability; (b) a default belief; (c) no
  convention, a predicate "is a posterior" in product form, β(y) · mass J = J(y), which needs no
  division and holds at mass zero; (d) a conditional probability system. No default (rule 36).
  Proposal of the specification: (c) as the form of every statement, (a) as its corollaries, (b)
  and (d) not in the finite layer. The trial of task 2.5 states its filter theorem in form (c)
  (`IsPosterior`), so no statement of Stage 2 depends on the answer.
- **C19.** Default: the exact belief is defined relative to a full profile, and recall of the
  player's own play is a named hypothesis of the filter theorem. Result of task 2.5: given the
  record of its own labels and actions, the filter does not read the player's own policy, without a
  hypothesis of recall (`bayesFilter_update`); on an example without the record it does
  (`Mind.Forgetful`).

### 7.2 Class B

| Question | State |
|---|---|
| B1, B2 (normalisation) | moved to task 3.2 |
| B3 (cyclic examples) | default (a): the event cut with the bounds of task 1.10. With ruling 48 option (c) does not arise. Proposal: move what remains (the optional exact module (b)) to the examples of Stage 3. Not answered. |
| B4 (events of a trajectory goal) | moved to the axiomatics of Stage 3 (task 3.8), with the freeze of decision 1 |
| B5 (human model for trajectory goals) | settled by ruling 19; its third part keeps the default (no exemption) |
| B6 (ambiguity per state or history) | answered: per true state (3 December 2026) |
| B7 (contact with GameTheory) | answered (3 December 2026) |
| B8 (contributions to Mathlib) | default (b) stands since Checkpoint 1; no batch offered yet |
| B9 to B12 | answered (4 December 2026) |

### 7.3 New questions of Stage 2

None blocks the freeze; each names the stage that first needs it.

| Question | First needed | Default |
|---|---|---|
| C30 results of the steerability note that C16 does not place | Stage 4 (task 4.5) | none |
| C31 a step of a trajectory prevention goal with several moves of the robot in one event | Stage 4 (task 4.5) | none |
| C32 how an aspiration crosses events the AI player does not observe | Stage 9 (task 9.2) | none |
| C33 the waypoint flag of an embedded tree | Stage 4 (task 4.4) | none |
| C34 the exact belief at probability zero | Stage 5 (task 5.2) | none (Section 7.1) |
| C35 exactness of Dirichlet counts against a continuous prior | Stage 5 (task 5.4) | none |
| C36 time consistency in the measurable layer: is M_s a datum? | Stage 7 (task 7.1) | none |
| C37 agreement of the layers when a wait reads the action or the landing | Stage 7 (task 7.2) | none |
| C38 the occupation kernel of a finite form | Stage 7 (task 7.2) | none |
| C39 does a utility goal have a term at the start state? | Stage 5 (task 5.3) | none |
| C40 which value the assisting AI player's rule uses at a later decision point, when utility goals discount differently | Stage 5 (task 5.3) | none |
| C41 what the end of the play costs in the expected free energy | Stage 9 (task 9.1) | none |
| C42 preferences of weight zero in the risk term | Stage 9 (task 9.1) | none |
| C43 what a mover of the parallel product observes of the other component | task 2.19 (d), before task 3.8 | none |
| C44 a parallel product for coarse forms whose duration depends on the action | task 2.19 (d), before task 3.8 | none |
| D22 "a law" in the refutation test of L1 | applied (task 2.9) | (a); same verdict under (b), (c) |
| D23 realisability of a coarse player | applied (task 2.13) | (u); each reading a predicate |
| D24 where the trial of task 2.3 takes `GTree.PosProb` from | applied | (b), a copy |
| D25 which movers a bracket at a blind spot ranges over | applied (task 2.15); Stage 6 | any set `who` |
| D26 which likelihood the bracket of a refined step bounds | applied (task 2.15); task 6.4 | under a fixed profile and resolution |
| D27 the parallel product where a component's play ends inside an event | the proof of `par_split`; task 2.19 (c), (d) | the product stops (the trial's definition) |

## 8. Claims audit (rule 34)

An independent reader compared 104 claims of Sections 1 to 6 with the cited Lean statements (scope,
hypotheses, quantifiers, scalars, type of laws, proved or not, in the audit or not) on 19 December
2026; the parts on task 2.19 (b) were not yet written in Lean and are audited after it, with those
of task 2.18. 63 claims were correct, 29 needed a correction, 11 lacked a citation; no cited name
was wrong. Every number attributed to the kernel appears in a theorem statement, and every timing
agrees with the Result section of its note. The proved statements cited from files outside the audit
use only the three standard axioms (`#print axioms`).

Corrected after the audit (all in the text above): two claims were false. The grid of 2,440 states
is not shown well formed, only checked for the table (L2); and the model files that read candidates
of `Power/Metrics` are `Trial/Models/Humans.lean` and `Inputs.lean`, not `Trial/Models/Goals.lean`
(awkward spot 17). The core was changed by two batches in Stage 2, not one (Section 1). Hypotheses
missing from the prose were added: the well-formed model and legal profile of the tree view and the
round trip; the rank law and exact lumping of elimination; the injective key of the listing by
layers; the well-formed forms and non-negative data of the bracket of a revision; the factor 1 and
continuation 0 of `linear_value_eq_pathLaw`, which the proposal for the core had called general; the
conditions of convexity and non-emptiness of the feasibility sets; the conditions of the joint
recursion. Results shown on one example are now said to be so (the belief without recall, the
Laplace predictive, the induced rule that is no state policy, the eliminated model's well-
formedness, the guarantee that is no input). Locality of a computing form and its agreement with the
value are kept apart (`assistStaged_local`, `utilValue_eq_staged`). Files outside the audit are
named (`Levels/Entity.lean`, `Power/Objects.lean`, `Power/Sync.lean`), and `Open.lean` is imported
by the other open files. A prediction without a Lean statement is marked so (`withChoice` per pair).
Citations were added where a claim had none. Section 11 lists the full name, file and line of every
declaration that Sections 1 to 6 cite; `scripts/check_cites.py --index source --lib SafeAgents --lib
Trial` checks them (156 citations, no problem on 19 December 2026).

The parts on tasks 2.19 (b) and 2.18 (Section 2, awkward spots 18 to 20, question D27) were compared
with the Lean statements by the main session on 19 December 2026, not by an independent reader.
Corrected there before they were written down: `par_wf` holds for any type of laws with no wait, not
only the finite family, and needs matched owners of the same kind and well-formed laws of the fixed
durations; `par_hold_inl` and `par_hold_inr` need a waypoint move from a state where the component
is not behind; the failure of `AmbiguityObservesState` for the product is the specification's
analysis and has no Lean statement.

## 9. What froze, what was harder than expected, time

- Freezes on approval: the core interface (`SafeAgents/Core/`) as version 0.1, as it stands after
  the batch of ruling 48, and the representation of domains (Section 6).
- Harder than expected: kernel evaluation (awkward spots 3 to 5 and 10) and the measurable
  signatures, where Mathlib lacks σ-algebras on `Option` and `List`. None of the mathematics of the
  trials needed a change of the core.
- Not done in Stage 2, by the plan's scope: the statements left without proof for later stages (task
  2.1 (b): five, on the interpretation of the type; task 2.1 (d): four, for task 3.8 (b); task 2.2:
  28, for task 4.5; tasks 2.8 and 2.16: 7, for task 9.2; task 2.9: one; task 2.11: 14, for tasks 7.1
  and 7.2; tasks 2.5 and 2.6: three, for tasks 5.2 and 5.4; task 2.7: one, for task 5.2 or proved
  directly; task 2.14: one; task 2.19 (b): one, independence `par_split`, with part (c)); parts (c)
  and (d) of task 2.19, before task 3.8.
- Time: Stage 2 ran from 3 December to 19 December 2026. No time box was set for it (plan
  Section 10, question 10, asks for each stage's box when the stage begins).

## 10. Next

After the answers and the approval of the freeze: Stage 3, Phase A (the axioms, tasks 3.8, 3.4,
3.5 and 3.11), plan Section 7.4.

**Addendum (19 December 2026, after publication): `par_split` corrected, then proved.** As first
written, the statement of independence of the parallel product (awkward spot 20; Section 9) assumed
nothing of the profiles, and it is false so: a profile that charges an action off the menu lets the
product move one component more often than that component's own path law does (the landing after
such an action is no move, so the rank law does not bound it). The counterexample is checked by the
kernel: `SafeAgents.ParSplitCounter.not_parSplitNoMenu` (`Trial/Power/ParallelCounter.lean:173`), in
the audit. `par_split` now asks the profiles on the menu (`OnMenu`, implied by `Profile.Legal`), and
with them it is proved (`Trial/Power/ParallelSplit.lean`, in the audit; `ParallelOpen.lean` is
deleted), so Section 9's list of what is not done loses it; `InstantSubmoves` is not used. Two
candidates for a second core batch join Section 5 (none is made): the fuel lemma
`SafeAgents.EventGameForm.pathLaw_toFinsupp_of_rank_le` (under `WF` and a state policy on the menu,
the path law is the same for every fuel at least the rank) and `SafeAgents.Meas.bind_comm` (binds of
independent measures commute; commutative scalars). Gate: GATE-OK (1498 `SafeAgents`, 5789 `Trial`
declarations). Details in `notes/parallel-product.md`, Sections 8 and 9.

## 11. The cited declarations

Every declaration that Sections 1 to 6 cite, by the name used in the text, with its full name, file
and line on 19 December 2026 (after task 2.18). Names of the responsibility library
(`GTree.PosProb`, `NoUnary`, the variants `clbodm`, `lbods`, `quwods`, `odquws`) and of Mathlib are
not listed.

| Name in the text | Full name and location |
|---|---|
| `addWith` | `SafeAgents.addWith` (`Trial/Levels/Entity.lean:206`) |
| `value_mem` | `SafeAgents.Aspiration.AspRule.value_mem` (`Trial/Aspiration/Rule.lean:177`) |
| `feas_convex` | `SafeAgents.Aspiration.SetSpec.feas_convex` (`Trial/Aspiration/SetValued.lean:306`) |
| `feas_eq` | `SafeAgents.Aspiration.SetSpec.feas_eq` (`Trial/Aspiration/SetValued.lean:276`) |
| `feas_nonempty` | `SafeAgents.Aspiration.SetSpec.feas_nonempty` (`Trial/Aspiration/SetValued.lean:322`) |
| `feas_unique` | `SafeAgents.Aspiration.SetSpec.feas_unique` (`Trial/Aspiration/SetValued.lean:281`) |
| `linear_mem_feas` | `SafeAgents.Aspiration.SetSpec.linear_mem_feas` (`Trial/Aspiration/SetValued.lean:357`) |
| `stages_local` | `SafeAgents.Aspiration.SetSpec.stages_local` (`Trial/Aspiration/SetValued.lean:249`) |
| `coarse_wf` | `SafeAgents.BldgExample.coarse_wf` (`Trial/Levels/Hierarchy.lean:963`) |
| `zeroEntries` | `SafeAgents.BldgExample.zeroEntries` (`Trial/Levels/Hierarchy.lean:953`) |
| `elimConst_comm` | `SafeAgents.elimConst_comm` (`Trial/Levels/Hierarchy.lean:100`) |
| `elimination_comm` | `SafeAgents.elimination_comm` (`Trial/Levels/Hierarchy.lean:108`) |
| `elimKernel_comm` | `SafeAgents.elimKernel_comm` (`Trial/Levels/Hierarchy.lean:71`) |
| `elimKernel_lump` | `SafeAgents.elimKernel_lump` (`Trial/Levels/Hierarchy.lean:164`) |
| `AmbiguityObservesState` | `SafeAgents.EventGameForm.AmbiguityObservesState` (`SafeAgents/Core/Fin.lean:363`) |
| `assistStaged_local` | `SafeAgents.EventGameForm.assistStaged_local` (`Trial/Mind/Assist.lean:135`) |
| `bayesFilter_snoc` | `SafeAgents.EventGameForm.bayesFilter_snoc` (`Trial/Mind/Inference.lean:234`) |
| `bayesFilter_update` | `SafeAgents.EventGameForm.bayesFilter_update` (`Trial/Mind/Belief.lean:776`) |
| `classicalEFE` | `SafeAgents.EventGameForm.classicalEFE` (`Trial/Mind/Inference.lean:404`) |
| `closedB` | `SafeAgents.EventGameForm.closedB` (`SafeAgents/Core/Fin.lean:1171`) |
| `closedB_reachableLayers` | `SafeAgents.EventGameForm.closedB_reachableLayers` (`Trial/Eval/Layers.lean:597`) |
| `closedB_reachableLayersExact` | `SafeAgents.EventGameForm.closedB_reachableLayersExact` (`Trial/Eval/Layers.lean:603`) |
| `closedKB_eq_closedB` | `SafeAgents.EventGameForm.closedKB_eq_closedB` (`Trial/Eval/Layers.lean:528`) |
| `closedLB_eq_closedB` | `SafeAgents.EventGameForm.closedLB_eq_closedB` (`Trial/Eval/Layers.lean:559`) |
| `code_mem_reachableCodes` | `SafeAgents.EventGameForm.code_mem_reachableCodes` (`Trial/Mind/Code.lean:155`) |
| `DrawOnly` | `SafeAgents.EventGameForm.DrawOnly` (`SafeAgents/Core/Fin.lean:381`) |
| `efeCost` | `SafeAgents.EventGameForm.efeCost` (`Trial/Mind/Inference.lean:263`) |
| `endStaged_local` | `SafeAgents.EventGameForm.endStaged_local` (`Trial/Mind/Inference.lean:60`) |
| `EventNotEarly` | `SafeAgents.EventGameForm.EventNotEarly` (`Trial/Power/Parallel.lean:114`) |
| `EventTimeAt` | `SafeAgents.EventGameForm.EventTimeAt` (`Trial/Power/Parallel.lean:107`) |
| `gac` | `SafeAgents.EventGameForm.gac` (`SafeAgents/Power/Metrics.lean:53`) |
| `gac_eq_utilValue` | `SafeAgents.EventGameForm.gac_eq_utilValue` (`Trial/Mind/Assist.lean:98`) |
| `gacRepl` | `SafeAgents.EventGameForm.gacRepl` (`Trial/Models/Inputs.lean:101`) |
| `hit` | `SafeAgents.EventGameForm.hit` (`SafeAgents/Power/Metrics.lean:36`) |
| `hold` | `SafeAgents.EventGameForm.hold` (`SafeAgents/Core/Fin.lean:121`) |
| `Leg` | `SafeAgents.EventGameForm.Leg` (`SafeAgents/Power/Metrics.lean:249`) |
| `linear_value_eq_pathLaw` | `SafeAgents.EventGameForm.linear_value_eq_pathLaw` (`Trial/Mind/Belief.lean:416`) |
| `macroForm` | `SafeAgents.EventGameForm.macroForm` (`Trial/Levels/Hierarchy.lean:539`) |
| `nextOwnStaged_local` | `SafeAgents.EventGameForm.nextOwnStaged_local` (`Trial/Mind/Belief.lean:619`) |
| `obsLaw` | `SafeAgents.EventGameForm.obsLaw` (`Trial/Mind/Inference.lean:65`) |
| `occAt_eq` | `SafeAgents.EventGameForm.occAt_eq` (`Trial/Mind/Belief.lean:507`) |
| `occStaged_local` | `SafeAgents.EventGameForm.occStaged_local` (`Trial/Mind/Belief.lean:476`) |
| `OneSource` | `SafeAgents.EventGameForm.OneSource` (`Trial/Levels/Revision.lean:787`) |
| `pre` | `SafeAgents.EventGameForm.pre` (`SafeAgents/Core/Fin.lean:116`) |
| `predObs` | `SafeAgents.EventGameForm.predObs` (`Trial/Mind/Inference.lean:74`) |
| `reachableLayers` | `SafeAgents.EventGameForm.reachableLayers` (`Trial/Eval/Layers.lean:579`) |
| `reachableStates` | `SafeAgents.EventGameForm.reachableStates` (`SafeAgents/Core/Fin.lean:1240`) |
| `seqCap` | `SafeAgents.EventGameForm.seqCap` (`SafeAgents/Power/Metrics.lean:274`) |
| `seqCapRepl` | `SafeAgents.EventGameForm.seqCapRepl` (`Trial/Models/Inputs.lean:276`) |
| `seqConst` | `SafeAgents.EventGameForm.seqConst` (`SafeAgents/Power/Metrics.lean:269`) |
| `seqKernel` | `SafeAgents.EventGameForm.seqKernel` (`SafeAgents/Power/Metrics.lean:258`) |
| `seqKernelRepl` | `SafeAgents.EventGameForm.seqKernelRepl` (`Trial/Models/Inputs.lean:265`) |
| `soph` | `SafeAgents.EventGameForm.soph` (`Trial/Mind/Inference.lean:319`) |
| `sophFixed_eq_linear` | `SafeAgents.EventGameForm.sophFixed_eq_linear` (`Trial/Mind/InferenceOpen.lean:36`) |
| `Staged` | `SafeAgents.EventGameForm.Staged` (`SafeAgents/Core/Fin.lean:1074`) |
| `withChoice` | `SafeAgents.EventGameForm.Staged.withChoice` (`SafeAgents/Core/Fin.lean:1128`) |
| `TimeInState` | `SafeAgents.EventGameForm.TimeInState` (`SafeAgents/Core/Fin.lean:391`) |
| `utilBelief_update` | `SafeAgents.EventGameForm.utilBelief_update` (`Trial/Mind/Assist.lean:251`) |
| `utilOfReach` | `SafeAgents.EventGameForm.utilOfReach` (`Trial/Mind/Assist.lean:88`) |
| `utilValue_eq_staged` | `SafeAgents.EventGameForm.utilValue_eq_staged` (`Trial/Mind/Assist.lean:106`) |
| `utilValue_ofReach` | `SafeAgents.EventGameForm.utilValue_ofReach` (`Trial/Mind/Assist.lean:92`) |
| `WaypointBeforeEnd` | `SafeAgents.EventGameForm.WaypointBeforeEnd` (`SafeAgents/Core/Fin.lean:397`) |
| `WF` | `SafeAgents.EventGameForm.WF` (`SafeAgents/Core/Fin.lean:268`) |
| `hold_wf` | `SafeAgents.EventGameForm.WF.hold_wf` (`SafeAgents/Core/Fin.lean:284`) |
| `pre_nonneg` | `SafeAgents.EventGameForm.WF.pre_nonneg` (`SafeAgents/Core/Fin.lean:270`) |
| `wfB` | `SafeAgents.EventGameForm.wfB` (`SafeAgents/Core/Fin.lean:287`) |
| `withRecord` | `SafeAgents.EventGameForm.withRecord` (`Trial/Mind/Belief.lean:73`) |
| `bind` | `SafeAgents.FinDist.bind` (`SafeAgents/Core/Dist/FinDist.lean:83`) |
| `FinDist.normal` | `SafeAgents.FinDist.normal` (`SafeAgents/Core/Dist/FinDist.lean:134`) |
| `GameSig.withMemory` | `SafeAgents.GameSig.withMemory` (`SafeAgents/Core/Fin.lean:87`) |
| `GameSig.withMemory_not_wf` | `SafeAgents.GameSig.withMemory_not_wf` (`Trial/Aspiration/Rule.lean:325`) |
| `GameSig.withMemoryFor` | `SafeAgents.GameSig.withMemoryFor` (`Trial/Aspiration/Rule.lean:338`) |
| `GoalFamily` | `SafeAgents.GoalFamily` (`Trial/Models/Goals.lean:43`) |
| `Grid.closed` | `SafeAgents.Grid.closed` (`Trial/Examples/Grid.lean:116`) |
| `Grid.rankLaw` | `SafeAgents.Grid.rankLaw` (`Trial/Examples/Grid.lean:100`) |
| `reachable_closed` | `SafeAgents.Grid.reachable_closed` (`Trial/Examples/Grid.lean:119`) |
| `HumanModel.capability` | `SafeAgents.HumanModel.capability` (`Trial/Models/Humans.lean:199`) |
| `IsSync` | `SafeAgents.IsSync` (`Trial/Power/Sync.lean:744`) |
| `IsSync.prod` | `SafeAgents.IsSync.prod` (`Trial/Power/Operations.lean:1320`) |
| `layerValue` | `SafeAgents.layerValue` (`Trial/Eval/Layers.lean:128`) |
| `layerValue_eq_tableValue` | `SafeAgents.layerValue_eq_tableValue` (`Trial/Eval/Layers.lean:172`) |
| `macroForm_step` | `SafeAgents.macroForm_step` (`Trial/Levels/Hierarchy.lean:560`) |
| `Meaning` | `SafeAgents.Meaning` (`SafeAgents/Models/Goals.lean:19`) |
| `laplace_ne_gridPredictive` | `SafeAgents.Mind.Ex.laplace_ne_gridPredictive` (`Trial/Mind/Code.lean:376`) |
| `even_belief` | `SafeAgents.Mind.Forgetful.even_belief` (`Trial/Mind/Belief.lean:1108`) |
| `left_belief` | `SafeAgents.Mind.Forgetful.left_belief` (`Trial/Mind/Belief.lean:1114`) |
| `not_perfectRecall` | `SafeAgents.Mind.Forgetful.not_perfectRecall` (`Trial/Mind/Belief.lean:1119`) |
| `ladder_biased` | `SafeAgents.Mind.Ladder.ladder_biased` (`Trial/Mind/Belief.lean:1041`) |
| `ladder_fair` | `SafeAgents.Mind.Ladder.ladder_fair` (`Trial/Mind/Belief.lean:1050`) |
| `linear_le_withChoice_max` | `SafeAgents.Mind.linear_le_withChoice_max` (`Trial/Mind/Embedded.lean:122`) |
| `values_nine` | `SafeAgents.Mind.TeaCoffee.values_nine` (`Trial/Mind/Assist.lean:571`) |
| `values_same` | `SafeAgents.Mind.TeaCoffee.values_same` (`Trial/Mind/Assist.lean:599`) |
| `closed_value` | `SafeAgents.Mind.Toy.closed_value` (`Trial/Mind/Embedded.lean:620`) |
| `reopenMax_value` | `SafeAgents.Mind.Toy.reopenMax_value` (`Trial/Mind/Embedded.lean:645`) |
| `classical_three` | `SafeAgents.Mind.TwoDoors.classical_three` (`Trial/Mind/Inference.lean:853`) |
| `lg2_logb` | `SafeAgents.Mind.TwoDoors.lg2_logb` (`Trial/Mind/Inference.lean:913`) |
| `sophFixed_eq_linear_start` | `SafeAgents.Mind.TwoDoors.sophFixed_eq_linear_start` (`Trial/Mind/Inference.lean:878`) |
| `sophFixed_four` | `SafeAgents.Mind.TwoDoors.sophFixed_four` (`Trial/Mind/Inference.lean:865`) |
| `not_local_of_selfReferent` | `SafeAgents.NestedSpec.not_local_of_selfReferent` (`Trial/Mind/Code.lean:200`) |
| `NoWait` | `SafeAgents.NoWait` (`SafeAgents/Core/Wait.lean:167`) |
| `par_hold_inl` | `SafeAgents.par_hold_inl` (`Trial/Power/Parallel.lean:819`) |
| `par_hold_inr` | `SafeAgents.par_hold_inr` (`Trial/Power/Parallel.lean:840`) |
| `par_instantSubmoves` | `SafeAgents.par_instantSubmoves` (`Trial/Power/Parallel.lean:784`) |
| `par_rankLaw` | `SafeAgents.par_rankLaw` (`Trial/Power/Parallel.lean:618`) |
| `par_reach_ok` | `SafeAgents.par_reach_ok` (`Trial/Power/Parallel.lean:1028`) |
| `par_split` | `SafeAgents.par_split` (`Trial/Power/ParallelSplit.lean:757`) |
| `par_timeInState` | `SafeAgents.par_timeInState` (`Trial/Power/Parallel.lean:765`) |
| `par_wf` | `SafeAgents.par_wf` (`Trial/Power/Parallel.lean:686`) |
| `ex1_pairGoal` | `SafeAgents.ParExample.ex1_pairGoal` (`Trial/Power/Parallel.lean:1424`) |
| `ex1_split` | `SafeAgents.ParExample.ex1_split` (`Trial/Power/Parallel.lean:1411`) |
| `ex3_clairvoyant` | `SafeAgents.ParExample.ex3_clairvoyant` (`Trial/Power/Parallel.lean:1481`) |
| `ParInfoAgrees` | `SafeAgents.ParInfoAgrees` (`Trial/Power/Parallel.lean:227`) |
| `parOK` | `SafeAgents.parOK` (`Trial/Power/Parallel.lean:152`) |
| `readValue_attained` | `SafeAgents.readValue_attained` (`Trial/Levels/Revision.lean:1010`) |
| `readValue_bracket` | `SafeAgents.readValue_bracket` (`Trial/Levels/Revision.lean:959`) |
| `readValue_exact` | `SafeAgents.readValue_exact` (`Trial/Levels/Revision.lean:990`) |
| `RealisableJoint` | `SafeAgents.RealisableJoint` (`Trial/Levels/Entity.lean:75`) |
| `RealisableProfile` | `SafeAgents.RealisableProfile` (`Trial/Levels/Entity.lean:67`) |
| `RealisesOutcome` | `SafeAgents.RealisesOutcome` (`Trial/Levels/Entity.lean:53`) |
| `refined_eq_repl` | `SafeAgents.refined_eq_repl` (`Trial/Levels/Revision.lean:942`) |
| `embed_noAbsentMindedness` | `SafeAgents.Resp.embed_noAbsentMindedness` (`Trial/Resp/Embed.lean:698`) |
| `embed_treeShaped` | `SafeAgents.Resp.embed_treeShaped` (`Trial/Resp/Embed.lean:704`) |
| `embed_wf` | `SafeAgents.Resp.embed_wf` (`Trial/Resp/Embed.lean:641`) |
| `rt_Rb_odquws_i` | `SafeAgents.Resp.Examples.Throw.rt_Rb_odquws_i` (`Trial/Resp/Examples.lean:57`) |
| `Rf_odquws_h` | `SafeAgents.Resp.Examples.Toy.Rf_odquws_h` (`Trial/Resp/Examples.lean:209`) |
| `occLabels` | `SafeAgents.Resp.occLabels` (`Trial/Resp/Unfold.lean:76`) |
| `PosProb` | `SafeAgents.Resp.PosProb` (`Trial/Resp/Unfold.lean:40`) |
| `roundTrip_needs` | `SafeAgents.Resp.roundTrip_needs` (`Trial/Resp/Embed.lean:1494`) |
| `roundTrip_renaming` | `SafeAgents.Resp.roundTrip_renaming` (`Trial/Resp/Embed.lean:1454`) |
| `treeView_leaves` | `SafeAgents.Resp.treeView_leaves` (`Trial/Resp/Unfold.lean:1046`) |
| `treeView_noUnary` | `SafeAgents.Resp.treeView_noUnary` (`Trial/Resp/Unfold.lean:1034`) |
| `treeView_posProb` | `SafeAgents.Resp.treeView_posProb` (`Trial/Resp/Unfold.lean:1055`) |
| `treeView_terminal` | `SafeAgents.Resp.treeView_terminal` (`Trial/Resp/Unfold.lean:1050`) |
| `treeView_wf` | `SafeAgents.Resp.treeView_wf` (`Trial/Resp/Unfold.lean:1040`) |
| `guar_not_attained` | `SafeAgents.RevisionExample.guar_not_attained` (`Trial/Levels/Revision.lean:1551`) |
| `guar_not_input` | `SafeAgents.RevisionExample.guar_not_input` (`Trial/Levels/Revision.lean:1459`) |
| `autoCap_seq` | `SafeAgents.Shape.autoCap_seq` (`Trial/Power/Shape.lean:543`) |
| `induced_not_statePolicy` | `SafeAgents.Shape.ExS5.induced_not_statePolicy` (`Trial/Power/Shape.lean:1168`) |
| `spec_local` | `SafeAgents.Shape.ExS5.spec_local` (`Trial/Power/Shape.lean:1148`) |
| `inducedRule_eq_policy` | `SafeAgents.Shape.inducedRule_eq_policy` (`Trial/Power/Shape.lean:1022`) |
| `joint_local` | `SafeAgents.Shape.joint_local` (`Trial/Power/Shape.lean:953`) |
| `RuleMenuLocal` | `SafeAgents.Shape.RuleMenuLocal` (`Trial/Power/Shape.lean:611`) |
| `RuleOnList` | `SafeAgents.Shape.RuleOnList` (`Trial/Power/Shape.lean:606`) |
| `autoOpt_local` | `SafeAgents.Steerability.autoOpt_local` (`Trial/Steer/Sequential.lean:215`) |
| `autoStaged_local` | `SafeAgents.Steerability.autoStaged_local` (`Trial/Steer/Sequential.lean:151`) |
| `worstPath_local` | `SafeAgents.Steerability.LayeredModel.worstPath_local` (`Trial/Steer/Sequential.lean:763`) |
| `worstPathStaged_local` | `SafeAgents.Steerability.LayeredModel.worstPathStaged_local` (`Trial/Steer/Sequential.lean:1250`) |
| `subGuar_attained` | `SafeAgents.subGuar_attained` (`Trial/Levels/Revision.lean:913`) |
| `subValue_eq_input` | `SafeAgents.subValue_eq_input` (`Trial/Levels/Revision.lean:442`) |
| `SyncForm.toGame_wf` | `SafeAgents.SyncForm.toGame_wf` (`Trial/Power/Sync.lean:805`) |
| `SyncModel` | `SafeAgents.SyncModel` (`Trial/Power/Sync.lean:614`) |
| `SyncModel.prod_wf` | `SafeAgents.SyncModel.prod_wf` (`Trial/Power/Operations.lean:454`) |
| `tableValue` | `SafeAgents.tableValue` (`SafeAgents/Core/Eval.lean:44`) |
| `UtilityMeaning` | `SafeAgents.UtilityMeaning` (`Trial/Mind/Assist.lean:43`) |
| `WaitSummary` | `SafeAgents.WaitSummary` (`Trial/Levels/Hierarchy.lean:383`) |
| `WaitWF` | `SafeAgents.WaitWF` (`SafeAgents/Core/Wait.lean:172`) |
