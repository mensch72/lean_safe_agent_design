# Handover

Everything a new session (possibly under another account) needs in order to continue.
Keep this file current: update it whenever the state changes, and push.

**Takeover (10 December 2026, 15:40 UTC).** The session that worked on the branch
`ccr-bf0cd22b-nf1891` (in both repositories) ran out of credits and is **not to resume** (the
user, 10 December 2026). A new session took over; it works on the branch
`claude/focused-albattani-qeqytd` in both repositories, which starts at the last commits of
`ccr-bf0cd22b-nf1891` (public `30a497f`, private `1a42023`). Nothing more is pushed to
`ccr-bf0cd22b-nf1891`. If you are the old session: stop; do not push, do not restart agents.

**Method, repeated by the user many times (ruling 46; plan rule 41): no axiom is required, kept,
dropped, wanted or chosen.** The work proves which candidates satisfy which axioms, which axioms
force which functional forms, and which axioms are incompatible. Never ask the user "which axioms
do you want / require / keep", "is this property wanted" or "which one stays", and never write
such questions into notes or briefs: state the result. Variants and readings of an axiom are
axioms of their own. Questions for the user concern models, data, scope, sources and the
definitions of candidates. The user's views on which axioms are more desirable guide the search
for candidates and are recorded as working views when the user states them; the choice of axioms
is ultimately society's, and the theory says which metrics result from each choice. Every brief
for an agent carries this rule (private `drafts/briefs-2026-12-09/brief-common.md`).

Last update: 19 December 2026, about 07:15 UTC. Stage 2 (plan Version 3, approved by the user) is
finished up to Checkpoint 2: tasks 2.14, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, 2.8, 2.9, 2.10, 2.11, 2.12,
2.13, 2.15, 2.16, 2.17, 2.18, 2.19 (a) and (b) and 2.1 (a) to (f) are done (every task of Stage 2);
the batch that applies the model design is complete; rulings 39 to 49 are recorded; the checkpoint
note is public (`checkpoints/CHECKPOINT-2.md`, `5a1edc1`). No question to the user is open beyond
those of the note's Section 7 (questions C43, C44 and D27 wait for the stage that first needs them).
**Everything that remains needs the user:** the gate of Checkpoint 2 is the user's review of the
*statements* of task 2.1 (b) to (e); then the answers to the note's Section 7, whether the two core
batches of Stage 2 meet the criterion, B3's move, and the approval of the freeze. Stage 3 starts
only after that approval.

**Running (19 December 2026, from about 07:15 UTC): the proof of `par_split`, phase 2** (task 2.19),
trial work that changes neither the core nor an existing trial file, so it does not wait for the
freeze. Phase 1 (07:00 to 07:15) found the statement as first written false and the main session
corrected it (`7132733`, GATE-OK, 1498 / 5700 declarations): a profile off the menu lets the product
move one component more often than its own path law does (`Trial/Power/ParallelCounter.lean`,
`ParSplitCounter.not_parSplitNoMenu`, in the audit); `par_split` in `Trial/Power/ParallelOpen.lean`
now asks `π₁.OnMenu` and `π₂.OnMenu`; `notes/parallel-product.md` Section 8; plan task 2.19
correction; an addendum to the checkpoint note. Phase 2, the proof of the amended statement, runs in
the same background agent; brief private `drafts/briefs-2026-12-19/brief-par-split.md` (`2ea7ebb`)
with the changes of the phase-2 message (the public file `Trial/Power/ParallelSplit.lean`,
untracked, with the theorem named `par_split'` while the open file exists; the main session then
deletes `ParallelOpen.lean`, renames the theorem to `par_split`, adds the file to
`Audit/Sketch.lean`, and updates the note, the plan, `Trial/README.md` and the checkpoint note's
addendum). Progress: the section "par_split" of private `drafts/task-2.19/PROGRESS.md` (the route on
paper is steps 1 to 7 there). If the agent is gone (another account), start a new one from the
brief, this paragraph and the progress file. Budget: about 1500 lines or six hours, then it stops
and reports.

**Done 19 December 2026, about 07:00 UTC: the Checkpoint 2 note is public**
(`checkpoints/CHECKPOINT-2.md`, `5a1edc1`; the final private draft and its table of names are
`e9809fa`). An independent reader audited its claims (104 claims: 63 correct, 29 corrected, 11 given
a citation, no wrong names; report in private `drafts/checkpoint-2/claims-audit.md`); the
corrections are made in the note, in plan L14, `notes/mind.md` and here (`066901d`). Section 11 of
the note lists the full name and place of each of its 156 cited declarations. `README.md` status:
Stage 2 finished up to Checkpoint 2. Citation check: run `python3 scripts/check_cites.py --index
source --lib SafeAgents --lib Trial`, which indexes the trial library from the sources; with it
every document passes (275 citations in 32 documents). The default index
(`tools/browser/out/decls.json`) covers `SafeAgents` only, so without the option the 29 citations of
trial names are reported.

**Done 19 December 2026, about 06:55 UTC: task 2.18, the batch move.**
`SafeAgents/Metrics/Goals.lean` is split into `SafeAgents/Models/Goals.lean` (`Meaning`, `GoalSpec`,
`GoalPolicy`, `AimPolicy`) and `SafeAgents/Power/Metrics.lean` (`hit`, `gac`, the sequence
capability, `capability`, their lemmas), with root files `SafeAgents/Models.lean` and
`SafeAgents/Power.lean`; no statement changed, no rename; `Metrics/` is gone. Import lines of the
library and the trial (`Trial/Models/Humans.lean` imports `SafeAgents.Power.Metrics` itself); layer
rules in `scripts/check_sources.py` (check 4); the browser regenerated; cited lines and modules
updated, with a dated line in each document that names the old file; plan: task 2.18 Done, the L6
amendment, decision 17 (trial files that read `Power/Metrics` candidates:
`Trial/Models/Humans.lean`, `Inputs.lean`, `Trial/Mind/Assist.lean`). Gate: GATE-OK with the same
counts as before (1498 `SafeAgents`, 5664 `Trial` declarations); `check_cites.py` reports only the
29 earlier problems (namespaces of trial files, absent from the dump). (The claims audit, line
numbers and the move of the note followed; see above.)

**Done 19 December 2026, about 06:45 UTC: task 2.19 (b), the parallel product** (`9aba5b7`). Public
`Trial/Power/Parallel.lean` (1489 lines, all proved, in the audit) and
`Trial/Power/ParallelOpen.lean` (one statement, `par_split`, independence, checked by the kernel on
the example; nothing imports it); result and review in `notes/parallel-product.md`, Section 7; plan:
task 2.19, Done (b). Proved: `par_wf`, `par_rankLaw` (sum of the ranks under the guard),
`par_timeInState`, `par_instantSubmoves`, `par_hold_inl`/`_inr`, and `par_reach_ok` (the guard cuts
no reachable state; it was marked S). Kernel facts as specified: the order at ties changes a pair
goal (1 against 1/2); the state-wise optimum reads the pending draw (1 against 1/2). Findings: where
a component ends inside an event the product stops (question D27, default: as in the trial);
independence needs commutative scalars and `WaypointBeforeEnd`. The proof of `par_split` (300 to 500
lines estimated) is left for part (c), before task 3.8. No change of the core. Gate: GATE-OK (1498
`SafeAgents`, 5664 `Trial` declarations), 45 s.

**Done 19 December 2026, about 02:15 UTC: the remedy of task 2.17** (`939c408`). Public
`Trial/Eval/Layers.lean` (619 lines) and `Trial/Examples/GridLayers.lean` (86 lines), all proved, in
the audit; result and review in `notes/design-examples.md`, Section 9.7; plan: L15 result and task
2.17 Done. The table by layers of the rank (a keyed trie per layer) equals `tableValue` with no
condition; the check by a mask of keys equals `closedB` for an injective key, an exact check with no
condition; the listing by layers evaluates in the kernel and passes `closedB` under the rank law (an
exact listing needs nothing else). Grid of 2,440 states: check 7 s (before 38 s), table 30 s (21 s
of it the arithmetic of the staged step), listing 8 s; every figure grows at most 1.2 times as fast
as the states. No change of the core; a change of `Core/Eval` is a candidate of a second core batch.
The kernel still stops tables at about 100 layers. Gate: GATE-OK (1498 `SafeAgents`, 5160 `Trial`
declarations), 82 s.

**Done 19 December 2026, about 01:50 UTC: tasks 2.4 and 2.7** (assistance games; active
inference). Public `Trial/Mind/Assist.lean` (624 lines) and `Inference.lean` (926 lines), all
proved, in the audit; `AssistOpen.lean` (two theorems proved from the statements of task 5.2) and
`InferenceOpen.lean` (one statement, `sophFixed_eq_linear`), which nothing imports; results in
Section 8 of `notes/assistance.md` and `notes/active-inference.md`; plan: Done paragraphs; status
lines in C39, C40. Every number of the examples computed by the kernel equals the specification's.
No change of the core or of a trial file. Findings for Checkpoint 2: the principal's own
discounting inside a utility goal changes the assisting policy, and with two weights the optimum
at the start and the procedure at the filter differ (C40); an EFE rule needs action values at a
belief, so it recurses on records and not through `Staged`; with the pre-event state as hidden
state the ambiguity term vanishes; the costs over ℝ are not derived (the table equals
`Real.logb 2` on the powers of 2 that occur). Gate: GATE-OK (1498 `SafeAgents`, 4901 `Trial`
declarations).

**Third five-hour limit, 18/19 December:** a usage limit stopped agents (8) (phase 2 of tasks
2.4/2.7; `Trial/Mind/Assist.lean` and `AssistOpen.lean` compiled, untracked; `Inference.lean` in
private scratch) and (9) (the specification of the remedy of task 2.17; prototypes and timings in
private `drafts/task-2.17/`, no note section yet) at about 21:35 UTC; their files are backed up
privately (`2236dc0`). The limit reset at 01:20 UTC, and both agents were resumed with SendMessage
at about 01:30 UTC. Prototype timings of the remedy on the grid of 2,440 states (agent (9), not
yet reviewed): the check 38 s → 6.9 s (bitmask of keys), the table 56 s → about 26 s (layers with a
keyed trie per layer; the staged step alone costs 19 s), the listing from the start state evaluates
in 8 to 22 s.

**Checkpoint 2 note, first draft (18 December 2026, about 21:00 UTC):** private
`drafts/checkpoint-2/CHECKPOINT-2-draft.md` (`5a373cd`), modelled on `checkpoints/CHECKPOINT-1.md`:
the criteria table, a table of the tests of L1 to L17 with their verdicts, 14 awkward spots, the
candidates for a second core batch (none made), the comparison of question 13, L9 with C34 and C19,
class B, the new questions C30 to C38 and D22 to D26. Finalised and published on 19 December 2026
(see the entry at the top).

**Done 18 December 2026, about 20:55 UTC: task 2.15** (model revision at one blind spot).
Public `Trial/Levels/Revision.lean` (1589 lines, all proved, in the audit); result
`notes/model-revision.md`, Section 9; plan: Done paragraph; status lines in C21, D11, D25, D26. The
value of one resolution of a sub-model is one input of the replacement form; the guarantee and the
ceiling bound the refined value, are exact without unresolved choices, and are not inputs of the
replacement form (the Lean form of the default of C21). Finding for Checkpoint 2: the core's
`withChoice` (and so `gacMinOver`, `gacMaxOver`) optimises at each move (x; e, y), source state
included, while a state policy reads (e, y); the ends are attained by state policies under
`OneSource` and need not be otherwise (D11). The empty `RevisionOpen.lean` of the agent was not
kept. Gate: GATE-OK (1498 `SafeAgents`, 4348 `Trial` declarations).

**Done 18 December 2026, about 20:45 UTC: tasks 2.5, 2.6 and 2.10** (the AI player's mind). Public
`Trial/Mind/Belief.lean`, `Code.lean`, `Embedded.lean` (all proved, in the audit) and `Open.lean`
(three statements for tasks 5.2 and 5.4, and three theorems resting on them, moved there at the
review; nothing imports it); result `notes/mind.md`, Section 10; plan: Done paragraphs, results
under L2, L3, L6, L12 and L14; status lines in C19, D10, D11. Memory is the record of the AI
player's own labels and actions (`withRecord`, no change of the core); given the record the filter
does not read the player's own policy, without a hypothesis of recall; every linear staged recursion
without factor and continuation value is the expectation of its contributions under the list path
law (`linear_value_eq_pathLaw`, L14; scope corrected at the claims audit), a candidate for the core.
The embedded player's closed value is 13/40 against the reopened ceiling 1/2. Open for the main
session: the tree-view link for `SafeAgents.Resp.treeView` (Section 10.6), and the kernel not
finishing the tree view of the toy from its start state. Gate: GATE-OK (1498 `SafeAgents`, 3935
`Trial` declarations).

**Done 18 December 2026, about 20:35 UTC: task 2.11** (the measurable layer in signature).
Public `Trial/Measurable/Signatures.lean` (859 lines; 14 statements without proof, for tasks 7.1
and 7.2, so not in the audit); result `notes/measurable-layer.md`, Section 9; plan: Done paragraph,
results under L2, L4, L7, L8 and L16; questions C36 to C38 (Stage 7, no default); status lines in
D5 and D6; the κ row of `NAMES.md` corrected. Every test passed with the core unchanged; sixteen
definitions that read only the information map, the menu or the law of a move are copied, since
they take the finite form as an argument. The finite layer is the discrete case of the measurable
one only for forms with `DrawOnly` (C37). Gate: GATE-OK (1498 `SafeAgents`, 3052 `Trial`
declarations).

**Second five-hour limit, 18 December:** a usage limit stopped agents (5) (phase 2 of tasks
2.5/2.6/2.10; `Trial/Mind/Belief.lean` 1278 lines, `Code.lean` 423, `Embedded.lean` 670, the last
not compiling) and (7) (phase 2 of task 2.15; `Trial/Levels/Revision.lean` 297 lines) at about
16:20 UTC; their files are backed up in private `drafts/task-2.5/wip/Mind/` and
`drafts/task-2.15/wip/` (`28d1df3`). The limit reset at 20:20 UTC, and both agents were resumed
with SendMessage at about 20:30 UTC.

**Five-hour limit, 18 December:** a usage limit stopped agents (5) (phase 2 of tasks 2.5/2.6/2.10;
`Trial/Mind/Belief.lean` 763 lines on disk) and (6) (the specification of task 2.11;
`notes/measurable-layer.md` 535 lines on disk) at about 11:30 UTC; both outputs were backed up in
private `drafts/task-2.5/wip/Mind/` and `drafts/task-2.11/wip/` (`12a48a8`). The limit reset at
15:20 UTC, and both agents were resumed with SendMessage at about 15:30 UTC. (The times written
here on 18 December before 15:30 were corrected to the commit times.)

**Done 18 December 2026, about 11:10 UTC: task 2.3** (the responsibility bridge, both
directions; ruling 49). Public `Trial/Resp/Unfold.lean`, `Embed.lean`, `Examples.lean`, all
proved, all three in the audit; result `notes/responsibility-bridge.md`, Section 10; plan: Done
paragraph, results under L13, L15, L16; status lines in questions C33, D7, D24; `DECISIONS.md`
Section 6 (the copies applied). The view's five statements hold for every model; the embedding's
image is well formed; the round trip gives the tree back up to renaming exactly for trees with
`PosProb` and `NoUnary`, for every flag wp. Not run: the comparison of the view's likelihoods with
the path law (task 4.1, by the specification), the transfer of degrees along renamings (task
4.2). Gate: GATE-OK (1498 `SafeAgents`, 3052 `Trial` declarations).

**Done 18 December 2026, about 11:00 UTC: tasks 2.9 and 2.13** (public
`Trial/Levels/Hierarchy.lean`, `Entity.lean`, `MacroWeight.lean`; result
`notes/two-level-models.md`, Section 9; plan: Done paragraphs, results under L1 and L7; status
lines in questions D22 and D23). At the review the one statement without proof,
`macroForm_weight`, was moved to `MacroWeight.lean`, so `Hierarchy.lean` is in the audit;
`Entity.lean` is not, since it imports `Trial/Steer/Strategic.lean`. The check of `Hierarchy.lean`
peaks at about 13 GB (the kernel check `coarse_wf` alone adds about 6 GB, measured at the review);
`scripts/gate.sh` now builds `Trial.Levels.Hierarchy` alone before the rest of `Trial`, since Lake
builds modules in parallel and the container has 16 GB without swap. Gate: GATE-OK (1498
`SafeAgents`, 2411 `Trial` declarations), with the unfinished `Trial/Resp/` files of task 2.3
present and compiling.

**Weekly limit, 12 to 18 December:** the weekly usage limit stopped agents (3) (task 2.3 phase 2,
agent `a8ba94d3f70cf9cbf`) and (4) (tasks 2.9/2.13 phase 2, agent `a6a6db5f5e7efe404`) at about
19:25 UTC on 12 December; it reset on 18 December at 10:00 UTC. Their last private commits:
`055d577` (2.3: `treeView_wf` proved) and `ad4e859` (2.9: `Hierarchy.lean` complete with the
example). Their unfinished public files (`Trial/Resp/`, `Trial/Levels/`, Section 10 of
`notes/responsibility-bridge.md`) stay untracked or uncommitted, backed up in private
`drafts/task-2.3/wip/` and `drafts/task-2.9/wip/`; `sorry` then: `Embed` 7, `Examples` 1,
`Hierarchy` 2. Both were resumed with SendMessage on 18 December at about 10:35 UTC. Agent (5)
(`a5abec1b681ad4bf3`, tasks 2.5/2.6/2.10, the specification) was resumed at about 10:55 UTC. The
hourly check-in task (`trig_01JV2N5RXe5dEhruy59FE5FU`) kept firing meanwhile; deleting it is left to
the user.

**Overnight:** a usage limit stopped all agents at about 23:00 UTC on 11 December; it reset at
03:20 UTC on 12 December, and the two check agents were resumed at 03:30 UTC.
A second usage limit stopped the three agents of part (f) and task 2.2 at about 05:00 UTC on 12
December; it reset at 08:20 UTC, and all three were resumed at 08:30 UTC.

**Part (e) of task 2.1: redone (done 11 December, about 23:00 UTC).** The user: "all these findings
should of course be formalised in lean". Private `drafts/part-e/`: every reading of an axiom is a
predicate of its own (87 readings, 9 neighbouring statements, the alternatives of two rules of
reading), no default; `Findings.lean` has 37 statements `def … : Prop` (to be proved in Phase A);
the eight files compile with `./lc.sh` (order: Common, AxiomsC, I, P, T, L, FirstTheorems,
Findings). The main session updated the passages that still called question 2 of Section 11.3 open
(withdrawn by ruling 46; questions 1 and 3 answered by rulings 41 and 43); all eight files compiled
again after that. `spec-e.md` was sent to the user (12 December, about 03:50 UTC) for the review of
the statements.

**Ruling 48 (11 December, about 22:00 UTC):** "the framework must use a fully general type of
duration law. the current world time can easily be assumed part of the state since models are
acyclic anyway." Recorded in `DECISIONS.md`; applied to plan task 2.19, `notes/model-design.md`
Sections 2.3 and 2.14, and `notes/what-belongs-where.md` (entry 48). **In the core since 12
December, about 04:30 UTC (public `da12471`),** as the core batch of Checkpoint 2, after an
independent check (private `reviews/2026-12-11-ruling48/CHECK-ruling48.md`: no statement changed for
the finite family, all 1246 declarations compared; `TimeInState` was wrong, since a fixed duration
on every move excluded every form with a sub-move, and now puts the duration on the moves that end
an event; ten corrections, all applied). The gate passes (1498 / 567 declarations); `Trial`,
`Examples`, `Audit` unchanged; cited lines of `checkpoints/CHECKPOINT-1.md` updated; declaration
browser regenerated.

**Lean (this container):** Lean 4.36.0 via elan; `lake exe cache get` done; `lake build` passes
(about 37 s); `lake build Trial` passes with 10 known `sorry` plus 28 in `Trial/Steer/` (statements
of the steerability note) plus 7 in `Trial/Aspiration/` (statements of the aspiration paper, for
task 9.2) plus 1 in `Trial/Levels/MacroWeight.lean` plus 14 in `Trial/Measurable/Signatures.lean`
(statements for tasks 7.1 and 7.2) plus 3 in `Trial/Mind/Open.lean` (statements for tasks 5.2 and
5.4) plus 1 in `Trial/Mind/InferenceOpen.lean` (a statement for task 2.7) plus 1 in
`Trial/Power/ParallelOpen.lean` (`par_split`, task 2.19 (b)) (the audit covers 5664 `Trial`
declarations) (GameTheoryBridge.lean:409; Power/Sync.lean 805, 810, 817, 828, 848;
Power/Operations.lean 313, 454, 463, 1483). Part (e) drafts compile with `flock /tmp/lean.lock
./lc.sh <file>` in private `drafts/part-e/` (about 22 s). One Lean process at a time (`flock
/tmp/lean.lock`).

**Agents running (if this session is gone, restart each from its brief and its PROGRESS.md):** (1)
tasks 2.12 and 2.17: done, see below; (2) tasks 2.8 and 2.16: done, see below; (3) task 2.3 (the
responsibility bridge, both directions; ruling 49): done, see above. (4) tasks 2.9 and 2.13 (two-
level models): done, see above. (5) tasks 2.5, 2.6 and 2.10 (the AI player's mind; agent
`a5abec1b681ad4bf3`): done, see above. (6) task 2.11 (the measurable layer; agent
`ab10333b9bfd9d114`): done, see above. (7) task 2.15 (model revision; agent `a1fc251063b26032c`):
done, see above. (8) tasks 2.4 and 2.7 (agent `a4c7425bd07ce86c8`): done, see above. (9) the remedy
of task 2.17 (agent `a1b691ab6c7ddcc19`): done, see above. (10) task 2.19 (b), the parallel product
(agent `ad40a1f353165a776`): done, see above. (11) the claims audit of Checkpoint 2 (rule 34; agent
`a54ef36baa94a1e75`): done at about 02:30 UTC, report private `drafts/checkpoint-2/claims-audit.md`
(`689a94c`): of 104 claims of Sections 1 to 6 of the draft, 63 correct, 29 needing a correction, 11
lacking a citation, no wrong name. Two claims were false (the grid of task 2.17 is checked for the
table, not shown well formed; the model files that read `Power/Metrics` candidates are
`Trial/Models/Humans.lean` and `Inputs.lean`, not `Trial/Models/Goals.lean`, also corrected in the
private plan of task 2.18), and the core was changed by two batches in Stage 2 (the model-design
batch of 9 and 10 December and that of ruling 48), which the draft now states. All corrections are
made in the draft (`2b5ce89`), and the scope of `linear_value_eq_pathLaw` (factor 1, continuation 0)
is corrected in the plan (L14), `notes/mind.md` and here. Audit of 2.19 (b) and 2.18 after them.

**Ruling 49 (12 December, about 13:20 UTC): task 2.3 with the wrapper.** The user noted that the
worlds of the responsibility library (`Responsibility/Examples/`: `Fig1`, `Climate`, `Hook`,
`Counterexamples`, …) need no rewriting once a wrapper exists, and answered "yes, add the
wrapper". Recorded in `DECISIONS.md` and `notes/what-belongs-where.md`; plan task 2.3 now also
holds the embedding tree → model (Section 5.7; C6 default), its statements (well formed; round
trip up to renaming, D7), one or two embedded library examples, and the degree of a C4 variant
over ℚ; the trial imports the real library in place of the structural copy `TreeTarget` of
`Trial/CoreSketch/Views.lean`. Reading and building `Responsibility/` is allowed (`lake build
Responsibility`, under flock); editing it is not. Under way: the specification first
(`notes/responsibility-bridge.md`, agent (3) below), then the trial (`Trial/Resp/`).

**Usage limit 12 December, about 14:20 UTC, and the weekly limit is near (the user, 18:30 UTC:
"keep pushing and updating HANDOVER very regularly").** All four agents stopped; the limit reset
at 18:20 UTC. Resumed at 18:35 UTC, in this order of priority: (3) task 2.3 spec (the user's own
request), (1) tasks 2.12/2.17, (4) tasks 2.9/2.13 phase 2. **Held back, not resumed:** (5) tasks
2.5, 2.6, 2.10 (spec; it had only read the plan and the questions, no output yet); resume it with
SendMessage when the others are done. If this session is gone: restart each agent from its brief
and its private `PROGRESS.md`; agents commit privately without pushing, so the main session pushes
the private repository after every event, and backs up untracked public outputs to private
`drafts/task-*/wip/` (never commits them publicly before review and the gate).

**Usage limit 12 December, about 09:30 UTC:** the agents of tasks 2.12/2.17 and 2.8/2.16 stopped
right after starting; the limit reset at 13:20 UTC and both were resumed at 13:25 UTC.

**Done 12 December, about 19:10 UTC: tasks 2.12 and 2.17** (public `Trial/Examples/Design.lean`,
`Trial/Examples/Grid.lean`, through the gate, both in the audit; result `notes/design-examples.md`,
Section 8): the counterexamples (a) to (d) and the three pitfalls proved (example (a) is the
step's own, the note's remark not being public); the grid of 2,440 states takes about two minutes
to check, the lookups dominate the table, and `reachableStates` does not evaluate in the kernel
(plan L15 "Result (task 2.17 …)"); the remedy (a table by rank layers or a search tree) is open.

**Task 2.3, phase 1 done (about 19:00 UTC):** the specification `notes/responsibility-bridge.md` is
reviewed and committed (`5b71bbe`); questions C33 (the waypoint flag of an embedded tree, no
default, needed at task 4.4) and D24 (a copy of `GTree.PosProb` in the trial, default);
`DECISIONS.md` Section 6 records the copies under plan rule 28. Phase 2 (`Trial/Resp/`) running.

**Done 12 December, about 13:50 UTC: tasks 2.8 and 2.16 (aspiration)** (public
`Trial/Aspiration/SetValued.lean`, `Trial/Aspiration/Rule.lean`, through the gate; specification
and result `notes/aspiration.md`): the tests of L12 and L6 pass; the test of L3 found that the
core's `GameSig.withMemory` gives every move the memory choice, so that a form with a chance draw
is well formed only with one memory, and the trial's variant restricted to a set of movers serves
(plan L3, "Result (task 2.16 …)"; a change of the core for the second batch, which the checkpoint
note reports); 7 statements left for task 9.2; question C32 (no working default, not blocking).

**Done 12 December, about 10:00 UTC: task 2.2 (steerability)** (public `Trial/Steer/Strategic.lean`,
`Trial/Steer/Sequential.lean`, through the gate; specification and result `notes/steerability.md`):
the tests of L6 and L12 pass without a core change; the strand reads nothing of
`Metrics/Goals.lean`; 28 statements of the note left as `sorry` for task 4.5; questions C30, C31.

**Done 12 December, about 08:50 UTC: part (f) of task 2.1, the shape tests** (public
`Trial/Power/Shape.lean`, through the gate; result in `notes/power-axiomatics.md`, Section 6.5):
all five pass against the core as it is; the joint recursion of decision 13 is local under two
hypotheses on the rule, and what depends on the source state is the induced rule. Task 2.1 is
done except for the user's review of the statements of (b) to (e).

**Done 12 December, about 09:00 UTC: the comparison of question 13** (private
`drafts/part-f/COMPARISON-q13.md`; sample `drafts/part-e/PredicateSample.lean`, compiled): applied
as worded, the criterion gives the type (public `notes/power-axiomatics.md`, Section 6.5; plan
Section 10, question 13); not checked independently; for the checkpoint note.

**Done 12 December, about 05:00 UTC: the gap proposals.** The independent check (private
`reviews/2026-12-10-weaker-forms/gaps/check-gaps/CHECK-gaps.md`) found no proposition wrong and
two statements wrong as written (the condition "equally many goals" in (I6-D-SG); N20 at level T,
which holds only for some inner functions), each with an exact counterexample; its 35
corrections are applied to `GAPS.md`, texts R1 to R6 are merged into the report on weaker forms,
and the public register `notes/normative-parameters.md` has the checked wording (N5, N6, N7,
N17 to N20; Section 6).

**Order of work before Checkpoint 2** (plan Section 7.4, Stage 2: "task 2.14 at the start; then task
2.1; then the other trials; task 2.18 last"): part (f) of task 2.1 (the shape tests of Section 6.2
and the report that compares the two representations of the domain; its specification is
`notes/power-axiomatics.md`, Section 6.5, written 12 December; the Lean file
`Trial/Power/Shape.lean` and the comparison are being done by two agents); the other trials of
Stage 2, tasks 2.2 to 2.13 and 2.15 to 2.17, each a step under plan Section 8.7 (specification
first; open points with a working default may start); then the batch move of task 2.18; question 13
(predicate or type for domains; decided by its criterion, which compares parts (c) to (e)); a claims
audit (rule 34); the checkpoint note (it proposes to move what remains of B3, the optional exact
module, to the examples of Stage 3; `notes/questions.md`, B3, status of 11 December); the user's
review of the statements and approval of the freeze.

**Done since the takeover (10 to 12 December):** ruling 44 (weaker forms of the failed axioms:
private report, checked independently, sent; plan task 3.11; `notes/normative-parameters.md`,
Section 3a); the note on normative parameters; catalogue parts AG, FC and IT, each checked
independently with all corrections applied (private `ca24d01`, `fc0f05a`, `7af1fdf`, `030dd24`;
public registers `6d68bcc`, `e7e6fc9`; Theorem S now has the hypothesis that a free binary choice
differs from no choice; IT-28, IT-6, FC-7, B-27, FC-24, L0, L4, IT-25 corrected); the datum at a cut
in the other orders (private part AG, Section 4.8, Proposition E′; spec Sections 6.6 and 6.7);
**ruling 47** (no sequential composition in the composition axioms; serial product rejected; the
independent parallel evolution; the synchronous product as its sampling at ticks), recorded and
applied, its results (private report on weaker forms, Section 2.10) checked independently with all
16 corrections applied (private `7ff90a5`; public `45c0f46`). All reports and corrected parts were
sent to the user. The hourly scheduled check-in (`trig_01JV2N5RXe5dEhruy59FE5FU`) is still active:
deleting it was refused by the session's permission check, so it is left to the user; when it fires
with nothing to do, the answer is one line. (Times in this file before 20:50 UTC on 10 December were
corrected from the commit times.)

## 1. What this project is

A Lean 4 / Mathlib library (root namespace `SafeAgents`) giving one formal framework for EMPO
human-power metrics, steerability, responsibility, assistance games and world-model updating.
The governing document is `plan.md` (kept up to date; read Sections 1 to 4 first). The register of
decisions is Section 6 of the plan and, from Checkpoint 0 on, `DECISIONS.md`.

## 2. Repositories

| Repository | Visibility | Role | Access needed |
|---|---|---|---|
| `mensch72/lean_safe_agent_design` | public | this repository: the framework | push |
| `mensch72/-claude-sandbox` | private | private storage across sessions: unpublished literature, agents' raw reports | push |
| `mensch72/responsibility_theory` | private | the original of the responsibility library; frozen at `3b9918d` since 3 December 2026, its Lean sources now live here as `Responsibility/` | none (do not touch) |
| `elazarg/GameTheory` | public | external game-theory library (Lean `v4.36.0`), to stay compatible with | read (anonymous clone) |
| `RuizSerra/revealing-goals` | public | source of the copied library `RevealingGoals/` (branch `lean-v2`, commit `56efe0f`; MIT licence) | read (anonymous clone) |
| `mensch72/chatlog` | — | passive chat log, written by a hook; ignore it | none |

Working branch of this repository: `claude/focused-albattani-qeqytd` (since the takeover of 10
December 2026; it continues `ccr-bf0cd22b-nf1891`, which continued `claude/sweet-gates-o2r9qv`).
In the private repository `main` is the storage branch (the user's decision, 3 December 2026).
**It is out of date:** it was last fast-forwarded on 3 December 2026, and since then all private
work is on the session branches of the private repository (`ccr-bf0cd22b-nf1891` until the
takeover, now `claude/focused-albattani-qeqytd`), because a session may push to its assigned
branch only. Whoever takes over reads the private material from the newest of these branches;
bringing `main` up to date is a fast-forward and needs the user's word. A new session may be
assigned another branch name; then start that branch from the latest one (now
`claude/focused-albattani-qeqytd`).

Pull requests: #1 (Checkpoint 0) and #2 (Checkpoint 1; merged by the user on 3 December 2026, at
commit `e9b5356`) are merged into `claude/sweet-gates-o2r9qv`, the default branch. The working
branch was then restarted from the default branch; it holds the commits made since the merge (plan
Version 3, the notes on the axiomatics, the copy `RevealingGoals/`). They are in no pull request:
the next one is opened at Checkpoint 2, from `claude/focused-albattani-qeqytd`.

## 3. Setting up a fresh container

```bash
# Lean toolchain manager (the toolchain itself is fetched on first use)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cd lean_safe_agent_design
lake exe cache get      # prebuilt Mathlib, about 7 GB, 10 to 15 minutes
lake build              # the main library
```

Lake also fetches GameTheory (`elazarg/GameTheory`, pinned at the tag `v4.36.0`) and its dependency
on first use; the default build compiles nothing of them. `lake build Trial` compiles the 23 modules
of GameTheory that the trial bridge imports (about 30 s).

Unpublished background material is not in this public repository. Restore it from the private
repository (see `literature/README.md` for what belongs where):

```bash
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The paths are listed in `.gitignore`; never commit them here.

## 4. What the user has decided (beyond the plan as first written)

- Repository: `mensch72/lean_safe_agent_design`, public, Apache 2.0, root namespace `SafeAgents`.
- No continuous integration (too slow and too expensive).
- Pull requests only at checkpoints; frequent automatic reviews must be avoided. Between
  checkpoints, push to the working branch without a pull request.
- `plan.md` is a living document: keep it up to date.
- Goals: both reach-type goals (sets of states, as in the EMPO paper) and waypoint-sequence goals
  are supported from the start.
- Rank: the only condition is r(x′) < r(x) for the state x′ after a move from x; pre-event states
  need no rank. The purpose of the rank is finiteness.
- Ambiguity agent in the finite layer: an ordinary mover with finitely many actions, each selecting
  one distribution.
- Goal weights (the measure on goal labels induced by Ψ): a general weight function into the
  field K from the start, not only the uniform one.
- Time box for Stage 0: 12 hours. Stop at Checkpoint 0 for the user's approval.
- Maturity of the materials: only the responsibility material and the ADT 2026 version of the EMPO
  paper are mature and must not be changed without very good reason. Everything else (plan, design
  document, notes, drafts) must be made to fit together consistently; that is part of this project.
- Proposed amendment of the EMPO scales ("probably"): a factor 1/ζ in front of I_h(s), 1/ξ in
  front of P(s), and 1/(ηρ) in front of L(s_t).
- Decided at or after Checkpoint 0 (3 December 2026): ambiguity is resolved per true state
  (`AmbiguityObservesState`); the responsibility library lives here as the Lake library
  `Responsibility` (never touch the original repository); the notes are public; decision 15 and
  rule 8a (characterisations are a main activity; established theorems that Mathlib lacks enter
  as named hypotheses in Mathlib form, never as `axiom`); `EventGameForm` carries no payoffs
  (`Criteria` is planned); L4: ρ = 1 is the default; the characterisation of the steerability
  aggregate (C14) is to be proved.
- Decided at Checkpoint 1 (3 December 2026), all recorded in the plan and notes:
  - Coarse levels of a hierarchy may be continuous too; for EMPO, humans are modelled only by
    goal-conditioned policies from information states to action distributions; a human's own world
    model is optional (plan Section 5.10).
  - Every single-level model contains all of its level's players (decision 14). Question B4 is
    reformulated: which events enter a trajectory goal's event sequence. No new parameter (such as
    per-human waypoint flags) may be introduced, since trajectory goals were introduced to remove
    one; the answer is to follow from axioms (the user's intuition: recursive computability forces
    every event to enter). The freeze of decision 1 is postponed to Stage 3.
  - All formulas are to be derived via characterisations from axioms; no formula of the count
    (unequal step lengths, weights of states, humans, actions) is fixed before that. The user's
    draft on weighted metrics is in private storage (`drafts/weighted-metrics.md`), a draft, not
    a decision.
  - Workflow for characterisations (plan task 3.8, modelled on the responsibility work; the prompt
    log of that work is in private storage, `drafts/responsibility-session-prompt-log.pdf`): an
    abstract object with named operations; an axiom glossary; a loop driven by the user's
    questions, with prototype checks (p✓/p✗) before Lean; candidate formulas as rows of a verdict
    matrix; the user decides; fallback: impossibilities and a Pareto front.
  - Starting point: the EMPO paper's own setting and characterisations; then, on tree-shaped games
    with singleton goals, derive the trajectory-goal form (the count) from the same axioms, with
    the "greedy human policy" (aiming at the next state on the path) as a hypothesis; generalise
    that form first; the general goal-set version afterwards (`notes/power-axiomatics.md`).
  - Before the bridge step G0: axioms that select the paper's pragmatic GAC choice f = id,
    F = γ_h · id. Candidates (CF), (CR), (CD), and within-step multiplicativity as a replacement
    for (CF) (gives p^a; the user conjectures higher-level axioms fix a = 1).
  - Finding (to become an impossibility theorem): with within-step multiplicativity, (I7) on
    one-shot synchronous products forces γ_h = 1, against (C3). The published proof of the IP
    proposition assumes GAC(g¹ × g²) = GAC(g¹) GAC(g²), which fails for three reasons (question E2
    in `notes/questions.md`). The user's working view: keep (C3) over (I7) (reason: with
    γ_h^ζ > γ_r the robot would commit to everything at time zero); look for a weakened (I7)
    (undiscounted, or over sequential composition; the sequential composition was ruled out on
    11 December 2026, ruling 47).
- Plan Version 3 (3 December 2026; plan Section 1.6), written after a day on which code was begun
  before its design was settled:
  - **Axioms first, formulas later** (decision 16). Stage 3 has Phase A (tasks 3.8, 3.4, 3.5: what
    the axioms imply) and Phase B (tasks 3.1, 3.2, 3.3, 3.6, 3.7, 3.9, 3.10: formulas and their
    consequences). Task 2.1 defines no metric formula: it is the trial of the statements of Phase A
    (the data, the first domain, the abstract objects, the operations, the 35 axioms, the first
    theorem statements). The paper is the source: no restating it in notes.
  - **Domains** (decision 16; the user's idea, from social choice theory): every axiom and every
    characterisation names its class of models. The paper's setting is the first domain, a class of
    event game forms with their goal and policy data, not a type beside the core. Its Lean
    representation (a predicate, or a type with an interpretation map) is written both ways in the
    trial of task 2.1; the user left the choice to the project, which makes it at Checkpoint 2 by
    the criterion of question 13 of plan Section 10 (least code beyond the mathematical statements;
    on a tie the predicate) and reports it in the checkpoint note.
  - **Withdrawn**: the claim that Phase A needs no core and may begin before Stage 2 ends. All of
    Stage 3 starts after Checkpoint 2.
  - **Libraries** (decision 17; the user's answers to questions 11 and 12, 3 December 2026): the
    core `Core/`, which keeps the event game form; `Models/` for every other type of model and the
    model-like data (goals, the humans' policy models, domains, operations on models; planned:
    `Models/Sync`, `Models/EFG`, `Models/Macro`, `Models/Hierarchy`, `Models/Agents`,
    `Models/Flows`); the strand libraries `Power`, `Steerability`, `CIRL` next to
    `Responsibility`, each with `Axioms` and `Metrics`. All are folders of the one Lake library
    `SafeAgents`. Files move only in the batch of task 2.18 (one existing file:
    `Metrics/Goals.lean`; done on 19 December 2026).
  - **Step protocol** (plan Section 8.7, rules 35 to 40): specification before code; open points are
    asked, not assumed; statements before proofs; nothing that does not compile enters the
    repository (drafts stay outside it, in private storage if they must survive); one step at a
    time; a change of the plan is one recorded batch.
  - Scalars as decision 15 says: the generic field wherever possible, ℝ only for necessity. Order of
    the levels: GAC, IP, PP, TP, LP. The channel-capacity measure is always `KlyubinEmpowerment`.
  - The goal-revelation development (Ruiz-Serra, Gavenčiak, Heitzig; MIT licence) is copied as the
    Lake library `RevealingGoals/` (plan task 3.10 (a); credit in `RevealingGoals/README.md` and
    `NOTICE`). It builds unchanged, outside the default build; `lake build AuditRevealingGoals`
    audits its axioms.
  - **No Lean work on the axiomatics before Stage 2 has begun**, and then only as task 2.1 with its
    specification agreed (rule 35). A file written too early, `Power/Axioms/Setting.lean`, was
    removed.
- Working mode (revised 3 December 2026, for cost): main session on a mid-priced model at high
  effort; no multi-agent workflows by default; single agents for well-scoped tasks (one per task,
  not panels), cheaper models for reading, merging and consistency checks; workflows only where
  the user asks or an independent check pays. Push often; maintain this file.

## 5. State of the work

**Now.** Stage 2 (trial definitions; plan Section 7.4). Checkpoint 1 is approved (the user merged PR
#2 on 3 December 2026), and so is plan Version 3, with the user's answers to questions 11 to 13 of
plan Section 10 (same day). Commits that change Lean go through `scripts/gate.sh`.

**The batch that applies the user's rulings of 3 to 10 December 2026 is complete** (10 December
2026): the core, the trial library, the plan and the registers follow `notes/model-design.md`. The
paragraphs below up to Section 6 are the log of Stage 2 before the batch and name data that are
gone (`PowerData`, the goal-averaging measure); the entry of 10 December 2026 at the end of this
file says what the batch did, what it found and what waits for the user, and plan Section 1.6 has
the same in short.

Task 2.14 (the trial bridge into GameTheory) is done: `Trial/GameTheoryBridge.lean` compiles a
well-formed real game form into GameTheory's `FOSG.Game`, with every proof field of GameTheory's
structures proved and one statement (the law of the state, `toFOSG_stateLaw`) left as `sorry`.
Result for the core: L3, L4 and L7 need no change. The file's header lists the changes to the sketch
data, the awkward spots (for the note of Checkpoint 2) and the declarations of GameTheory it uses
(for the message to the maintainer, which question B7 postpones until a bridge theorem is planned).
GameTheory is a Lake requirement since this task, pinned at its tag `v4.36.0`.

Task 2.1 (a) (the data that the power metrics read) is done: `Trial/Power/Data.lean`, specified in
Section 6.1 of `notes/power-axiomatics.md`; no `sorry`. It has the record `PowerData` (humans, AI
players, goal labels, goal weights, goal-averaging measure, weight on the states, goal-conditioned
policies), its laws, the flat case, and Assumption A of the trajectory-power note as
`EventGameForm.LandingBound`. Two awkward spots for the note of Checkpoint 2, both in the file's
header: the goal-averaging measure is indexed by the state while a profile reads the information
state (`PowerData.AvgReadsInfo`); and Assumption A at waypoint moves is stronger than the note's
form where an event has several sub-moves (question E12).

Task 2.1 (b) (the first domain in both representations) is done: `Trial/Power/Waypoints.lean` (the
kernel of the waypoint chain, `nextWaypointAt`; no `sorry`) and `Trial/Power/Sync.lean`, specified
in Section 6.2 of `notes/power-axiomatics.md`. As a type: the paper's stochastic game form
`SyncForm`, the model `SyncModel`, and the interpretation `SyncForm.toGame`, `toProfile`,
`SyncModel.toPowerData`. As a predicate: `IsSync G D r stage`. Six statements are `sorry` and
wait for Stage 3 (task 3.1): well-formedness of the image, the image lies in the domain, and the
correspondence of the waypoint chains (`SyncForm.toGame_nextWaypointAt`); tests by evaluation with
one and with two humans support them. Part (a) was corrected in this step: `PowerData.WF` now asks
legality of the human's own part of a goal-conditioned policy (`Profile.LegalFor`). The awkward
spots are in the header of `Trial/Power/Sync.lean`. The user reviews the statements of parts (b) to
(e) before Checkpoint 2.

Task 2.1 (c) (the abstract objects) is done: `Trial/Power/Objects.lean`, specified in Section 6.3 of
`notes/power-axiomatics.md`; types only, no formula, no statement, no `sorry`. Each level (GAC, IP,
PP, TP, LP) and the trajectory count is a structure with one field `val`, twice: on the models of
the first domain as a type (`SyncGACObject` and five more; the paper's arguments), and on event game
forms with the data of part (a) (`GACObject` and five more). The second list is at once the
signatures for event game forms in general and the objects of the first domain as a predicate: an
object is defined on all event game forms with data, and an axiom for a domain speaks about the
members only. `LPObject` takes the policy model and the path-law profile separately (decision 13),
and `CountObject` takes an aiming map; no object takes a rate. Part (b) was amended in this step
(Section 6.3 says why): `SyncForm` carries no time data, and the laws `SyncForm.WF` and
`SyncModel.WF` need no decidable equality (`SyncForm.JointAction` is a proposition;
`SyncForm.okPrefix_iff`, proved, ties it to the Boolean check). For part (e): the predicate needs
the definitions that fix the path-law profile and the aiming map in the first domain; they are
stated there.

**The user's ruling on the discount factor (3 December 2026; recorded in Section 6.3 of the note).**
A discount factor is a parameter that may or may not occur in a power metric; it is neither a datum
of a model nor a parameter of the domain, and the same holds for the occupation mass of one step.
Part (c) had made both parameters of the domain; this is undone. The predicate is `IsSync G D r
stage` and `InSyncDomain G D`, with no clause on discount weights or occupation: these fields of an
event game form are data that the first domain does not constrain. `SyncForm.toGame F factor mass`
keeps its two arguments as the time model that the interpretation gives the image (they matter only
for the embedding theorem of task 3.1). In part (d), `IsSync.prod_nextWaypointAt` is stated for a
rate at which neither component is discounted, and the discount weights and the occupation of
`EventGameForm.syncProd` are those of the first component by an arbitrary choice. `IsSync` now
implies neither `EventGameForm.InstantSubmoves` nor `EventGameForm.WaypointBeforeEnd`. Open for part
(e): how an axiom or candidate with a discount parameter is written on the predicate representation,
where the discount weights are unconstrained (Section 6.3, "Open after the ruling").

Task 2.1 (d) (the operations on models) is done: `Trial/Power/Operations.lean`, specified in Section
6.4 of `notes/power-axiomatics.md`. On a `SyncModel`: `addGoal`, `addHuman` (a bystander), `delay`,
`prod`. On an event game form with data: `PowerData.addGoal` and the product (`GameSig.prod`,
`EventGameForm.syncProd`, `PowerData.prod`). Proved: `SyncModel.addGoal_wf`, `delay_form_wf`, and
`delay_not_wf`, which says that a delay (the example in the footnote of (I6)) leads out of the first
domain, because the new state lies in no goal. Seven statements are `sorry` and wait for Stage 3
(task 3.8 (b)): the closure statements of `addHuman` and of the product in both representations, and
the two independence statements. The product is a partial operation (the user's ruling, 3 December
2026, which answers the added paragraph of question E2: "we only consider products with the same
time horizon"). Its definitions are total and unchanged. A time horizon is a predicate in both
representations, `SyncForm.HasHorizon F T` and `EventGameForm.HasHorizon G stage T`; proved in both:
the product of two models with horizons has the smaller horizon, and equal horizons are kept along a
play (`SyncModel.prod_hasHorizon`, `prod_horizon_eq`, `prod_terminal_eq`; `IsSync.prod_hasHorizon`,
`IsSync.prod_horizon_eq`). The axioms (I7), (P8), (T8), (L5) of part (e) carry the hypothesis that
the horizons agree; "one-shot" in (T8) and (L5) is horizon 1. The other operations of the printed
axioms (transfers, discounting all capabilities alike, prepending, swapping) act on value profiles;
no operation is defined for (T4). The header of the file counts the product in both representations:
2 definitions and 13 lines as a type, 5 definitions and 38 lines as a predicate. **Found, still
open:** `IsSync` does not imply `EventGameForm.WaypointBeforeEnd` (a state inside a round may have
no draw); the sentence of Section 6.2 that said so is corrected, and whether the predicate should
ask it is open (Section 6.4, result).

Stage 1 (the finite core; plan Section 7.4, tasks 1.1 to 1.12) is finished up to Checkpoint 1:
`checkpoints/CHECKPOINT-1.md` maps each task to its Lean declarations, records the claims audit
(rule 34, done by an independent reader; scopes corrected) and the questions for the user.
Checks at the checkpoint: full build, `lake build Trial Audit` (1,334 constants of the `SafeAgents`
modules, standard axioms only), `scripts/audit.sh`, `scripts/check_cites.py` (69 citations).

Open questions at Checkpoint 1: B3 (default: cyclic examples by an event cut with the proved
bounds) and B8 (default: offer game-free lemmas to Mathlib in one batch after the checkpoint) stand
unless the user objects; B4 is reformulated and left to the axiomatics (above).

Left for later stages by the plan: the parts of the trajectory-power note's Propositions 18 and 20
that need the discounted hitting function (Stage 3); the set-valued instance (task 2.8); checkers
for `PerfectRecall`, `TreeShaped`, `InstantSubmoves`, `WaypointBeforeEnd`.

Lean 4.36 / Mathlib notes from Stage 1: `if_pos`/`if_neg` are deprecated (use
`simp only [h, ↓reduceIte]`); `push_neg` is deprecated (use
`simp only [not_exists, not_and, ne_eq, not_not]`); `omit [...] in` goes before the docstring;
`decide +kernel` for examples over ℚ; lists built with `mergeSort` cannot be decided (use the
theorems); lines at most 100 characters (count characters, not bytes).

Stage 0 (set-up and representation choices) is finished; its record follows.

Done (public repository):

- `plan.md` Version 2: corrected from the register of discrepancies, the rulings of the project lead
  and the round-2 core design. Markers in the text: "(default; question …)", "Amendment (approved at
  Checkpoint 0, 3 December 2026; …)" (all 14 approved), "Open (…)". Section 1.5 explains them.
- `DECISIONS.md`: the long form of the representation choices L1 to L7 and L10 to L16.
- `NAMES.md`: terms, symbols and the map from literature names to Lean names.
- `SafeAgents/`: the main library. Since Stage 1 it holds the compiled core sketch of Stage 0
  (`Core/Dist`, `Core/Linear`, `Core/Eval`, `Core/Fin`, `Models/Goals` and `Power/Metrics` (since
  task 2.18; before, `Metrics/Goals`), `Bridges/Mathlib`, `Examples/Toy`); `lake build`. The tree
  view stays in `Trial/CoreSketch/Views.lean` until task 2.3 (`lake build Trial`).
- Tooling: `scripts/check.sh`, `scripts/audit.sh` (textual), `lake build Audit` (semantic axiom
  audit of `SafeAgents` and of the sketch), `scripts/check_sources.py` (import rules,
  reachability), `scripts/check_cites.py`, `tools/browser/`.
- `checkpoints/CHECKPOINT-0.md`: the checkpoint note with the questions for the user.

Done (private repository, `lean_safe_agent_design/stage0/`): the sixteen verified reports, the
draft notes, the design competition (proposals, judges, round 1, carrier experiments, round 2,
independent checks `design/judge3/FINAL-CHECK.md` and `design/final/FINAL-CHECK.md`), the plan
revision (`planrev/`: ten parts, change logs, rulings R1 to R12), all agent transcripts and task
outputs (`agent-logs/`, inventory in `agent-logs/INVENTORY.md`).

The notes (`notes/*.md`) are public since the answer to question A4 (3 December 2026).

Next: the recorded batch of `notes/what-belongs-where.md` (its Section 8). That note is the review
of 3 December 2026, made at the user's request, of what belongs to the world model, to the model of
the agents, to a metric and to a preference model; it records the user's rulings of that day (no
discount weights in an event game form; discount factors are parameters of metrics only; goal
integration with a measure that is not a probability; the behaviour primitives π_{−h}(g_h) and π_H
in place of goal averaging; products only for equal time horizons; no "instance" for a specific
model), the proposed designs for time and for behaviour, and the passages found. The four questions
B9 to B12 of `notes/questions.md` (the goal measure; Ψ and p₀; whether joint policies may be
correlated; who the "non-robot agents" are) are answered (4 December 2026), and the user added
rulings 8 to 11 on that day (the types of goals are common to the strand libraries; goal sets,
relevant humans, beliefs about behaviour and decision procedures are per robot; a metric may read
a whole hierarchy; models of partial scope must be natively possible, which overtakes the working
default of question C22). The batch now waits for the user's review of its specification,
`notes/model-design.md` (Sections 0 to 7 the design, Section 8 the batch file by file and in order,
Section 9 the open technical choices with recommendations and what is not settled). Nothing of the
specification is applied: no Lean file and no decision text is changed. The batch changes the plan,
the registers, `SafeAgents/Core/Fin.lean` with the files that depend on it, and the trial files of
`Trial/Power/`; of the review's batch only one item is applied, the wording ruling on "instance",
which depends on none of the four questions: a specific model is called a model or an example, a
set of models a class of models or a domain (plan Section 4.7), and the planned module
`Models/Instances` is `Models/Flows`. Part (d) of task 2.1 is closed (commit `520b97e`).

After the batch: part (e) of task 2.1 (the paper's 35 axioms as predicates on the abstract objects
and the domain; Q1 to Q3 as named hypotheses; the statements of the first theorems: the form of GAC
from (C1) to (C6), necessity at the IP level, the conflict of (C3) and (I7)), as a step under the
protocol of plan Section 8.7: first its specification in Section 6 of `notes/power-axiomatics.md`,
then its file in `Trial/Power/`. Section 6.4 of that note says which axioms apply an operation to a
model and which speak about value profiles; for the latter, part (e) states the realisation
questions. Then the report that compares the two representations of the domain, part (f), the other
trials of Stage 2, and task 2.18 last. Open axiomatics items are listed in
`notes/power-axiomatics.md`.

## 6. Where intermediate results are

Everything is pushed. A fresh container restores the working state with:

```bash
ln -s "$PWD/../-claude-sandbox/lean_safe_agent_design/stage0" /home/user/stage0
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The notes are in this public repository; the private repository keeps drafts in
`lean_safe_agent_design/drafts/`.

The agents' prompts and paths refer to `/home/user/stage0/`, hence the link.

## 7. Rules that are easy to forget

- No axiom is required, kept, dropped, wanted or chosen (ruling 46; plan rule 41; see the top of
  this file). The user has had to repeat this many times; do not make them repeat it again.
- `notes/normative-parameters.md` (the user, 10 December 2026): whenever a theorem, or a result
  on paper, proves a functional form that leaves a parameter, a function or another normative
  choice free, update its row in the same commit, naming the theorem and its status.
- Never touch `responsibility_theory`; the live copy of the library is `Responsibility/` here
  (plan Section 8.6). Build it with `lake build Responsibility`, one Lean process at a time.
- One Lean build at a time; memory is 15 GB (plan Section 8.2); `LEAN_NUM_THREADS=2`.
- Commit Lean changes only through `scripts/gate.sh` (full build, `Trial`, `Audit`, textual
  audit): `scripts/gate.sh && git add … && git commit …`. A pushed commit once broke the build
  because `&&` after a pipeline without `pipefail` always succeeds.
- Single files: `scripts/check.sh <file>` after building its imports.
- Citations: `python3 scripts/check_cites.py --index source --lib SafeAgents --lib Trial`
  (the default index, the browser's dump, holds `SafeAgents` only).
- Do not fix a formula or a decision the user has left open; write it as "Open" and ask. Private
  material (unpublished papers, the user's drafts) goes only to the private repository.
- Pull requests only at checkpoints, and only when the user asks.
- No model identifiers in repository files; British spelling; brief and precise text.
- The user, 10 December 2026: "when you resume, make sure you always push and keep the
  HANDOVER.md up to date frequently so that a different account can take over at any time."
  So: commit and push after every unit of work, in both repositories; write the state of a
  running task into this file (and, for private work, into a `PROGRESS.md` beside it) before
  starting anything long; never leave results only in a session. A background agent of one
  account cannot be resumed by another: its brief and its progress file must suffice to start a
  new one.

**Addition of 4 December 2026, later: Version 2 of the specification.** `notes/model-design.md` is
now Version 2 and replaces what Section 5 above says about its layout: Sections 0 to 9 are the
design, Section 10 the batch, Section 11 the open technical choices and three questions that only
the user can answer, Section 12 the list of what changed, finding by finding. It follows rulings 1
to 22 of `notes/what-belongs-where.md` and the three independent checks of Version 1 (mathematics,
Lean, conformance; saved in private storage, `reviews/2026-12-04-model-design/`). Every Lean
snippet of Version 2 compiles in the scratch files `lean-scratch-v2/` of that folder, which build
on the Lean reviewer's port in `lean-scratch/` (compile with `lc.sh` there; nothing of it is in
this repository). `notes/model-families.md` has a new Section 6. The batch is not started
(ruling 14): the user reviews Version 2 first.

**Addition of 4 December 2026, later still: Version 2.1 of the specification.**
`notes/model-design.md` is now Version 2.1. It follows rulings 1 to 25 and takes up the two
independent checks of Version 2 (conformance, mathematics; saved in the same private folder).
Section 11 has the open technical choices (items 16 to 20 are new), the readings, what is not
settled, and one question and two readings for the user; Section 12 lists what changed since
Version 1, and the new Section 13 what changed since Version 2. The scratch files gained
`V21Sync` and `V21More`; the scripts of this version are in the private folder `v2-scripts/`.
`notes/model-families.md` has two new sections: two models neither of which contains the other
(Section 7), and "consistent" and "contained" datum by datum (Section 8). Version 2.1 has not
been checked independently. The batch is not started (ruling 14).

**Addition of 5 December 2026: Version 2.2 of the specification, and a summary.**
`notes/model-design.md` is now Version 2.2. It follows rulings 1 to 31 and takes up the check of
Version 2.1 (decisions G1 to G8 of the main session). New are Section 8.7 (the truncation and
refinement axioms, proposed, with the theorem that the candidate metric satisfies truncation
exactly when ρ ∈ {0, 1}, or γ_r = 0), Section 8.8 (where the note fixes how a metric behaves, and
of what kind each place is) and Section 14 (what changed since Version 2.1). Numbers at blind
spots are now the candidates' (ruling 30), discounting is a rule of each metric (ruling 27), and
whom a metric counts is part of each candidate (ruling 28). `notes/model-design-summary.md` is a
short summary for reading first, with the mathematics in LaTeX. The scratch files and the new
scripts `truncation_rho.py` and `splice_flags.py` are in the private folder. Version 2.2 has not
been checked independently. The batch is not started (ruling 14).

**Addition of 5 December 2026: Version 2.3 of the specification.** `notes/model-design.md` is
now Version 2.3; it takes up the independent check of Version 2.2 and of the summary (decisions
K1 to K10 of the main session; Section 15). Across a boundary, equation (1) reads the value
below the target, B, which is now in the continuation datum (the first domain needs only C); the
data at blind spots are given for each human and goal; the humans whose power counts are again
an argument of the aggregating metrics (ruling 12), with the population rules (A), (B), (C)
acting within it as a reading; the rate rule of a metric is the same in all models of a modeller
(ruling 20 (ii)); "uncorrelated at the draws" is asked only for the aims of relevant humans; the
table of Section 8.8 is complete. The summary is rewritten (about 2000 words). Version 2.3 has
not been checked independently. The batch is not started (ruling 14).

**Addition of 6 December 2026: the introduction to the specification.**
`notes/model-design-summary.md` is now an introduction for readers new to the project (ruling 31
(b), superseded as to length and audience), rewritten from scratch and then revised after two
independent checks of it, a test with a newcomer's eyes and a conformance check against the
rulings. It states the principles of ruling 32 (P1, P2, P3 and P8 ruled; the others proposed;
which parts of plan design principles 1, 3, 4 and 7 stand), adds the explanations the test asked
for (event-driven time, correlated choices by hidden sub-moves, the apparent circle between
equations (4) and (5), the convention that goals count at waypoints) and corrects what the
conformance check found; the corrections that concern `notes/model-design.md` are in commit
`471ee31`. A third pass after a second test with a newcomer's eyes opens with what is settled
and what is open, states the principles in plain lines, leaves unmarked what is decided and
gathers the rulings in one table at the end, gives each name and symbol one meaning, completes
the running example and removes duplication. It has about 14 800 words. The batch is not
started (ruling 14).

**Addition of 6 December 2026, later: the introduction as a whitepaper.** At the user's request
("self-contained and well-structured, like a whitepaper"), `notes/model-design-summary.md` was
rewritten from scratch once more: nothing is used before it is explained, results come only in
Section 10 after the concepts they need, the paper's equations (1) to (5) are stated early on the
running example in the paper's own setting, every section ends with a Status paragraph in the
words defined in Section 1.5, and ruling numbers appear only in Appendix C. It was drafted in the
private folder, tested twice by readers who saw only the draft, checked twice for conformance
with the rulings, the specification and the plan (all numbers recomputed independently), and
revised after each round. The checks also corrected `notes/model-design.md` Section 8.7 (the
hypotheses under which the policy (5) fails truncation; commits `e3eb057`, `e4b16dd`) and its
header (the changes of Version 2.3 were checked; later edits were not). The main text has about
11 000 words, the appendices about 4 000. By ruling 33 the abstract and the introduction state no
results. Unlike the other notes, it has one line per paragraph and list item (no wrapping at 100
characters), since some Markdown viewers show every newline as a line break, and display maths
between `$$` lines, as in its earlier versions. The batch started on 9 December 2026 (ruling 37;
see the last addition below).

**Addition of 7 December 2026: continuous laws of motion (ruling 34).** The user asked which
kinds of dynamical laws continuous models should allow. Decided: the core reads continuous
dynamics only through the pre-event kernel κ and an occupation kernel without a rate, on standard
Borel spaces, under named properties; piecewise-deterministic Markov processes (ordinary
differential equations between events, with intensities, guards and jumps) are the only class
built for now; stochastic differential equations are admitted as assumed kernels without a
construction (the pinned Mathlib has no stochastic integral); partial differential equations
enter by spatial discretisation. `notes/model-design.md` Section 2.13 records the design, with the
proposed form of the properties, what is open, and the plan passages the batch changes (one row
in Section 10.2); it has not been checked independently. The introduction has a paragraph on
continuous models at the end of its Section 4.

**Addition of 7 December 2026, later: aspiration-based rules placed (ruling 35).** The user
noticed that the aspiration-based rules (plan test case 2) were missing from the specification
and the introduction. `notes/model-design.md` Section 7.5 now says how they fit: a decision rule
of one robot; evaluation metrics as metrics with their own discounting; the current aspiration
held beside the robot's models, the rule's policy a state policy of the model unfolded into
histories (proposal); sets at blind spots (proposal); open for unknown present state, ambiguity
and continuous models. Active inference is noted as a way of filling the record's behaviour given
a goal. The introduction names both test cases in Section 1.2 and has a paragraph in Section 7.
Not checked independently.

**Addition of 9 December 2026: orders of aggregation (ruling 36).** The user asked for types of
the orders in which each human's power is first aggregated over time and trajectories and only
then across humans, to tell a human trading their own future power for present power from a
trade of a later cohort's power for the present cohort's. `notes/model-design.md` Section 6.7
names the three orders, (h t u) of the paper, (t h u) and (t u h), with the welfare literature
(complete lives against simultaneous segments; ex ante against ex post), shows that the paper's
order cannot tell the two trades apart, that all orders are one double sum when the exponents on
the sums are 1, and that (t u h) tells the trades apart when it treats lives non-linearly
(computed); it answers the user's question on refinement of the time step (more modular, not
more consistent) and notes births and deaths as open. Section 8.1 adds four objects per human
(`ITPObject`, `ILPObject` and their Sync versions), compiled in the private scratch layer
`V3Orders`. The introduction has a paragraph in its Section 8. Not checked independently.

**Addition of 9 December 2026: the batch starts (ruling 37).** The user asked to start the
implementation now, in parallel, "but very carefully so that we don't lock in things we might
later regret". The batch of `notes/model-design.md` Section 10.4 runs in three parts at once:
step 1 (plan and registers) and steps 2 and 3 (time; policies) on worktree branches, each step
one commit through `scripts/gate.sh`, merged into the session branch by the main session; steps
4 to 6 as drafts in the private repository, compiled against the unchanged library and ported
after steps 2 and 3 land. Lean processes are serialised by `flock /tmp/lean.lock`. What is open
stays open in the code (an argument, a hypothesis or a named property); each part lists the
choices that compiling forced, for the user.

**10 December 2026: the usage limit stopped all agents; ruling 38 (no time units).**
- State of the batch. Steps 2 and 3 (time, policies) are merged (`0de3c85`). Step 1 (plan and
  registers) is unfinished: its uncommitted changes are saved as a patch in the private
  repository, `drafts/batch/wip/` (with the start of the port of step 4). Drafts of steps 4 to 7
  and of the objects of step 8 are in the private `drafts/batch/`; `PowerOperations` is missing.
  The independent review of step 2 found no serious deviation; the review of step 3 did not
  finish.
- Build directories. The main checkout's `.lake/build` is now the build of the current library
  (steps 2 and 3 and the change for ruling 38; the gate passed at `0782ec7`). The build of
  commit `cdb0285` is kept as `.lake/build-cdb0285`: the scratch layers and the drafts of the
  batch were compiled against it, and their `lc.sh` scripts must point there
  (`.lake/build-cdb0285/lib/lean`) until they are ported.
- Ruling 38 (see `notes/what-belongs-where.md`): no time units; one time scale for the whole
  project; durations are non-negative real numbers. Done: the introduction; the specification
  (`notes/model-design.md`, whose header lists the sections; restated statements carry the mark
  "restated for ruling 38" until their proofs are redone); the library (`Core/Wait.lean`:
  `fixed d` and `cut Λ d s` with d in the field, `WaitLaw.discount ω χ` with a factor function
  χ; the toy and the first domain use `fixed 1`). Still to do: the drafts of steps 4 to 8 (the
  time unit of a world model and the tie between the factors of two models go; `Discount` gets
  a factor function), and the time passages of step 1.
- State of the batch after step 7 (10 December 2026, later). In the library, each through the
  gate: step 4 (`Trial/Models/Discount.lean`), steps 5 and 6 (`Trial/Models/World.lean`,
  `Goals.lean`, `Humans.lean`, `Inputs.lean`) and step 7 (`Trial/Power/Sync.lean`, with
  `Objects.lean` and `Operations.lean` adapted as far as needed to compile), all in the form of
  ruling 38. What each step chose is listed in `notes/model-design.md`, Section 10.4 ("Met
  while implementing"). Open: step 8 (the abstract objects of Section 8.1 on the new types, with
  `Discount` and `DiscountRule`; the operations on the record, `HumanModel.addGoal` and
  `HumanModel.prod`, with `IsSync.addGoal` and `IsSync.prod`, which step 7 took out; then
  `Trial/Power/Data.lean` goes), step 9 (notes and handover), and step 1 (plan and registers;
  the unfinished patch is in the private repository and predates ruling 38). The private
  drafts of steps 4 to 7 are superseded by the library files.
- Step 8, first half (10 December 2026, later still), through the gate:
  `Trial/Power/Objects.lean` is in the form of Section 8.1 of the specification;
  `Trial/Power/Data.lean` keeps its name, without `PowerData`, and holds the toy model's record
  (`Toy.humanModel`). `GoalSpec`, `GoalPolicy`, `AimPolicy` and the core's
  `capability` are still in the main library, unused; their removal waits for step 1 and the
  user's confirmation (Section 10.4 of the specification).
- Step 8, second half (same day), through the gate: the operations on the record are in
  `Trial/Power/Operations.lean` (`HumanModel.addGoal`, `HumanModel.prod`,
  `WorldModel.syncProd`). `IsSync.addGoal` is proved. **A finding for the user:** the product of
  two members of the first domain as a predicate need not be a member, because the clause
  `hidden` fails for pairs of movers that mix the roles (proved for the example:
  `SyncExample.syncProd_not_hidden`). `IsSync.prod` therefore carries the hypothesis
  `NoOwnRecord`, and Section 11.1 of the specification, item 21, lists three repairs with a
  recommendation. (Repaired since by ruling 39: that product, the example and the hypothesis
  are gone; see "After the batch".)
- Step 9 (same day): `notes/power-axiomatics.md` has a new Section 6.0, which says what the
  batch changed under parts (a) to (d); Sections 6.1 to 6.4 are kept as the record of 3 December
  2026. `Trial/README.md` and this file are in line. Open of the batch: step 1 (plan and
  registers). After it, part (e) of task 2.1, the 35 axioms, can be specified on the new types;
  the axioms about products wait for the user's choice on item 21.
- Step 1 (same day, written last, so that the texts name the library as it is): `plan.md`,
  `DECISIONS.md` (with a new Section 5, rulings 12 to 38), `NAMES.md` and the registers
  `notes/questions.md`, `notes/discrepancies.md` and `notes/materials.md` are in line with rulings 1
  to 38 (commit `75ce4fe`). The registers keep their entries as written at Stage 0, with notes
  "After the rulings" beneath them. **The batch is complete.** Three things wait for the user: (i)
  how the first domain as a predicate is repaired under products (specification Section 11.1, item
  21; plan decision 16; question 15 of plan Section 10); (ii) whether `GoalSpec`, `GoalPolicy`,
  `AimPolicy` and the core's `capability` leave the main library before task 2.18 (plan L6; working
  default: they stay); (iii) the three questions of Section 11.3 of the specification (question 14
  of plan Section 10). Next for the work: part (e) of task 2.1 on the new types, with the axioms
  about products stated on the first domain as a type until (i) is decided. Not done: an independent
  review of step 3 and of step 1.
- Paused at the user's request (10 December 2026: "pause all nonessential agents and focus on
  what should have priority"): the reviews of Sections 2.13, 6.7 and 7.5, the newcomer test, the
  catalogue of candidate axioms, the second toy example, the draft of part (e), the scratch Lean
  tests. Their briefs are kept in the private repository, `drafts/briefs-2026-12-09/`; almost
  nothing had been written when the limit came. Start none of them without the user. (The user
  restarted the drafting of axioms later that day; see the last entry.)
- A rule that was broken and must not be again: never introduce anything that contradicts what
  the user said (here: continuous time), and never let a device that restricts a decision of the
  user ride along inside another question; put it to the user as its own question. The user
  also plans to give large tasks early in the week, since the weekly allowance cannot be spent
  in one session (the session limit comes first): spawn many agents only when asked.
- After the batch (10 December 2026). The user: "1b. 2 keep. continue drafting axioms in
  background. then ask me the other open questions one by one with explanations".
  - Ruling 39 ("1b"): the product of two models is formed along a matching of the movers, the
    robot with the robot and the humans in their listed order. Recorded in
    `notes/what-belongs-where.md`, `DECISIONS.md` and the plan (decision 16). **Applied on 10
    December 2026**, specification first (Sections 8.3 and 8.4; plan rule 35), then
    `Trial/Power/Operations.lean` through the gate.
    - What the file has: `GameSig.prod` with the movers of the first component; a matching as
      two maps μ and κ with the named property `GameSig.IsMatching`; `EventGameForm.syncProd`,
      `InfoPolicy.prod`, `HumanModel.prod` and `WorldModel.syncProd` along it; the named
      property `EventGameForm.OwnersMatch` (the owners of simultaneous draws are matched).
    - Proved there (no `sorry`): `IsSync.prod` (the product of two members of the first domain
      as a predicate is a member), with `IsSync.prod_hidden`, `IsSync.ownersMatch`,
      `IsSync.prod_gameWF`, `IsSync.prod_legalOn`, `IsSync.prod_dataWF`,
      `EventGameForm.liftInfo_syncProd`, the two statements on the time horizon, and
      `SyncForm.toGame_ownersMatch` (the images of `toGame` satisfy the hypothesis on the
      owners). `NoOwnRecord` and the old counterexample are removed; a new example
      (`SyncExample.syncProd_not_hidden_of_not_injective`) shows that the matching must send
      different movers to different movers.
    - Still `sorry` in that file: `SyncModel.addHuman_wf`, `SyncModel.prod_wf`,
      `SyncModel.prod_stepLaw`, `IsSync.prod_nextWaypointAt` (plan task 3.8 (b)).
    - Chosen where the ruling is silent, for the user to correct (specification, Sections 10.4
      and 11.2): the movers of the kind chance are matched as well; that the owners of
      simultaneous chance draws are matched is a hypothesis, because the predicate admits
      several chance movers. Not yet told to the user beyond the end-of-turn summary.
    - The documents are in line: the specification (Sections 8.3 to 8.5, 10.4, 11.1 item 21),
      both registers of rulings, the plan (decision 16; task 2.1 (d) and (e)),
      `notes/power-axiomatics.md` (Section 6.0), `NAMES.md` and the introduction (Section 14,
      Appendix D).
  - Ruling 40 ("2 keep"): `GoalSpec`, `GoalPolicy`, `AimPolicy` and the core's `capability` stay
    in the main library until task 2.18. Nothing to do.
  - Axioms: a private draft of part (e) of task 2.1 is written (private repository,
    `drafts/part-e/`; its brief is in `drafts/briefs-2026-12-10/`): the paper's 35 axioms as
    compiled predicates on the types of the batch, Q1 to Q3 as named hypotheses, the statements
    of the first theorems, and a specification with one entry for each axiom and a ranked list of
    ambiguities. Nothing of it is adopted before the user has reviewed it (plan rule 35), and the
    main session has checked only one of its derivations (that on the first domain (I7) as
    printed fails for the paper's formula also without discounting; a model with two states
    shows it). Its other findings are by hand and unchecked. The draft was sent to the user on
    10 December 2026.
  - The catalogue of candidate axioms follows, one agent at a time: part AG (aggregation, with
    the table of births and deaths that ruling 42 waits for) runs in the background; the parts
    on goal-free axioms and on freedom of choice come after it (briefs of 9 December 2026).
  - Questions: the three questions of Section 11.3 of the specification, and after them the
    proposed principles (question 4 of Section 13 of the introduction), are put to the user one
    at a time, each with an explanation; each answer becomes a ruling. Answered so far: question
    1, "a" (ruling 41): the candidates that are to satisfy the truncation axiom have ρ = 1, and
    ρ ≠ 1 stays a candidate known to fail it. Question 2, "decide later" (ruling 42): which of
    the four proposed axioms on who is counted are required waits until their table is complete
    (missing: the capability of a human who is not alive); the datum of truncation is the
    continuation value for the set of humans of the evaluation, so candidate (C) satisfies
    truncation for ρ = 1; the welfare of the unborn can count indirectly through the goals and
    choices of those alive. Question 3, "a" (ruling 43): a player's information state records
    its own action within a round, as the library has it. Left to ask: question 4 of Section 13
    of the introduction, the proposed principles 4 to 7, 9 and 10.
- State at the restart (10 December 2026, later). The session stopped at the usage limit and was
  restarted; the user asked for frequent pushes and an up-to-date handover (Section 7).
  - **Done: the report on three failures of the paper's axioms.** The user: "a. now
    investigate the failures 1-3 and write a self-contained report with counterexample and what
    steps in the paper's proofs are wrong." ("a" was the answer to question 3, ruling 43.) The
    failures are the first three findings of the private draft of part (e): composition
    additivity, (I7) and (P8); one-shot composition additivity, (T8) and (L5); delay invariance,
    (I6) and (P5). Where: private repository, `reviews/2026-12-10-paper-axioms/`. There
    `PROGRESS.md` holds the findings (the counterexamples, the wrong steps of the appendix with
    line numbers, what still holds, one option for a repair), `model.py` and `check.py` verify
    every numerical claim in exact arithmetic (`python3 check.py` ends with "All checks
    passed"), and `report.md` is the report. It was read once more against the paper and sent to
    the user on 10 December 2026. It quotes the unpublished paper, so it stays in the private
    repository. Nothing of it is adopted: its Section 7 lists options for a repair, and the user
    has not reacted yet. What it changes for this project once the user has decided: the
    statement of the conflict in part (e) of task 2.1 (it needs neither rule (C4) nor
    discounting), the expected results for the composition and delay axioms on the first domain,
    and the proposition numbers of the private draft of part (e), which are off by one from the
    aggregate over humans onwards.
  - **Running again: the catalogue of candidate axioms, part AG (aggregation).** Its agent
    ended at the usage limit and was resumed by the main session afterwards (one agent, in the
    background, told to push after every unit of work and to keep its progress file current).
    If this session is gone, the agent is gone with it; then proceed as described at the end of
    this item. Its state is pushed: private repository, `drafts/axiom-candidates/`, with
    `aggregation.md`, the scripts in `scripts-agg/` and `PROGRESS-agg.md`, which lists what is
    done (the table of births and deaths that ruling 42 waits for: complete, Section 4.4 of
    `aggregation.md`; the main session ran its script, which passes, and recomputed two cells
    by hand; its proofs in Appendix A are unreviewed; not yet shown to the user) and what is
    next, in order. To resume without the agent: start one new agent with the brief
    `drafts/briefs-2026-12-10/brief-axcat-agg.md` and tell it to continue from
    `PROGRESS-agg.md`. After part AG: the parts on goal-free axioms and on freedom of choice
    (briefs of 9 December 2026), one agent at a time.
  - **Asked, waiting for the user's answer:** question 4 (confirm or correct the proposed
    principles 4 to 7, 9 and 10 of Section 3 of the introduction). Record the answer as ruling
    45 in the usual places (the user was told "ruling 44"; that number went to the request
    below, which arrived first).
  - **Waiting for the main session:** after question 4, to put the table of births and deaths
    to the user as the next question (which of the four proposed axioms on who is counted are
    required: ruling 42 waits for this), with the two points the table leaves to the user (the
    reading of candidate (A); whether "no gain from a death" is meant in the bystander or the
    strong form). Ruling 39 is implemented (see "After the batch").
  - **Checked by the main session since (10 December 2026):** of the table of births and
    deaths, the proofs of Appendix A of `aggregation.md` were read once and no error was found,
    and the counterexamples for the dummy human, the absent human, the death in both forms and
    those not alive (the dead, the unborn) were recomputed by hand and agree with the script.
    Not recomputed by hand: the two counterexamples on truncation, and the runs on random
    models. The private draft of part (e) was compiled again after the change for ruling 39:
    all seven files compile.
  - **Waiting for the user:** the review of the private draft of part (e) (plan rule 35); the
    decision of ruling 42 (which of the four proposed axioms on who is counted are required).

**The weaker forms of the failed axioms (ruling 44; started 10 December 2026).**

- *The request.* After the report on the three failures, the user: "find out which plausible
  weaker forms of I7, P8, T8 enforce the paper's formulas or pin down other formulas uniquely.
  similarly for the other failures. if necessary, focus on trajectory goals for now. and plan to
  later prove theorems about when the full versions hold in the limit of gamma_h-->1 under
  special conditions, like under same-length trajectory goals or presistent goals." And, while
  the work ran: "and keep pushing frequently!!"
- *Where the work is.* Private repository, folder `lean_safe_agent_design/reviews/`, subfolder
  `2026-12-10-weaker-forms/`: `PROGRESS.md` (what is settled, what is next, in order), the
  scripts (exact arithmetic) and `report.md`. It builds on the folder beside it,
  `reviews/2026-12-10-paper-axioms/` (the report on the failures, with `model.py` and
  `check.py`). Both quote the unpublished paper and stay private.
- *Deliverables.* (1) The private report: for each failed axiom the weaker forms, and for each
  whether the paper's formulas satisfy it and whether it, with the remaining axioms, singles
  out the paper's formula or another; every number checked by a script. (2) A task in `plan.md`
  with the statements to prove later (the full forms in the limit γ_h → 1; trajectory goals of
  one length; persistent goals). (3) This entry kept current.
- *State.* Done for now (10 December 2026): the report, checked independently and corrected,
  sent to the user; plan task 3.11; Section 3a of `notes/normative-parameters.md` (see "After the
  takeover").

**After the takeover (10 December 2026, from 15:40 UTC).**

- The new session works on `claude/focused-albattani-qeqytd` in both repositories (see the top of
  this file). The note that the old session must not resume is pushed to `ccr-bf0cd22b-nf1891` as
  well, in both repositories, so that it would see it there.
- Question 4 answered (the user: "on 4: those principles are good for now."): ruling 45, recorded
  in `DECISIONS.md`, `notes/what-belongs-where.md`, the introduction (Sections 3 and 13, Appendix
  C, with a row for ruling 44 as well) and the specification (Section 7.5). No plan or library
  change. Next question for the user: the table of births and deaths (ruling 42 waits for it).
- `.gitignore` now lists `/literature/revealing-goals/` (the private draft of the goal-revelation
  paper, restored from the private repository with the rest of `literature-unpublished/`).
- **Running (started about 15:55 UTC), one agent each, in the background of this session:**
  - *Catalogue part AG: complete* (10 December 2026, about 16:10 UTC; private commits `4592950`,
    `c450efc`, `7cec39f`). References listed with marks; sources of ten entries corrected; all
    scripts pass. The main session corrected one venue the agent had written from memory
    (Rabinowicz 2002: *Utilitas*). Not yet started, by choice (one agent at a time, for cost):
    the catalogue's parts on goal-free axioms and on freedom of choice (briefs of 9 December
    2026; check them against rulings 38 to 45 before use).
  - *Ruling 44, the weaker forms: the agent has finished* (10 December 2026, about 17:05 UTC;
    private commits up to `ce07f6c`, folder `reviews/2026-12-10-weaker-forms/`: `report.md` with
    the summary table in Section 0, the limit theorems LT1 to LT5 in Section 5, what is checked
    in Section 6; four scripts, all pass). Most "forces" and incompatibility statements are by
    hand only. Done since: the derivations checked, the report corrected and sent, the plan's
    task 3.11 written (next item).
  - *Independent check of that report: done* (10 December 2026, about 18:10 UTC; private commits
    `e7ae834`, `73ed0e5`: `CHECK.md`, `check_s5_limits.py`, `check_s234_forces.py`, both pass).
    No result reversed; two statements of Section 5 were wrong as written (the plan line of LT1
    needs (G1); "ρ → 0 likewise" in LT5) and several proofs had fillable gaps. The main session
    applied all 15 corrections to `report.md` (private commit `317acce`; the four scripts of the
    report still pass), added task 3.11 to the plan (Stage 3, Phase A: the limit theorems) and
    Section 3a (rows N17 to N20; cells of N3 and N5) to `notes/normative-parameters.md`. The
    corrected report was sent to the user; no question is put (ruling 46).
- **Answered: ruling 46** (10 December 2026, about 16:30 UTC). Put to the user: which of the
  proposed axioms on who is counted are required. The user: goals do not depend on being alive
  and can be attained after death; a dead human has no decision nodes, or one action, "remaining
  dead"; and "we *do not* require axioms, we prove which candidates fulfill which axioms, which
  axioms require which functional forms, and which are incompatible." Recorded in `DECISIONS.md`,
  `notes/what-belongs-where.md`, the plan (Section 5.6; question 14), the specification (Sections
  6.6 and 11.3: the cells "not examined" filled, with the strong form) and the introduction
  (Sections 11 and 13, Appendix C); privately in `aggregation.md` Section 4.5. **Lesson: never
  ask the user which axioms are "required"; put results (which candidate satisfies which axiom,
  what forces which form, what is incompatible) and ask only about candidates, data and scope.**
- Waiting for the user, nothing asked now: the review of the private draft of part (e) (plan rule
  35). (The reaction to Section 7 of the report on the three failures is no longer awaited: after
  ruling 46 its options are axioms of their own, worked out in the report on weaker forms.)
- Ruling 46 applied everywhere a text still put axioms up for choice (10 December 2026, about
  16:45 UTC): plan rule 41 and Section 1.6; Principle 1 of the introduction; privately the
  catalogue part AG (AG-4, Appendix E, the lead on Harsanyi, Section 4.5), the draft of part (e)
  (`spec-e.md` on (I7), `PROGRESS.md`), and the rule in every brief. The agent of ruling 44 was
  told the rule while running.
- **Done (10 December 2026, about 17:30 UTC), at the user's request:**
  `notes/normative-parameters.md`, tables of the normative parameters and other normative choices
  beyond the choice of axioms, with references to similar parameters in other theories (welfare
  economics first); kept current by the rule in Section 7. The forms of the private review of ruling
  44 are entered (Section 3a).
- The follow-up of ruling 44 is done. The placeholder in ruling 46 (c) of `DECISIONS.md` and
  `notes/what-belongs-where.md` (left by a script) is replaced by the user's words.
- **Autonomous mode (10 December 2026, about 20:35 UTC).** The user: "go on autonomously until
  you encounter a blocker that requires my input and you have nothing else you could meaningfully
  do without me. do not stop before that because we want to use the time efficiently and i will
  soon go to sleep. but keep pushing frequently."
- **Running (started about 20:38 UTC), two background agents at once** (the user asked to use the
  time efficiently): catalogue part IT (goal-free axioms; information theory and AI; file
  `goal-free-information.md`, progress `PROGRESS-info.md`) and part FC (freedom of choice and game
  forms; `freedom-and-game-forms.md`, `PROGRESS-freedom.md`), both in the private
  `drafts/axiom-candidates/`, with the briefs `drafts/briefs-2026-12-10/brief-axcat-info.md` and
  `brief-axcat-freedom.md` (checked against rulings 38 to 46; private commit `1baa20b`). To
  resume without them: one new agent per part with its brief, told to continue from its
  `PROGRESS-*.md`. When they finish: check their leads (by rerunning the scripts and recomputing
  the smallest examples), spot-check references, and send the parts to the user.
- **Running (started about 20:39 UTC), a third background agent:** the independent check of
  catalogue part AG (births and deaths first; then Proposition T, Theorem F, the trade
  directions, truncation with one value per human, Appendix D). Brief
  `drafts/briefs-2026-12-10/brief-check-agg.md` (private commit `8ab24ca`); output only in the
  new folder `drafts/axiom-candidates/check-agg/` (`CHECK-agg.md`, `check_*.py`). To resume: a
  new agent with that brief, told to continue from `CHECK-agg.md`. After it: apply its
  corrections to `aggregation.md`, and update ruling 46 in `DECISIONS.md` ("not checked
  independently") and Section 6.6 of the specification if a cell changes.
- Done by the main session meanwhile (10 December 2026, about 20:40 to 20:45 UTC, private
  commits `e57bf25`, `42e5c4c`, `dc7a6e4`): the draft of part (e) states its findings 1 to 3 as
  results (ruling 46; Section 7.1 of `spec-e.md`); the open items of the report on weaker forms
  are settled (Proposition O2: (I7-O) with persistent goals and γ_h < 1 is incompatible with
  (I1), (I2); Remark D2″ and the remark after D4: (I5), (P6) and (P7) leave the periodic factor
  free, (I5) forces ζ > 1; script `u5_open.py`; not checked independently). Row N19 of
  `notes/normative-parameters.md` says so. The draft's claim that the paper's (3) satisfies (P7)
  exactly when x₂ − x₁ ≥ 1/ξ was rechecked by hand and holds.

- Done by the main session while the three agents run (10 December 2026, about 20:45 to 20:50
  UTC; private commits `f59bb6d`, `ef0feb3`, `a12b365`): the references of part AG that were
  still unconfirmed were searched; the findings (pages of Otsuka–Voorhoeve 2009 and Gorman 1968;
  Broome 1991 found in library records; "existence independence" found, in the sense of AG-9, in
  Blackorby, Bossert and Donaldson 2003; "presentism" and "necessitarianism" found in the
  person-affecting literature) are in the private `drafts/axiom-candidates/ref-updates-agg.md`,
  to be applied to `aggregation.md` together with the check's corrections (the check must not
  see a moving file). The draft of part (e) notes, under (L2b), the gap in its sketch and how
  `addGoal` and `addHuman` fill it (marked as added after sending). Proposition O2, Remark D2″ and
  the remark after D4 of the report on weaker forms were derived a second time by hand and
  agree (the same session, so not an independent check; no agent was spent on them, since each
  is a short computation).
- **Usage limit** (10 December 2026, about 21:10 UTC): all three agents stopped at the account's
  usage limit, after committing their first sections (private `0edbdba`, `1d0bbeb`, `2847f2d` for
  the check of AG; `077447b` for FC; `792c93c` for IT). Resumed on 11 December 2026, about 07:25
  UTC, by a message to each (they continue from their transcripts). If they stop again: resume
  them the same way (SendMessage to the agent id, see "Running" above), or start one new agent
  per part with its brief, told to continue from its `PROGRESS-*.md` or `CHECK-agg.md`.
- **The replaced session's notes** (the user, 11 December 2026: "the other session woke and wrote
  a note for you about what it had not saved before you started"). With the user's leave it
  pushed, to the private branch `ccr-bf0cd22b-nf1891` only (commits up to `9342383`),
  `reviews/2026-12-10-weaker-forms/old-session-notes.md` with `old_session_check.py` and its
  output. Taken over into this branch (private `822a9d3`; script rerun, all checks pass; the main
  session re-derived N1 to N3 by hand). Content: the *serial product* (one component moves per
  step) makes the capability of a pair goal the product of the two, for all goals and every γ_h;
  so (2) satisfies (I7) for it, and with (A-I) on (G1) models it forces (2) without a delay axiom
  (report Section 2.9, form (I7-N)); and a bound for LT1 that needs no (G1) and does not grow with
  the number of goals, 0 ≤ Δ_I ≤ ζ min(H₁, H₂) ld(1/γ_h) (report LT1 (v)). Entered publicly in
  plan task 3.11 ((a) and the status paragraph), `notes/power-axiomatics.md` ("Examined") and row
  N17 of `notes/normative-parameters.md` (public `3b76371`). The old session is idle and does
  nothing more; nothing else of it is to be taken over. **Ruling 47 (11 December 2026) rejected
  the serial product:** report Section 2.9 and (I7-N) are removed, and the public entries are
  withdrawn; LT1 (v) stays (re-derived).
- **Hourly check-in** (11 December 2026, 07:29 UTC): nothing woke the session or the agents when
  the usage limit reset at 01:30 UTC; work resumed only with the user's message at 07:22 UTC
  (ten hours lost). A scheduled task now wakes this session every hour at minute 29 (id
  `trig_01JV2N5RXe5dEhruy59FE5FU`) to resume agents that stopped early and to go on; it deletes
  itself when only the user's input remains. A session that takes over should delete it
  (`delete_trigger`) or create its own.
- **Parts FC and IT finished; their independent checks started** (11 December 2026, about 09:00
  UTC). Part IT's agent reported at about 08:35 UTC (41 entries, the lead: the paper's metric with
  singleton end-state goals, ζ = γ_h = 1 and rational aim is Sibson's capacity of order ∞). The
  main session reran all scripts of FC and IT, checked the key proofs by hand, fixed phrasings and
  references, and added the parameters to the public register (row N22, the order α, exactly a
  CARA certainty equivalent; row C11). Two check agents run now, as was done for part AG. If they
  stop: resume each by a message, or start a new agent with its brief, told to continue from
  `check-fc/CHECK-fc.md` or `check-it/CHECK-it.md`. When they report: apply their corrections to
  the parts, mark the public statements "checked independently", send the reports to the user.
- **Checks of FC and IT applied; a third check started** (11 December 2026, about 17:35 UTC).
  Both checks reported; every correction is applied (see the state at the top of this file), and
  the cells of the public register are marked as checked. An independent check of Section 2.10 of
  the report on weaker forms (ruling 47's results) runs now; its brief is
  `drafts/briefs-2026-12-11/brief-check-parallel.md`.
- **Check of Section 2.10 applied** (11 December 2026, about 18:10 UTC): see the state at the top.
  Nothing autonomous is left; the hourly check-in is still active (deleting it was refused; left to
  the user). Waiting for the user: the review of the private draft of part (e).
