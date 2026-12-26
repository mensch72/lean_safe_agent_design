# Checkpoint 2: the freeze of the core interface (version 0.1)

14 December 2026. *Status: approved by the user (ruling 96); the core interface version 0.1 is the
library `SafeAgents` as at commit `1cf89b5`.*

The criteria are those of `plan.md`, Section 7.4, paragraph "*Checkpoint 2 (freeze of the core
interface, version 0.1)*", and the paragraph "*What to look for*" after it.

## 1. The criteria, one by one

| Criterion | State | Where |
|---|---|---|
| Every trial file typechecks against the core, changed in at most the allowed batches | Two batches: ruling 48 (general duration laws, 12 December) and the second batch (ruling 61, the rename `Legal` → `IsPolicy`, with the move of task 2.18, and the amendment of ruling 76: `withMemoryFor`, the listing by rank and the trie table, 14 December, `1f1d161`); the gate passed after each and after the last trial change (`cb121ba`: 1599 declarations in `SafeAgents`, 2565 in the audited `Trial` modules, axioms `propext`, `Classical.choice`, `Quot.sound`) | Section 5 |
| The user has reviewed the statements of task 2.1 (b) to (e) | (b) to (d): reviewed 13 December (rulings 57 to 60; 57 and 58 applied on 14 December). (e): reviewed 13 December in draft form; the review stands for the compiled form (ruling 80) | plan task 2.1 |
| The representation of domains fixed by the criterion of question 13 | The type (ruling 78); both counts stated in Section 4 | Section 4 |
| The batch move of task 2.18 | Done 14 December | plan task 2.18 |
| A claims audit (rule 34) | Two passes: 22 and 16 corrections, all applied (`4a42f65`) | Section 6 |
| Awkward spots, the tests of task 0.5, options for L9 | Sections 2 and 3; L9 open until Stage 5 (ruling 79) | Sections 2, 3 |
| Class B answered, except B1, B2 (moved to task 3.2) and B4 (moved to Stage 3) | All answered (B1 and B2 also, by rulings 70 and 71); the third part of B5 keeps its default (answer to K5) | `notes/questions.md`, Section 2 |
| The user approves the freeze | Approved (ruling 96) | Section 7 |

## 2. The representation choices of Section 6.2 and their tests

One line per choice of plan Section 6.2: the verdict, the awkward spots and their resolution.

- Hold: L1, L2, L4, L5, L6, L7, L8, L11, L12, L13, L14, L16, L17.
- L3 holds for the single action type; `GameSig.withMemory` cannot be well formed with a chance
  draw of positive weight and more than one memory (`GameSig.withMemory_not_wf`);
  `GameSig.withMemoryFor` serves and is in the core (ruling 76). Task 2.4's half: 77 statements,
  none with a case split on the action type, two that split an action of `withMemoryFor` (bar:
  more than three).
- L1, task 2.4's half (beliefs as components of states): passed, none of F1 to F4 met; one
  carrier reaches a belief as two lists, and the kernel's limit at n = 8 is memory (above 13 GB)
  for every carrier.
- L4, task 2.11's half (the measurable layer shares the shape): passed with the wait law per whole
  move (ruling 87); qualifications: κ only for the finest models, the embedding of values takes
  measurable weights, the path law untested.
- L10 is not refuted; only models of tree shape were tested.
- L15 is refuted at 2,440 states (lookups 35 of 60 s; `reachableStates` stuck in the kernel at
  its sort). The remedy (a listing by rank that the kernel evaluates and a table on a binary trie
  that agrees with `tableValue`) is in the core (ruling 76).
- Test not run: L2 on thousands of list states.

## 3. What to look for

- Universe levels when models are stored in states: not met (codes avoid them).
- Beliefs after histories of probability zero: met; stated in product form ("is a posterior").
- Dependent action types and casts between action types: not met.
- The label condition and the recall predicates: met; the labels of route M omit the memory, and
  `fwd_factor` needs `SeesOwnPlay`.
- Enumerations that block kernel evaluation: met (the sort by well-founded recursion, now
  replaced, ruling 76; memory of 7 to 15 GB in the larger checks).
- A view or bridge that needs a law the core does not state: not met.
- ℚ or ℝ forced into the core: not met.

L9: open until Stage 5 (ruling 79); its four options are those of plan Section 6.2, L9; the trial
files keep the product form ("is a posterior") meanwhile, and lexicographic beliefs are the first
device for readings of probability zero to be formalised (ruling 93).

## 4. Question 13: the comparison

The criterion: the representation that needs less code beyond the statements; on a tie, the
predicate. On the Round domain (then "the first domain", 12 December): the type, 49 against 420
lines. On the Tick domain (then "the main domain"), whose files use the predicate for most parts
and a type for the operations that add states, two counts by the method of 12 December disagree:

| Count | Type | Predicate | With the type's interpretation |
|---|---|---|---|
| First (with the representation tests) | 12 | 354 (137 without helpers) | 387 against 354 |
| Independent recount | 20 | 431 (179 without helpers) | 69 against 431; 335 against 431 with the part of the Round files it is built on |

On the two parts written both ways the type is smaller in both counts: the domain 1 line against
3 (16 with helpers), the inclusion 0 against 27. Most of the predicate's lines are work the type
does not do there (products, readings, positivity lemmas), so neither total compares like with
like. Ruling 78: the type is the representation of domains. The files mix the two: the Tick files
(`IsTick` and `TickModel`) and the SemiMarkov files of rulings 82 to 85 (`IsSemiMarkov` on forms
and `SemiMarkovModel`); the SemiMarkov files were not counted.

## 5. The changes of the core

- First batch (ruling 48), 12 December: general duration laws; the world time in the state.
- Second batch, 14 December: the rename of ruling 61; the move of task 2.18 (which moved no core
  file but split `Metrics/Goals.lean`).
- Amendment of the second batch (ruling 76, `1f1d161`): `GameSig.withMemoryFor`; the listing by
  rank (`reachableStates`, kernel-evaluable) and the trie table (`tableValueT`, `rankSearch`).
- Candidates found by the tests and marked for no batch: the `FinDist.normal` lemmas,
  `Enum (Option α)`, a version of `AmbiguityObservesState` up to the pending draw; from task 2.4,
  decidable equality of `FinDist` by entries (`finDistDecEq`) and a `writeMem_isTerminal` lemma;
  from task 2.11, a common base of the two layers, a σ-algebra on `List`, `Meas.toMeasure` in the
  bridges.

## 6. Claims audit (rule 34)

An independent reader compared the claims of the Stage 2 documents with the cited Lean
statements, reading the source (no `sorry` in a declaration or in what it uses): `plan.md`
(Stage 2 tasks and L1 to L17; 47 claims), the Stage 2 sections of eleven notes (about 710 cited
names), `NAMES.md` (103 entries), `Trial/README.md` (29 rows) and the Applied lines of rulings 46
to 75. All cited names exist (`scripts/check_cites.py` with the source index: 98 citations, ok);
every stated `sorry` count matches the files. Corrected after the audit (22 corrections, all
applied):

- the inclusion of the first domain in the main domain is proved for members with a time
  horizon (`IsSync.toMain` takes `HasHorizon`); the characterisation `isSync_iff_main` takes the
  time in the state, the event times and scalars of characteristic 0;
- (c) of task 2.19 is stated, not proved (`parA_sync_round`, `parA_sync_gac`);
- the GameTheory bridge takes a profile and no hypothesis `Uncorrelated`;
- L6 cited `PowerData`, which step 8 of the batch removed;
- missing hypotheses named: the locality of the joint recursion (believed behaviour on the menu),
  the feasibility sets (conditions on continuation sets and menus), the flag count (n ≥ 1), the
  automaton value (a policy that ignores the automaton state), the positivity under weak coverage;
- claims made by hand are marked as such; two entries of the table of updating candidates rest on
  the open `fwd_eq_viewMass`; Proposition 8(a) of the steerability note and the relation
  `ReadingRelationsTFirst` are not proved;
- three entries of `NAMES.md` said "planned" for names that exist in `Trial`.

Not checked: the fifteen library entries of `NAMES.md`, Section 5.2 (the library's folder was not
opened). Outside Stage 2, `plan.md` cites the planned `SafeAgents.CIRL` twice (since task 2.4 a
namespace of `Trial/CIRL/`). The names of the first pass are those of the time (`IsSync`,
`IsMain` before the renames of ruling 83).

**Second pass** (the claims made since `ef6c7ce`: the amendment of ruling 76 and the trials of
the SemiMarkov domain, the measurable layer and assistance games; 118 claims in `plan.md`,
`DECISIONS.md` (Applied lines of rulings 76 to 87), five notes, `NAMES.md`, `Trial/README.md` and
`checkpoints/CHECKPOINT-1.md`): 100 correct, 13 with a different scope, 1 not proved, 2 not found,
2 without a citation; 16 corrections, all applied (`4a42f65`). The ones that matter for the
freeze: the invariance under the copying by round count is proved for the concrete forms under
`CopyOK` and is only the candidate axiom `AxiomRoundCopy` for the abstract objects; C1b is tilted
along its reachable states by the kernel for one round, not in general; the plan's lines on L15
and task 2.17 were out of date since ruling 76; seven names gone before ruling 83 had been renamed
into names that never existed (restored). Code: 152 declarations with `sorry`, all in 25 trial
files, none in `SafeAgents`; no added axiom, `admit` or `native_decide`.

## 7. What the user decided at the checkpoint, and what is left

K1 to K5, K7 and K8 answered (rulings 76 to 81). Design rulings made during the checkpoint:
82 to 85 (the SemiMarkov domain as the domain of results; names; inclusions and the copying by
round count, proved; the record generic in the law type; positive weights; both readings of T),
86 and 89 (assistance games), 87 (the measurable layer), 88 (no robot optimises), 90 (the soft,
power-constrained assistance rule), 91 (steerability as the secondary constraint), 92 to 95
(updating rules: ruling 88 concerns decision rules only; lexicographic beliefs first for readings
of probability zero; two readings of dynamic consistency for soft rules; belief states as
dependency graphs held as a memory with a meaning; `notes/updating-axioms.md`).

A sweep of the plan for robot rules that maximise (ruling 88; by the main session): β_r = ∞
appears in the plan with a tie rule and in candidate theorems, as a limit, which ruling 88
allows; optima inside a metric (the value of an optimiser who observes the state, the
adversarial bases of ruling 69) and equilibria in the bridges are not decision rules of a robot;
expected free energy optimises only in its limit of infinite precision. The robot of the example
of task 2.4 (`SafeAgents/CIRL/Kitchen.lean`) asks below a fixed threshold and otherwise fetches the
more likely item, a hard rule; it is a trial example and is unchanged.

K6, the approval of the freeze, asked last: approved (ruling 96).

## 8. What froze, and what was harder than expected

*What froze*: the interface of the core, `SafeAgents/Core/`, as at commit `1cf89b5`, with the
changes of Section 5 (the library `SafeAgents` then had 1599 constants and no `sorry`); the other
folders of `SafeAgents` grow in Stage 3. Trial files are not
frozen; their 152 statements with `sorry` are work of Stage 3 and later.

*Harder than expected:*

- **Domains.** Three rulings corrected or generalised earlier ones (56, 82, 83), and the inclusion
  of the Round domain in the Tick domain holds only with a time in the state (ruling 84), so the
  copying by round count was proved as well.
- **Actions with memory.** `GameSig.withMemory` cannot be well formed with a chance draw and more
  than one memory; a variant for a set of movers entered the core (ruling 76).
- **Kernel evaluation.** The sort of the reachable states did not evaluate in the kernel (L15),
  and the kernel checks of task 2.4 reach the memory limit at n = 8 for every belief carrier.
- **The measurable layer** shares the shape only with the wait law per whole move, and κ exists
  only for the finest models (ruling 87).
- **Claims.** The two passes of the audit made 38 corrections, among them hypotheses that were not
  named and checks by the kernel that read as general statements.

## 9. Next

After the approval: Stage 3, Phase A (the axioms first), plan Section 7.4.
