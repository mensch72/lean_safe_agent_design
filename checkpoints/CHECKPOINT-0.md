# Checkpoint 0: set-up and representation choices

Date: 3 December 2026. Stage 0 of the plan (Section 7.4) is finished up to this checkpoint. Work
stops here until the user has answered the questions of Section 2.

## 1. The criteria of Checkpoint 0

| Criterion (plan Section 7.4, Stage 0) | State |
|---|---|
| The project builds with the chosen versions | Lean and Mathlib `v4.36.0`; `lake build` and `lake build Trial.CoreSketch.Toy` complete |
| Single-file checks work | `scripts/check.sh` (passes the lakefile's options) |
| Both notes on the libraries exist | yes; in `notes/` |
| Register of discrepancies, list of questions, overview of the materials | yes (122 entries; 83 questions in classes A to E); in `notes/` |
| The plan is corrected from the register | `plan.md` Version 2; Section 1.5 lists the kinds of changes and the markers |
| L1 to L8 and the new items of Section 6.2 recorded with reasons and refutation tests | L1 to L17 in plan Section 6.2; long form in `DECISIONS.md`; compiled sketch in `Trial/CoreSketch/` |
| The user has answered A1 to A4, approved the version plan, decided the proposed amendments | yes: A1 to A4 answered, version plan approved, all 14 amendments approved (3 December 2026) |

Checks run at this checkpoint: the axiom audit (`lake build Audit`: 1,108 declarations of the
sketch, only `propext`, `Classical.choice`, `Quot.sound`), the textual audit
(`scripts/audit.sh`), the source checks (`scripts/check_sources.py`), and a script over
`plan.md` that every cited section, task, rule and question exists. An independent check of the
core design found no blocking problem; its findings and their handling are in `DECISIONS.md`,
Section 3a.

## 2. What the user is asked to decide

A default to which the user does not object stands. Details, options and reasons for every
question are in the list of questions (`notes/questions.md`); the plan cites them by id.

### 2.1 Class A (needed now)

- **A1. How the framework obtains the responsibility library, and from when.** Answered
  (3 December 2026): the library's Lean sources are copied unchanged into this repository as the
  Lake library `Responsibility`, outside the default build, and this copy is the live one; the
  original repository is frozen and no longer touched (plan Section 8.6, `NOTICE`).
- **A2. Reading of decision 8.** Answered (3 December 2026): GameTheory is required by the package
  and imported only by a separate bridge library outside the default build, unless that slows
  builds down much; then the bridge moves into a sub-package with its own lakefile (test at task
  2.14, plan Section 7.3). The bridge holds for real scalars, discount rate 0, a fixed start state
  and resolved ambiguity. The trial bridge comes at the start of Stage 2 (task 2.14), the bridge
  theorems in Stages 3 and 4.
- **A3. Version plan.** Default: Lean and Mathlib `v4.36.0` throughout; no change in the
  responsibility library's repository now (every module it imports compiles unchanged under
  `v4.36.0`; about 430 uses of deprecated names must be replaced before a later release removes
  them). **Approved (3 December 2026).**
- **A4. Public files.** Default: passages that the publication rule excludes are removed from the
  current files (done in `plan.md` Version 2) and a rule is added to plan Section 8.6 after the
  answer; the history of this public repository is not rewritten unless the user says so. Also: may
  the Stage 0 notes (register, questions, overview, notes on the two libraries) be published in
  `notes/`? **Answered (3 December 2026):** yes; the notes are published in `notes/`, after the
  passages that described the state of the paper were reworded; the history is kept.

### 2.2 Proposed amendments of decided text

Decided text was not changed; where the inspection found a reason to change it, the plan added a
line "Proposed amendment (Checkpoint 0, awaiting approval; register …)". **All 14 were approved on 3
December 2026**; the plan now marks them "Amendment (approved at Checkpoint 0, …)". The user's
notes: for decision 3, which measures would change if the quantifiers allowed behaviour strategies
is an interesting theoretical question (kept for task 4.8, question C8); for decision 7, reasoning
about continuity may need the full real line (statements over ℝ, the definitions stay generic). In
Section 6.1:

| Decision | Proposed amendment (short) | Register |
|---|---|---|
| 1. Waypoints | the event that ends a model under a terminal hazard is not a waypoint; the terminal trajectory count is 1 | CO-13 |
| 3. Strategies | the quantifiers of the responsibility measures stay pure (pure profiles of the others with a resolution of ambiguity) | ST-6 |
| 4. Beliefs | the exact belief is defined relative to a full policy profile; independence of the AI player's own policy is proved under recall of its own play | ST-14 |
| 5. Ambiguity | rectangularity is defined by where the ambiguity moves sit | DR-5 |
| 6. Human models | goal averaging and the goal-attainment weights are two objects; π_h(b_h(x), g_h) stays the one human model; the embedding theorem assumes a product of per-human policies | GO-3, EM-2, EM-3 |
| 7. Scalars | an exact example takes an irrational constant as a parameter in the field | WP-2 |
| 8. Code base | the reading of question A2 | DR-4 |
| 9. Groups | "product information" read as: each member's policy reads only its own information map; nothing is pooled without message actions; what a message can do is to be fixed (question C20) | ST-7, HX-8 |
| 11. Horizons | as decision 1, for trajectory counts | CO-13 |
| 13. Power under a policy model | a decision rule is a total, single-valued map from action values to a distribution over actions, with its tie rule as a parameter; where needed it includes a memory update | EM-6, HX-5 |

The same amendments are repeated, with the same register ids, where the plan states the decision
elsewhere (Sections 4.3, 5.2, 5.3, 5.5, 5.6, 5.7, 7.1, Stages 3 to 5). The user's own proposed
amendment of the EMPO scales (factors 1/ζ, 1/ξ, 1/(ηρ)) is question B1 (Checkpoint 2).

### 2.3 Open questions of the core design (defaults stand unless the user objects)

Listed with reasons in `DECISIONS.md`, Section 3: (1) carrier: Mathlib's finitely supported
functions as the reference, weighted lists as the data of a model; (2) terminal state = no pre-event
draw listed; (3) ambiguity resolved per true state in the core (`AmbiguityObservesState`; decided by
the user on 3 December 2026), equal to per-node resolution on tree-shaped models and, to be proved,
for one likelihood of a state event; bounds otherwise (question B6); (4) absent-mindedness judged on
labels, for opened players at moves with at least two actions; (5) landing in a goal after a
sub-move does not count; (6) the occupation kernel is kept until Stage 2; (7) instantaneous
sub-moves are a hypothesis, not a clause of well-formedness; (8) joint goal-conditioned policies are
encoded by a chance move that draws the goal profile.

### 2.3 Decided after the checkpoint review (3 December 2026)

- **Decision 15 (new): characterisations and named hypotheses.** Axiomatic characterisation is a
  main activity. Each one is split into sufficiency (over the generic field, log-free, natural
  parameters), independence (counterexamples over ℚ) and necessity (over ℝ, since in a
  non-Archimedean field the functional equations behind it have further solutions).
  Well-established theorems that Mathlib lacks enter as named hypotheses (plan rule 8a) and are
  replaced by Lean proofs only if resources remain at the end. Task 3.8 is a main task now.

## 3. Known gaps carried into Stage 1

- The non-blocking findings of the independent design check (`DECISIONS.md`, Section 3a): a
  completeness lemma for the path law, the defining equation of values from a closed list of
  states, the rank law and transfer lemmas of `seqCap`, `gacMinOver`, `gacMaxOver`, theorems for
  the `PMF` bridge, checkers for four named predicates.
- The tree view is compiled against a structural copy of the responsibility library's tree type;
  its proofs come with the trial of task 2.3, now that the library is in this repository.
- `autoImplicit = false` is set for the whole package, not only for the library `SafeAgents`
  (task 0.6); kept, since it suits every library of the package.
- The declaration browser exists as a tool (`tools/browser/`); its page is generated once the core
  has declarations.

## 4. What froze, what was harder than expected, time

- Froze at this checkpoint, subject to the answers above: decision 8 and L8 (with A2 and A3), and
  the representation choices L1 to L7 and L10 to L17, each until the Stage 2 trial named in its
  "Test" clause.
- Harder than expected: the carrier of finite distributions. A list-only carrier made equality
  of measures unusable in statements; a third design round with a compiled comparison of three
  carriers led to the two-layer choice of L1. Evaluation by recursion on the rank costs the
  number of paths, so a table evaluator (L15) was added.
- Time: the time box was 12 hours, from about 22:00 UTC on 2 December. Stage 0 ran until about
  04:20 UTC in one session, which then stopped at a spending limit; it was continued from the
  pushed state in a second session from about 07:30 UTC, with no work repeated, and reached this
  checkpoint at about 09:00 UTC, within the box.

## 5. Next

After the answers: Stage 1 (plan Section 7.4) moves the sketch into `SafeAgents/Core/` in the
order of Section 7.3 and proves the items above. The first checkpoint after that is Checkpoint 1.
