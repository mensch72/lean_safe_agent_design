# Questions for the user (Stage 0, for Checkpoint 0)

Merged list of the questions raised by the sixteen Stage 0 reports, by the second readers'
verifications, and by the draft notes on the two libraries. Duplicates are merged; the ids of all
sources are kept. Where a verification corrected a report, the corrected form is used.

*14 December 2026: names updated for ruling 61 (task 2.18): `Profile.Legal`, `legalB`,
`exists_legal`, `StatePolicy.Legal`, `StatePolicy.LegalAtDraws`, `InfoPolicy.LegalOn`,
`Profile.LegalFor` and the lemmas whose names contained `legal` are now `Profile.IsPolicy`,
`isPolicyB`, `exists_isPolicy`, `StatePolicy.IsPolicy`, `StatePolicy.IsPolicyAtDraws`,
`InfoPolicy.IsPolicyOn`, `Profile.IsPolicyFor` and the same names with `isPolicy` (listed in
`NAMES.md`); no statement changed beyond the names. Where the prose says "legal", it means "a
policy": on the menu, and a probability where the menu is not empty.*

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

## 0. How to read this list

**Classes.** Each question is in exactly one class.

- **A** needed now, at Checkpoint 0: Stage 1 or the version plan depends on it.
- **B** needed before the core is frozen at Checkpoint 2 (Stages 1 and 2).
- **C** needed at a later stage, which is named.
- **D** settled by the recommended default unless the user objects; listed for information.
- **E** possible errors or gaps in the papers and notes themselves, with the place in the source;
  for the user's information.

**Fields.** Question; why it matters; options; recommended default with its reason; the stage that
first needs the answer; sources.

**Ids.** `lit-empo-Q4` is question 4 of the section "Questions for the user" of the report
`lit-empo`. `-VQ` is a question that remains after the verification of that report, `-M2` is
missed point 2 of the verification, `-D3` is row D3 of the report's discrepancy table.
`rt-note U1` to `U6` and `Q1` to `Q8` are the items of Sections 5.5 and 10 of the draft note on
`responsibility_theory`; `gt-note 1` to `12` are the items of Section 8.1 of the draft note on
GameTheory. "brief F9, C19" are fixed points and constraints of the design brief for the core.
"plan q3" is question 3 of plan Section 10.

**Source keys** (as in the discrepancy register). `plan:n` = line n of `plan.md`. MT, AP = main
text and appendix of the EMPO paper (Heitzig and Potham 2026); LONG = its earlier long version.
N, S = main text and supplement of the trajectory-power note. SN, SP = steerability note and its
short paper. DC = dynamic-consistency note (CC = its script). DD = design document. M = Dima et al.
(2025). P2, NM = the nested-model drafts (`paper2.tex`, `main.tex`). RP = the responsibility paper
(Heitzig and Hiller, "H&H"). RT = `responsibility_theory`; GT = elazarg/GameTheory. Line numbers
of sources are those of the reports; only the lines named in Section 6.2 were opened again for this
list.

**Already decided by the user** (framework `HISTORY.md`, Section 4; not asked again): repository
details and licence; no continuous integration; pull requests only at checkpoints; reach-type and
waypoint-sequence goals from the start; the rank law; the ambiguity agent as an ordinary mover;
goal weights as a general function into the field. Where a question below touches one of these,
the entry says so.

**After the user's rulings of 3 to 10 December 2026** (`what-belongs-where.md`, Section 1; applied
to the plan and to the code with the batch of 9 and 10 December 2026, plan Section 1.6). The
questions stay as they were asked. What has become of them is said by the notes "After the rulings"
under B5, C1, C18, C21, C25, D2, D3 and E12, by the ruling under C22, and by the answers under B9 to
B12. Two phrases read differently throughout. "Goal weights as a general function into the field" is
the volume of a goal, given with the goal set (B9). "Discount rate 0", in A2 and C17, is "the weight
1 on every move": a game form has no discount rates (ruling 1).

**Not in this list.** Corrections of `plan.md` that need no decision are in the discrepancy
register. One remaining question of a verification (`lit-namdp`, the last of its list) and a
part of one question (`rt-process`, question 1, repeated as the first remaining question of its
verification) concern matters that do not belong in a public file; they are passed on
separately. What A1 keeps of the second is the part that the dependency plan needs.

---

## 1. Class A: needed at Checkpoint 0

Ordered by importance. Only these block: A1 to A3 are the version and dependency plan (decision 8
and L8, which freeze at Stage 0); A4 is in this class because it is urgent, not because Stage 1
depends on it.

### A1. How does the framework obtain the responsibility library, and from when?

- **Question.** Lake obtains a dependency by cloning it, so a reader can build the framework
  only if that reader can clone every required repository. Through which carrier may the
  framework use the Lean sources of `responsibility_theory` (or a part of them), and from when?
- **Why it matters.** It is the missing half of L8 and of plan q3. It decides whether the
  extensive-form view and all of Stage 4 can live in the framework repository, where the trial
  file of task 2.3 may be kept, and how the lakefile is laid out. Which forms of the library
  outside readers can obtain (archived snapshots, the hosted declaration browser) only the user
  knows (rt-process-Q1, -VQ1).
- **Options.**
  (B) a Lake dependency on a separate export of the Lean sources (generated by script from a
  fixed commit, with the framework's version pins), required at a fixed commit;
  (C) a read-only copy inside the framework repository, module names unchanged, as a second Lake
  library outside the default build, refreshed only by script, with licence text and notice of
  origin;
  (F) wait: no file of the framework repository imports the library until the user has named
  the carrier;
  (A) a dependency on the library's working repository itself (plan Section 8.6, item 24, as
  written); it holds paper sources and working notes besides the Lean code, and every reader
  would have to be able to clone it;
  (D) the code moved into the framework's module hierarchy (module names and every cited path
  change; two diverging copies);
  (E) conversion of the library to Lean's module system (all 343 files; a decision for the
  library, not for this project).
- **Recommended default.** F now; B as soon as the user has named the carrier and the time; C if
  no further repository is wanted. In every case the library stays a separate unit with unchanged
  module names and file contents, and the framework files that import it are ordinary files in a
  Lake library of their own (or a sub-package), outside the default build. Reason: Stages 1 and 3
  need no import of the library (the first need is trial task 2.3); B keeps one live copy and
  realises plan Section 8.6, item 24; a module file cannot import the library's ordinary files
  (tested), so the importing files must be kept apart from `Core/` anyway.
- **Answered (3 December 2026).** C, with a change: the copy is the live one. The repository
  `responsibility_theory` will not become public, but its library may; its Lean sources were copied
  unchanged into this repository as the Lake library `Responsibility` (source commit `3b9918d`). A
  revision of the paper revises this copy; the original repository is no longer touched.
- **First needed.** Checkpoint 0 (record of L8); the first import is in Stage 2 (task 2.3).
- **Sources.** rt-process-Q1, -Q2, -VQ1, -VQ2, -D1, -D6, -M2; rt-note U1, U2, Q1; lit-design-VQ
  (reuse), -M3; gt-tooling-VQ1, -M5; plan q3; plan:1047–1053, 1523–1530.

### A2. Decision 8: does "build on GameTheory wherever it fits" mean bridge theorems in a separate
library?

- **Question.** May decision 8 be read as: the main library never imports GameTheory; a separate
  bridge library connects the two by theorems, and the framework reuses GameTheory's conventions?
  And is a bridge that holds for real scalars, discount rate 0, a fixed start state and resolved
  ambiguity enough for "compatible with other people's work"?
- **Why it matters.** Decision 8 freezes at Stage 0, and the reading changes its meaning.
  GameTheory's types carry Mathlib's `PMF` (values in ℝ≥0∞) and real utilities, so no definition
  over a generic ordered field (decision 7) can be built on them. Its recorded rules exclude a
  generic-field probability carrier, sub-stochastic steps and moves without a law. Its design
  changed at the level of public semantics in November 2026, and it has one maintainer. The answer
  fixes the module layout, the lakefile and the upgrade rule (plan rule 13a).
- **Options.** (A) GameTheory importable by the main library; (B) required by the package and
  imported only by a separate bridge library that is not a default target; (C) as B, in a
  sub-package with its own lakefile; (D) no dependency, aligned vocabulary only (no theorem
  connects the libraries, against decision 8). For the scope: the restricted bridge; or asking
  the maintainer for extensions on their side (against its recorded decisions; a large and
  uncertain commitment).
- **Recommended default.** B with the restricted bridge. The requirement and one trial bridge
  file are added at the start of Stage 2 (the bridge constrains L3, L4 and L7, so it must be tried
  before the core is frozen); the bridge theorems follow in Stages 3 and 4 as cross-checks and are
  not checkpoint criteria. Moving from B to C later changes no Lean file. Reason: the generic
  field of the core; the core must not wait for another library's releases; a default build then
  fetches GameTheory but does not compile it (tested).
- **Answered (3 December 2026).** B, but only if requiring GameTheory does not slow builds down
  much; otherwise C. Measured when the requirement is added (task 2.14); plan Section 7.3 states the
  threshold. Measured on 3 December 2026: no slowdown beyond 0.2 s for a build with nothing to do,
  and 19 s for the fetch; B stands.
- **First needed.** Checkpoint 0 (decision 8 and L8 freeze).
- **Sources.** gt-note 1, 2, 5; gt-tooling-Q1, -VQ1, -D3; gt-protocol-Q1; gt-design-Q1 (first
  half), -D4, -M2, -M5; gt-prob-D4, -D5.

### A3. Version plan: one toolchain, and no change in the library's repository now?

- **Question.** Is the following version plan approved: Lean and Mathlib `v4.36.0` for the whole
  project (GameTheory's version), and no change in `responsibility_theory` now? If a change there
  is wanted (version pins, replacing about 430 uses of deprecated names): on which branch and
  under which commit identity, and does that repository follow the framework's monthly upgrades or
  only its own milestones?
- **Why it matters.** The user's approval of the version plan is a criterion of Checkpoint 0. The
  plan (Section 8.6 and L8) says that the library is first adapted in its own repository and the
  framework then depends on the adapted commit. The trial build shows that this is not needed:
  the 341 modules that the library's root file imports compile unchanged under `v4.36.0`
  (0 breakages, 0 shifted lines; the one further module is the stand-alone file of E9, whose
  defect is older than the upgrade), and Lake compiles a dependency with the root's toolchain and
  Mathlib. The deprecated names compile with
  warnings today and will fail when Lean removes them.
- **Options.** (a) no change in the library now; the framework compiles its present Lean sources
  with its own pins; (b) the version change only (three configuration lines, regenerated manifest
  and browser data); (c) the version change and, as a separate commit, the renames, followed by
  the library's citation checks.
- **Recommended default.** (a). When a change becomes necessary, make it on a new upgrade branch
  from the present head of `main` (commit `3b9918d`) under the library's own rules, at one of the
  library's milestones, and before the Lean release that removes the deprecated names. Reason: no
  cited line moves; one live copy remains; the framework is not held up. To be tested once before
  it is relied on: that Lake builds the library's present commit, with its own older pin files,
  under the framework's toolchain (the probe used a copy with changed pins).
- **Answered (3 December 2026).** Approved.
- **First needed.** Checkpoint 0.
- **Sources.** gt-tooling-Q2, -VQ2, -M2, -D1; rt-process-Q3, -VQ4; rt-note U3; gt-note (closing
  remark of Section 8.1, items 1, 2, 10); trial-upgrade report, Sections 1 and 10; plan q3;
  plan:1545–1552.

### A4. Passages in public files that the publication rule excludes

- **Question.** The report `rt-process` (row D7 and missed point 3 of its verification) lists
  passages of this repository's public files, mainly in `plan.md` (plan:1537–1544 and the lines
  named there), that should not stand in a public file. Should they be removed when the plan is
  corrected, and must the history of the public repository be cleaned as well?
- **Why it matters.** Every further push adds to the history that would have to be cleaned. The
  second half can be decided only by the user.
- **Options.** (a) remove the passages from the current files and add a rule to plan Section 8.6;
  (b) in addition rewrite the history of the public repository; (c) leave them.
- **Recommended default.** (a) with the correction of the plan after Checkpoint 0; (b) only on the
  user's instruction, since rewriting the history of a public repository cannot be undone and
  breaks existing clones.
- **Answered (3 December 2026).** (a), and the Stage 0 notes are published in `notes/`.
- **First needed.** Checkpoint 0.
- **Sources.** rt-process-VQ3, -D7, -M3; rt-note U6; lit-design-D25 (verdict).

---

## 2. Class B: needed before the core is frozen (Checkpoint 2)

Ordered by importance. None blocks the start of Stage 1, because each has a default under which
work can begin; B3, B4 and B6 are needed during Stage 1, B8 at its end, the others in Stage 2.
Since plan Version 3 (3 December 2026): B1 and B2 are first needed by task 3.2, and B4, which was
reformulated at Checkpoint 1, by the axiomatics of Stage 3; none of the three is needed before
Checkpoint 2.

B9 to B12 were added in Stage 2 by the review of 3 December 2026 (`what-belongs-where.md`). They
stand last, out of the order of importance. All four were answered on 4 December 2026; the
specification that follows from the answers is `model-design.md`.

### B1. Normalisation of the EMPO scales: is it adopted, and in which reading?

- **Question.** The proposal puts the factor 1/ζ in front of I_h(s), 1/ξ in front of P(s) and
  1/(ηρ) in front of L(s_t). Is it adopted, and is the intended reading that each level uses the
  normalised level below it ("reading A")? Three points are not covered by its wording: (i) does
  trajectory-specific power T, which has no numbered equation, get the factor 1/η; (ii) do ξ and
  η keep their letters although their numerical meaning changes (ξ = ζ ξ₀, η = ζ ξ₀ η₀ in terms
  of the paper's values); (iii) does ρ stay the exponent of the discounted sum, and not ρ′ = ηρ?
  And (iv): do the paper's symbols I_h, P, L then denote the normalised quantities?
- **Why it matters.** The EMPO paper is a mature source and has no such factors; its
  propositions leave a scale factor λ free, which is what admits the proposal (lit-empo-D9). The
  answer changes plan Section 3.3, the wording of decision 7, every EMPO definition over ℝ, the
  sentence "2^(I_h) is the count" (the count becomes 2^(ζ I_h)), the condition for exact
  arithmetic over ℚ (several humans: ξ/ζ and η/ξ natural numbers; one human: ζ and η/ζ), the
  constants of several results, and the numbers of the notes. Without (i) a trajectory without
  uncertainty gives L = T/η, not L = T.
- **Options.** (a) adopt reading A, with 1/η on T; (b) adopt for I_h, P and L only, as worded;
  (c) keep the paper's scales.
- **Recommended default.** Independent of the answer: the exact layer is parametrised by natural
  exponents on count-level quantities (X_h = Σ_g C^ζ and its powers), and logarithms and factors
  appear only in the layer over ℝ; this covers the paper's scales and the proposal alike. In the
  layer over ℝ: (a), with ξ, η and ρ kept as letters and their changed meaning recorded in
  `NAMES.md`. Until the user decides (iv), the paper's symbols keep the paper's meaning and the
  normalised quantities carry a distinguishing mark (plan Section 8.1, rule 5); theorems give the
  conversion. Reason: under reading A every level shifts by ld γ under a common delay
  (recomputed in the verification of lit-empo-D15), and with 1/η on T a certain trajectory has
  L = T (lit-design-M4).
- **First needed.** Task 3.2 (Stage 3, Phase B); until plan Version 3 it was trial file 2.1, which
  now defines no metric formula. It was convenient to answer at Checkpoint 0, because
  Section 3.3 and decision 7 are reworded then.
- **Sources.** lit-empo-Q1, -D15, -M5; lit-design-Q2(b), -VQ, -D12, -M4; gt-prob-Q2(a), -D1 and
  the verification's remark on its questions; lit-traj-D20; lit-steer-D14; names draft,
  Section 6, item 3; brief C23.
- **Answered (13 December 2026; ruling 70).** (a): reading A, with 1/η on T; the rest of the
  default as recommended.

### B2. Normalisation: which robot policy goes with the normalised L?

- **Question.** The proposal is silent on the policy (equation (5) of the paper, a Boltzmann
  policy in Q_r; the notes call it the power-law policy). Which form is meant?
- **Why it matters.** Read literally with the new L, equation (5) is a different policy wherever
  a robot action has random successors. The other two forms are the paper's policy; they differ
  in the meaning of β_r (the dynamic-consistency note's β_r = 1 becomes 2, and the special value
  moves from 1 to ηρ).
- **Options.** (a) equation (5) literally with the new L; (b) Q_r normalised like L, giving
  π_r ∝ (E 2^(−ηρ L(s′)))^(−β_r/(ηρ)); (c) the paper's policy unchanged, stated through
  2^(−ηρ L).
- **Recommended default.** (b) in the layer over ℝ; in the exact layer the rule is stated through
  the log-free quantity E 2^(−ηρ L), which equals the paper's E 2^(−L), with the exponent as a
  parameter, so that (b) and (c) are one definition. Reason: (a) changes a mature source's
  policy; (b) keeps β_r attached to a quantity on the scale of L (recommendation of lit-empo).
- **First needed.** Task 3.2 (Stage 3, Phase B; until plan Version 3: trial file 2.1); the values
  of β_r in the examples of Stage 3.
- **Sources.** lit-empo-Q2; lit-design-Q2(a); gt-prob-Q2(b); lit-namdp-VQ6; lit-dyncon-D10 and
  the closing remark of its questions.
- **Answered (13 December 2026; ruling 71).** Not fixed: "don't fix it, rather derive it from
  suitable axioms". The forms are candidates, studied axiomatically.
- **Findings (25 December 2026; `notes/phase-b-decision-rules.md`), no choice.** Candidate axioms
  force the forms (b) and (c); between them decides only whether β_r carries the unit of L. The form
  (a) can favour the action with the lower long-term power where ηρ ≠ 1.

### B3. Cyclic (stationary) examples: exact reproduction, or an event cut with an error bound?

- **Question.** The example of the trajectory-power note is stationary: its count kernel is not
  nilpotent and has row sums up to 97/64; Propositions 8 and 10 of the EMPO paper also contain
  infinite sums. Should the framework reproduce such numbers exactly, which needs a solution of
  V = c + KV for kernels that do not lower a rank, or is a cut after n events with a stated error
  bound enough?
- **Why it matters.** Requirement R11 and the rank law (decided) exclude cyclic models, and task
  1.4 fixes what the linear core solves. If cyclic models were admitted in general, the joint
  backward induction of decision 13 and the power-law policy would become fixed-point problems,
  since no state is "later". The existing truncation bound of the plan is for bounded metrics;
  counts are not bounded.
- **Options.** (a) keep R11; reproduce such examples by an event cut, with a bound for counts
  (lit-traj-D7; to be proved); (b) in addition, outside the rank-based core and for fixed policies
  only, a certificate: a non-negative solution of V = c + KV with c > 0 on a finite state set is
  the only solution (derivation of the second reader, to be proved; "I − K invertible" is not a
  certificate); (c) admit cyclic models in the core.
- **Recommended default.** (a), with (b) as an optional module for checking stationary examples
  exactly; not (c). Decision 13 stays restricted to models with a rank. Reason: the user's rank
  decision; (b) needs no change to the core.
- **First needed.** Stage 1 (task 1.4); examples in Stage 3.
- **Sources.** lit-traj-Q1, -VQ (first addition), -D2 (with its corrected resolution), -D7, -M1,
  -M3; lit-empo-D10; lit-design-D13.
- **Status (11 December 2026).** With ruling 48 the user wrote that "the current world time can
  easily be assumed part of the state since models are acyclic anyway". That confirms the rank law
  for the models of the framework, so option (c) does not arise. Options (a) and (b) need no
  change to the core, so what remains of B3 (whether the optional exact module (b) is built for
  stationary examples) does not affect the freeze of Checkpoint 2; the checkpoint note proposes to
  move it to the examples of Stage 3, as B1 and B2 moved to task 3.2. Not answered by the user.
- **Answered (13 December 2026; ruling 50).** "Not needed": stationary examples are reproduced
  only by an event cut with an error bound; no exact module.

### B4. Which events enter a trajectory goal's event sequence?

- **Reformulated at Checkpoint 1 (the user, 3 December 2026).** The original question ("one joint
  model, or one model per human?") is settled by decision 14: every single-level model contains all
  of its level's players; a per-human picture could only be a coarser level, linked by a map.
- **Question.** In the trajectory-power note's example each human's model lacks the other agents'
  private events, and by decision 1 every event is a waypoint for every human, so the counts
  differ. Which events enter the event sequence of a human's trajectory goal?
- **Constraint.** No new parameter (such as per-human waypoint flags): trajectory goals were
  introduced to remove a parameter, the goal set.
- **How it is settled.** By axioms on the count and what they imply (task 3.8; decision 15). One
  candidate axiom is recursive computability; the user's intuition is that it forces every event
  along a trajectory to enter. Both possibilities (every event; a subset derived from the model)
  stay open until then. The freeze of decision 1 is postponed to Stage 3.
- **Also open.** On which state components Ψ and p₀ (in finite models: w) are defined.
- **Sources.** lit-traj-Q3, -D8, -D9. See also E12.
- *Status (25 December 2026; step (g) of task 3.8).* Answered by theorems on the covered domains:
  every event enters, and under partial observability the world states are the waypoints if the
  recursion is asked of them (`checkpoints/CHECKPOINT-3.md`, Section 4, which lists what is not
  covered). Decision 1 is frozen on these domains (ruling 116).

### B5. The human model for trajectory goals: an aiming map, or a policy for whole goals?

- **Question.** For goals that are sequences of waypoints, is the primitive the note's aiming
  map (a policy conditioned on the next target, the event type and the information state), with
  the count defined by a kernel? Or the plan's policy π_h(b_h(x), g_h) for whole goal labels,
  with the count recursion proved under a stepwise hypothesis? And are goal types that are
  canonical in the state space (all finite sequences of states) exempt from "labels are fixed
  before the state type"?
- **Why it matters.** The recursion V_h = 1 + K_h V_h holds when the human aims at the next
  target only; for a policy that depends on the whole sequence the kernel K_h is not defined in
  general. Decision 6 names one human model; L6 fixes labels before the state type, while the
  canonical label type depends on it.
- **Options.** (a) the count is defined by the kernel, with the aiming map as model data for
  trajectory goals; π_h(b, g) remains the model for goal labels in general; an agreement theorem
  covers the common case; (b) π_h(b, g) only, and the recursion under a stepwise hypothesis;
  (c) an exemption from L6 for canonical goal types.
- **Recommended default.** (a). It needs no label type for the count and so no exemption. How an
  actual goal that is a trajectory goal is stored in the state remains open (lit-traj-M2).
- **First needed.** Stage 2 (trial file 2.1); freezes with decision 6 at Stage 3.
- **Sources.** lit-traj-Q2, -VQ (second addition), -D3, -D10, -M2; brief C22.
- **After the rulings (ruling 19; applied with the batch of 9 and 10 December 2026).** The first two
  parts are settled, in neither of the forms asked. For a goal that is a sequence of targets the
  modeller's belief is one joint behaviour of the believed players for each aim, that is for each
  target. It is a field of the modeller's record (`cond` of `HumanModel`,
  `SafeAgents/Models/Humans.lean`) and no argument of a metric. The behaviour for a whole sequence
  follows leg by leg; that it does is the named Assumption T, "one target at a time"
  (`model-design.md`, Section 5.3), which takes the place of the stepwise hypothesis and is to be
  admitted wherever it is used: convenient, and not perfectly realistic. The third part keeps its
  default (no exemption is needed), and how an actual goal that is a trajectory goal is stored in
  the state stays open (plan Sections 4.3 and 5.6, decision 6).
- **Answered (14 December 2026, at Checkpoint 2).** The third part: the default, no exemption (the
  rule of L6 concerns stored labels only); how an actual trajectory goal is stored stays open for
  Stage 3 with decision 6.

### B6. Is ambiguity resolved per state or per history?

- **Question.** In the responsibility library a resolution of ambiguity is chosen separately at
  each node of the tree, that is, per history. The plan calls ambiguity "rectangular" per state.
  The two differ when a state is reached by several histories. Which does the framework use?
- **Why it matters.** The responsibility values differ (lit-resp, Example C). Task 1.3 defines
  resolutions; decision 5 freezes at Stage 4. The nested-model drafts need one set per
  state–action pair, with the ambiguity move after the agent's action.
- **Options.** (a) in the core a resolution is the policy of the ambiguity agent on its
  information states (the user's decision that it is an ordinary mover); the extensive-form view
  resolves per history, as the library does; (b) per state everywhere, and models must store
  enough history in the state at ambiguity moves; (c) per history everywhere.
- **Answered (3 December 2026).** Per true state in the core: ambiguity is a feature of the world,
  not of anyone's knowledge. The named predicate `AmbiguityObservesState` asks that the ambiguity
  agent's information map distinguish all states. The view resolves per history; the two agree on
  tree-shaped models and, to be proved, for one likelihood of an event determined by states;
  bounds otherwise. Rectangularity is defined by where ambiguity moves sit (lit-namdp-D4).
- **Findings (25 December 2026, trial).** On tree-shaped models the two attain the same likelihoods
  (`range_like_treeView_treeShaped`, `Trial/Resp/UnfoldCore.lean`). In general they do not: for an
  event that reads the path, a resolution per history can give the likelihood 1 where every
  resolution per state gives 1/2 (`not_PerDrawAttains`, `Trial/Resp/UnfoldPerState.lean`). For an
  event determined by states the least probabilities over the two kinds of resolutions agree in the
  core's model, and so do the greatest: one recursion on the states gives both
  (`isLeast_worstValue_hist`, `isLeast_worstValue`, `Trial/Ambiguity/WorstCase.lean`, task 4.6;
  for the greatest change the signs, by hand). The same for the likelihoods of the tree view is not
  written.
- **First needed.** Stage 1 (task 1.3); trial file 2.3.
- **Sources.** rt-core-Q3, -D5; rt-results-Q4, -D7; lit-resp-Q1, -VQ1, -D4; rt-note Q6;
  lit-namdp-D4; brief C7.

### B7. Contact with GameTheory's maintainer

- **Question.** The plan asks to propose an interface to GameTheory's maintainer before code
  depends on it. When, by whom and through which channel is the contact made, and may the project
  be described there?
- **Why it matters.** The first code that depends on GameTheory is the trial bridge of Stage 2
  (A2). The agenda would be: which declarations count as stable; whether the release tag is the
  supported pin; support for importers that are ordinary files. Nothing would be requested that
  its rules exclude.
- **Options.** (a) the user writes, before Stage 2; (b) the user approves a text prepared by the
  project; (c) no contact until a bridge theorem exists.
- **Recommended default.** (b), before the dependency is added in Stage 2, with the interface
  list of the draft note on GameTheory (its Section 5.4) as the agenda. Reason: the plan's own
  rule (plan:1157–1159).
- **First needed.** Before Stage 2.
- **Sources.** gt-design-Q3, -VQ4; gt-note 3.
- **Answered (3 December 2026).** Neither (b) nor (c) as worded: the dependency is added now, pinned
  at the release tag, as GameTheory's README asks of its clients, and the trial bridge of task 2.14
  is written without contact. The maintainer is contacted when a bridge theorem is planned, with a
  text prepared by the project that the user approves then; the trial shows which declarations the
  bridge relies on.

### B8. Contributions to Mathlib or to GameTheory

- **Question.** Should general, game-free results of this project (lemmas on finite distributions
  over ordered fields, rank-based linear systems) be offered to Mathlib or to `GameTheory.Math`,
  or stay in this repository?
- **Why it matters.** Both libraries accept only files that use Lean's module system, and a
  module file cannot import the responsibility library. The answer sets whether and when a part
  of the core is converted to module files. Mathlib's home for such lemmas is
  `Convexity.StdSimplex`; GameTheory has declined a scalar-generic expectation layer and admits
  game-free mathematics only with a consumer on its side.
- **Options.** (a) keep everything here; (b) offer to Mathlib, as plan rule 13a says, in one
  batch of module files after Checkpoint 1; (c) also offer to `GameTheory.Math`.
- **Recommended default.** (b); nothing for GameTheory unless its maintainer asks (B7). Reason:
  the recorded decisions on GameTheory's side; converting ordinary files whose imports are module
  files is mechanical.
- **First needed.** End of Stage 1.
- **Sources.** gt-design-Q1, -VQ1, -M2; gt-prob-Q1, -M1, -M2 and the verification's remark on
  question 1; gt-note 4; gt-tooling-M3, -M4.
- **Answered (13 December 2026, ruling 60).** The default (b): offer to Mathlib in one batch of
  module files; nothing to GameTheory unless its maintainer asks.

### B9. The goal measure: given with the goal set, or chosen with the metric?

- **Added.** In Stage 2, by the review of 3 December 2026 (`what-belongs-where.md`, Section 7),
  after the user's ruling that there is no goal averaging but goal integration with a measure that
  is not a probability measure.
- **Question.** Is the measure with which a metric integrates over a human's goals given together
  with the goal set, as part of the description of the human, or is it chosen with the metric?
- **Why it matters.** It decides whether the measure is a field of the model of the agents, and with
  it part of what a domain quantifies over, or an argument of the metrics.
- **Options.** (a) Given with the goal set: the axioms vary the goal set (adding a goal, products),
  and a measure must then be at hand on every goal set. (b) Chosen with the metric: in the
  trajectory-power note the weight of a target set A is (Ψ(A)/p₀)^(1−ζ) (plan:1653), which contains
  the metric's exponent ζ and the importance measure; in the EMPO paper it is plain counting; and
  the goal set itself was called a parameter (B4).
- **Recommended default.** None. Until the answer the trial keeps the weight where it is
  (`GoalSpec.weight`).
- **Answered (4 December 2026).** (a), given with the goal set. Goals are lumpy objects with a kind
  of volume, and the volumes add up when goals are merged into a more general goal; this is
  intuitive at least for state-set goals and trajectory goals. Goals of the utility-function kind
  are hoped to need no weights: they occur only in `CIRL`, which needs a prior belief over them
  instead. The stored quantity is the volume; the weight (Ψ(A)/p₀)^(1−ζ) of a coarse target is
  derived from it and the metric's exponent (`what-belongs-where.md`, Section 7, question 1).
- **First needed.** Stage 2: the recorded batch of `what-belongs-where.md`, which comes before part
  (e) of task 2.1.
- **Sources.** `what-belongs-where.md`, Sections 3 and 7; plan:690–696, 1645–1657; C1.
- **Applied (the batch of 9 and 10 December 2026).** `GoalSet.volume`
  (`SafeAgents/Models/GoalSets.lean`); in the Round domain every goal has the volume 1 (ruling 12).
  That volumes add up when goals are merged is a named property of two goal sets (`GoalSet.IsMerge`)
  and no law of the type, which is a reading (`model-design.md`, Section 11.2). The trial no longer
  reads `GoalSpec.weight` (plan Section 5.5).

### B10. Ψ and p₀: the evaluator's choice, or a fact about the human?

- **Added.** In Stage 2, as B9.
- **Question.** Is the importance measure Ψ (how much a region of states matters) the evaluator's
  choice, and the precision p₀ (how precisely a human can aim) a fact about the human?
- **Why it matters.** The trial stores the weight w = Ψ/p₀ on the states for each human, beside the
  game form (`PowerData.stateWeight`). If Ψ is a parameter of a metric, it leaves that record; if p₀
  is a fact about the human, it stays.
- **Options.** (a) Both normative, as the plan says ("Ψ and p₀ are normative inputs, like ζ",
  plan:1632; glossary, plan:679–681). (b) Ψ a parameter of the metric and p₀ a feature of the human:
  the plan reports that the note calls p₀ a feature of the human (plan:1640), and p₀ is a bound on
  every landing distribution (Assumption A), a statement about the world.
- **Recommended default.** (b), the review's reading, with Assumption A as a law that links the
  world model to both. Not applied before the answer.
- **Answered (4 December 2026).** Neither option as worded. Ψ is the analyst's choice and is
  treated as a feature of the world model. p₀ is a specification of the goal set: it sets the size
  of the trajectory targets. The note uses p₀ in two roles, as the bound of Assumption A on the
  landing distributions and as the calibration (W1) of the weight; a check showed that the second
  is no mere scale (the count carries p₀^(ζ−1) once per event, and the robot's choice can depend
  on it). There is to be a type of goal sets, not only a type of goals, and the trajectory-power
  note is read as defining a subtype of it, the precision-defined trajectory goal set with the
  parameter p₀. Assumption A becomes a named property of a goal set over a world model
  (`what-belongs-where.md`, Section 7, question 2).
- **First needed.** Stage 2: the recorded batch of `what-belongs-where.md`, which comes before part
  (e) of task 2.1.
- **Sources.** `what-belongs-where.md`, Sections 3, 6.1 and 7; B4 ("Also open"); E12.
- **Applied (the batch of 9 and 10 December 2026).** Ψ is the field `importance` of `WorldModel`,
  and every model has its own (ruling 25). The precision-defined trajectory goal set is
  `GoalSet.trajectory`, with the parameter p₀. For Assumption A there are two named properties,
  which keep different names: the landing bound for a weight on the states
  (`EventGameForm.LandingBound`) and "capability at most volume" for a goal set
  (`GoalSet.CapBelowVolume`; `model-design.md`, Section 5.6). `PowerData.stateWeight` went (plan
  Section 5.5).

### B11. Joint policies: may the choices within one step be correlated?

- **Added.** In Stage 2, as B9, after the user's ruling that π_{−h}(g_h), the joint behaviour policy
  of all non-robot agents except h conditioned on h's goal, and π_H, a joint policy that is not
  conditioned, are primitives.
- **Question.** May the choices of the agents within one step be correlated, or is a joint policy
  one independent policy per agent?
- **Why it matters.** It decides the type of the two primitives. In the event game form a profile
  gives one policy per mover; a correlated choice needs a chance sub-move that draws a
  recommendation for each mover (plan:1059–1062). In the Round domain written as a type, a
  correlated joint policy needs a different law of the next state.
- **Options.** (a) Independent: one policy per agent. (b) Possibly correlated.
- **Recommended default.** (a), the plan's default so far (C1, part (i)); the paper has a joint
  policy on the humans' action profiles, while its equations use per-human policies (plan:317–321).
- **Answered (4 December 2026).** (b), they may be correlated: a coarse-grained model may not
  resolve some of the possibilities of correlation that the agents have. Only on the analyst's
  finest continuous model must they be uncorrelated, because that model is taken to be the full
  reality. Further: the action of h itself may be correlated with the others' actions, so there is
  one joint policy of all non-robot agents conditioned on the goal g_h of h, of which π_h(g_h) and
  π_{−h}(g_h) are the two parts; uncorrelated cases are special cases. The default of C1, part
  (i), is superseded (`what-belongs-where.md`, Section 7, question 3).
- **First needed.** Stage 2: the recorded batch of `what-belongs-where.md`, which comes before part
  (e) of task 2.1.
- **Sources.** `what-belongs-where.md`, Sections 5 and 7; C1.
- **Applied (the batch of 9 and 10 December 2026).** The believed behaviour is a joint policy that
  reads the event type and the tuple of the information states of the believed players
  (`InfoPolicy`, `SafeAgents/Core/Fin.lean`); it may be correlated, and no chance move is needed
  (ruling 12). The record holds one such policy for each aim of each human and one that is not
  conditioned on a goal (`cond` and `joint` of `HumanModel`). "Uncorrelated" is a named property
  (`HumanModel.Uncorrelated`; plan Section 5.2, L11).

### B12. "All non-robot agents": every player that is not an AI player?

- **Added.** In Stage 2, as B11.
- **Question.** Do π_{−h}(g_h) and π_H cover every player that is not an AI player, including
  players whose power no metric counts?
- **Why it matters.** It decides whose parts of the two primitives are read, and which movers the
  laws on them speak about.
- **Options.** (a) Every player that is not an AI player. (b) Only the humans whose power is
  counted.
- **Recommended default.** (a), the review's reading. Chance stays part of the world model, and so
  does the ambiguity agent, which the power strand leaves aside until Stage 6 (C23).
- **Answered (4 December 2026).** (a). Background given by the user: to avoid problems of
  population axiology such as repugnant conclusions, a metric may compute PP(s) at every future
  state s by summing only over the humans alive at the current state, so that LP at the current
  state does not depend on the future power of humans who are not yet born. The set of the humans
  counted is thus an argument of the metrics that aggregate over humans
  (`what-belongs-where.md`, Section 7, question 4).
- **First needed.** Stage 2: the recorded batch of `what-belongs-where.md`, which comes before part
  (e) of task 2.1.
- **Sources.** `what-belongs-where.md`, Section 7; plan:407–408 (whose power counts).
- **Applied (the batch of 9 and 10 December 2026).** The record covers every player that is not the
  modeller's own, other robots included (ruling 17; `own` and `believed`). The humans whose power
  counts are the field `relevant` of `HumanModel`, a function of the state, and in addition an
  argument of the objects that aggregate over humans (ruling 12); who is counted where the
  population changes is the rule of each candidate (ruling 28).

---

## 3. Class C: needed at a later stage

Grouped by the stage that first needs the answer. Each entry has a default under which the
trial definitions of Stage 2 can be written.

### Stage 3 (EMPO)

**C1. Goal averaging, weights in the sum over goals, and joint or product human policies.**
- *Question.* The EMPO paper leaves three things open. (i) May the humans' policy be a joint law
  π_ℋ(s, g) over their action profile that depends on the whole goal profile (MT:146), or only a
  product of per-human policies π_h(s, g_h), as its equations use? (ii) With which measure are
  the other humans' goals averaged (the paper says only "averaged", MT:212)? (iii) Does each goal
  label have weight 1 in the sum over goals of I_h in the flat case?
- *Why it matters.* The embedding theorem (task 3.1) must name all three. Hidden sub-moves give
  product policies only. A uniform probability weight in the sum of I_h would shift I_h by
  −ld #𝒢_h and break I_h ≥ 0 and the "1 bit" of Corollary 1. L changes when an unreachable goal is
  added to the average (3.618 against 3.625 in the dynamic-consistency note).
- *Options.* (i) products only; or joint laws through a chance sub-move that draws private
  recommendations, or through one mover for the humans' joint action. (ii) a probability measure
  on goal labels given as model data, uniform in the flat case; or a measure derived from Ψ.
  (iii) weight 1 per label; or probability weights.
- *Default.* Products, with the embedding theorem under that hypothesis. Two separate pieces of
  model data: the weights of the sum in I_h (a general function into the field, as decided; 1 per
  label in the flat case) and, per state, a probability measure for the averages over the others'
  goals (uniform in the flat case, the empty goal included where it is a label). Reason: the
  paper's own equations are per human; this reproduces the dynamic-consistency note.
- *First needed.* Stage 3 (task 3.1; freeze of decision 6). Trial file 2.1 keeps both as data.
- *Sources.* lit-empo-Q4, -VQ, -D3, -D4, -M2; gt-strands-Q3, -VQ1, -D2, -M1; gt-note 9;
  lit-dyncon-D7 and the closing remark of its questions; lit-traj-D4; brief C21.
- **After the rulings (rulings 3, 4, 12, 22 and 26; applied with the batch of 9 and 10 December
  2026).** Overtaken, with its default. There is no goal averaging and no goal-averaging measure
  (rulings 3 and 4). On (i) and (ii): the modeller's record gives two believed behaviours directly,
  π_H(g_h), the joint behaviour of the believed players given an aim of the human h, and π⁰_H, which
  is not conditioned on a goal. Both are joint policies on the tuple of the information states of
  the believed players and may be correlated; no chance move is needed (rulings 4 and 12; B11). The
  paper's policy for a whole profile of goals is no datum, and averaging it is one named way of
  obtaining the two (ruling 22). No relation between the two is a law (ruling 26). On (iii): a goal
  set carries a volume for each goal (B9), and in the Round domain every goal has the volume 1
  (ruling 12). The embedding theorem (task 3.1) is stated with these data: `cond` and `joint` of
  `HumanModel`, `InfoPolicy`, `GoalSet.volume` (plan Sections 3.3, 5.5 and 5.6, decision 6).

**C2. What "1 bit" means in Corollary 1 if the scales are normalised** (applies only if B1 is
adopted).
- *Question.* Should "1 bit" mean one unit of the normalised I_h (bound k ≤ 2^ξ − 1; one unit is
  2^ζ certain options) or a binary choice (bound k ≤ 2^(ξ/ζ) − 1)? Is the unit still called "bits"?
- *Why it matters.* Task 3.7 names this corollary; the two readings give different theorems.
- *Options.* The two readings.
- *Default.* State the corollary in log-free form for a binary choice, with the natural exponent
  m = ξ/ζ; leave the wording to the user and avoid "bit" for the normalised unit until then.
  Reason: the log-free form is exact over ℚ and does not depend on the name of the unit.
- *First needed.* Stage 3 (task 3.7).
- *Sources.* lit-empo-Q3, -D16.
- *Answered (13 December 2026; ruling 72).* "generalize it into a corollary about any initial
  level of I": both readings are cases of it.

**C3. Which examples of the dynamic-consistency note become Lean examples, and on which scale?**
- *Question.* Nothing in that note is proved. Which of its examples should be stated and checked
  in Lean? If B1 is adopted: with η = 2 (the note's numbers, exact over ℚ) or recomputed with
  η = 1 (irrational values)? Are the notes themselves to be restated on the new scales?
- *Why it matters.* Task 3.7 chooses examples with the user. In the trajectory-power note the
  reported bits would be divided by ζ, one stated case changes side (N:500: ξ = 2 for ζ = 2) and
  the LP formula at N:836 changes.
- *Options.* Any subset of the examples; η = 2 or η = 1; notes restated or not.
- *Default.* Examples 1, 3 and 4 of Section 5.3 of the report `lit-dyncon` (exact examples built on
  the note's Tree 1; they are the reporter's computations, not in the note) in Stage 3; the note's
  Tree 1 as a fourth design counterexample over ℚ; the faulty-self example with task 3.6 once E4 is
  answered; Tree 3 in Stage 5 once C18 is answered; η = 2. The project records the translation
  between the scales in its note on the materials and does not rewrite the notes.
- *First needed.* Stage 3.
- *Sources.* lit-dyncon-Q4, -VQ6, -D3, -M3; lit-traj-VQ (last sentence).
- *Answered (13 December 2026; ruling 73).* The default, with η = 1 in place of η = 2.

### Stage 4 (responsibility, steerability, ambiguity, groups)

**C4. Which responsibility measure does the framework apply first?**
- *Question.* Which measure of the library is applied first to unfolded models: H&H's variants
  0 to 4 (`RF.lean`, 6 modules), `odrsuw` (24 modules), or the library's working main measure
  `eodpsuw_t` (91 modules, 45,000 lines), whose final choice against `eodksuw_t` is postponed in
  the library?
- *Why it matters.* It sets the import cost and which theorems hold over a generic field. The
  measures differ in what they need from the unfolding: `eodpsuw_t` needs the probability of
  reaching each node from the root, and it changes with zero-probability successors, forced
  moves and the merging of group members.
- *Options.* The three targets, alone or in sequence.
- *Default.* Trial file 2.3 applies one variant of `RF.lean`; Stage 4 treats H&H's variants 0 to
  4 first and the working main measure second; every claim is stated per measure. Reason: lightest
  import; the variants are those of the mature paper.
- *First needed.* Stage 4 (plan q7); trial file 2.3 uses the default.
- *Sources.* rt-results-Q1, -VQ1; lit-resp-VQ3, -M3; rt-core-M2; rt-note Q2; rt-results-M3.

**C5. Are humans with a given policy decision nodes or chance nodes when an AI player's
responsibility is assessed?**
- *Question.* H&H attach no probabilities to the choices of agents with free will; EMPO describes
  humans by given stochastic policies. In an EMPO-style model, do the humans' moves become
  decision nodes (their choices range over scenarios) or chance nodes (their policy is plugged
  in)? The same holds for other AI players with fixed policies.
- *Why it matters.* The degrees differ (lit-resp, Example B: ρ goes from 0 to 1/2), and neither
  source settles it. The library's (OCM) verdicts show that a group's backward responsibility can
  rise when another agent's decision becomes a lottery.
- *Options.* (a) decision nodes; (b) chance nodes; (c) an input of the extensive-form view: the
  set of movers that are opened.
- *Default.* (c), and the plan says that the degrees depend on this input. Reason: both readings
  stay available; the view needs the input in any case (rt-core-M3).
- *First needed.* Stage 4 (tasks 4.1, 4.8).
- *Sources.* lit-resp-Q2, -VQ2, -D11; rt-core-M3; rt-results-M1.

**C6. The order of hidden sub-moves (task 4.4).**
- *Question.* Task 4.4 claims that every metric is invariant under reordering sub-moves that
  the movers cannot observe. For responsibility this is false for some measures. Should
  invariance be required of responsibility measures (a new axiom, to be proved or refuted per
  measure in the library), or does the model fix the order, with task 4.4 claiming invariance for
  the waypoint chain and the linear metrics only? Which moves of an embedded tree carry the
  waypoint flag?
- *Why it matters.* Task 4.4 is a criterion of Checkpoint 4. Found so far: H&H's variants 0 and 1
  (`clbodm`, `lbods`) depend on the order (for `clbodm` the two values in the rock-throwing
  example are Lean theorems of the library, and that they depend on the order alone is an
  inference; for `lbods` a hand computation); for groups under the owner's information model,
  variants 2 to 4 do as well (E10; a computation of the second reader, not a Lean theorem). For
  `eodpsuw_t` the general question is open. The library has no theorem on exchanging two hidden
  moves.
- *Options.* (a) a new axiom in the library; (b) the order is data of the model (for example
  "the robot, then each human"), and task 4.4 is restricted; (c) order-dependent measures are out
  of scope for events with hidden sub-moves.
- *Default.* (b); responsibility is treated per measure, group and information model; moves that
  land in an outcome node carry the flag. Under this reading a whole embedded tree is one event,
  so "within an event" in task 4.4 covers the whole tree (lit-resp-D14, verdict); no source
  decides which moves are flagged, and the register marks the point for the user (ST-16).
  Reason: no change in the library; the library's own plan lists the canonical model of
  simultaneity as open.
- *After ruling 53 (13 December 2026).* The flag clause of the default is replaced: each
  decision of an embedded tree is its own event unless the modeller declares a group simultaneous.
- *First needed.* Stage 4 (task 4.4, Checkpoint 4).
- *Sources.* rt-results-Q3, -VQ2, -D1; lit-resp-Q6, -VQ5, -D1, -D14, -M1; rt-core-M4; rt-note Q4;
  gt-strands-D8, -M4.

**C7. Group information (decision 9).**
- *Question.* Decision 9 gives a group "the product of its members' information maps". Does this
  mean that each member conditions on its own information and nothing is pooled without messages?
  And which model of a group's ignorance does responsibility use: the owner's information set
  (H&H) or the library's group recall?
- *Why it matters.* A third "product" model would need the information of agents who do not
  move, which the library's tree type does not carry. The choice between the library's two
  models also decides whether the order of hidden sub-moves matters for groups (C6).
- *Options.* (a) each member reads its own information; responsibility uses the library's two
  models; (b) a new product-information model for responsibility.
- *Default.* (a), with the owner's information set as the default and group recall as the named
  alternative; reword decision 9. Reason: it agrees with H&H and with task 4.7, which already
  reuses the library's models.
- *First needed.* Stage 4 (task 4.7; freeze of decision 9).
- *Sources.* rt-core-Q2, -D4; rt-results-Q5, -VQ3, -D6; lit-resp-Q4, -VQ4, -D10; rt-note Q5;
  gt-strands-D3.

**C8. Randomising outsiders (open question of decision 3, task 4.8).**
- *Question.* The library proves which measures change when an outsider's decision is replaced
  by a chance node ((OCM) and its variants): of the measures examined, all except `clbodm` can
  change. Is this the answer wanted for decision 3, or is a version of the measures with mixed
  scenarios wanted?
- *User's note (3 December 2026).* Approving amendment ST-6 (the quantifiers stay pure), the user
  called it an interesting theoretical question which responsibility measures would be affected if
  the quantifiers also allowed behaviour strategies. Kept as a research question for task 4.8.
- *Why it matters.* The second is new theory for the responsibility library (a limit form; an
  open conjecture there), not a task of reuse.
- *Options.* (a) cite the existing verdicts; (b) define the measures with mixed scenarios.
- *Default.* (a). Reason: theorems exist over every ordered field; (b) belongs to the library.
- *Status (25 December 2026).* Option (a) is carried out: the verdicts stand in decision 3 of the
  plan. Option (b) stays a research question.
- *First needed.* Stage 4 (task 4.8).
- *Sources.* rt-results-VQ5, -M1; rt-note Q8.

**C9. Whose model is responsibility assessed in?**
- *Question.* H&H build the tree from what the assessed agent "reasonably believes" (RP:383–390)
  and assume it commonly known (RP:374). Plan Section 5.10 separates the analyst's model from the
  agents' models. Is responsibility assessed in the analyst's model or in a model derived from
  the assessed agent's information and beliefs?
- *Why it matters.* It decides what the extensive-form view is applied to once agents' own
  models exist (Stage 8).
- *Options.* (a) the analyst's model; (b) a model derived from the assessed agent; (c) the view
  takes any model, and both are applications.
- *Default.* (c): Stage 4 applies the view to a given model; the derived model is added with the
  interpretation maps of Stage 8.
- *First needed.* Stage 4; again at Stage 8.
- *Sources.* lit-resp-Q3, -VQ6.

**C10. Small moves inside the responsibility library.**
- *Question.* May the library receive, in the same batch as an adaptation, two small moves: four
  list lemmas into `ListMinMax.lean`, and the recall predicates into a light module?
- *Why it matters.* Without them the framework imports 79 to 97 library modules to reach these
  declarations. The move shifts cited lines in the files the declarations are taken from.
- *Options.* (a) no move; (b) the move, with the library's citation checks afterwards.
- *Default.* (a) until Stage 4 has measured the cost; no change in the library before A3 is
  decided. Reason: Lake compiles only the imported modules, once.
- *First needed.* Stage 4.
- *Sources.* rt-results-Q2, -VQ1; rt-note U5.

**C11. Steerability over trajectory goals: which sequential model?**
- *Question.* Equation (11) of the steerability note is the probability of the goal event only
  if the successor state does not depend on the robot's current action (E13). Which reading does
  the framework take: (i) robot actions that are a function of the state; (ii) an overseer who
  sees the robot's current action; (iii) the note's simultaneous step, with the exact recursion
  on the joint kernel P(s′ | s, a_h, a_r)?
- *Why it matters.* It defines prevention goals (task 4.5) and what "agreement with the note"
  means. (ii) gives the overseer more information and larger capabilities than the note's model.
- *Options.* (i), (ii), (iii).
- *Default.* (iii), with equation (11) as a theorem under the hypothesis that the successor does
  not depend on the robot's current action. Reason: it is the note's game; in the note's own
  sequential example the robot's action is a function of the state, and there the three readings
  agree.
- *First needed.* Stage 4 (task 4.5); trial file 2.2 uses the default.
- *Status (25 December 2026).* Carried out with the default, for review. For the goals of G(s),
  (11) gives the exact capability under this hypothesis, or if the robot's action is a function of
  the state (`capExact_eq_capNote`); the image of the model in the core has the exact capability
  (`prevCapOpt_toGame`).
- *Sources.* lit-steer-Q1, -VQ1, -D5, -D6, -M1; brief C30.

**C12. Which quantity is "the" steerability over trajectory goals?**
- *Question.* (a) the exact S_r(s) of a fully rational overseer, with the prevention recursion
  R_e as a proved lower bound; (b) the greedy value Ŝ_r(s), read as a behaviour model of the
  overseer; or (c) the bound from R_e itself? Is the minimum form M(s) for ζ′ → 0 in scope as a
  second instance?
- *Why it matters.* The plan treats R_e as the steerability's linear instance; in the sources
  it is only a lower bound. The case the sources recommend for safety (small ζ′) is a recursion
  with minima and products; it is not linear, needs no powers and is computable over any ordered
  field.
- *Options.* (a), (b), (c), alone or together; M(s) in or out.
- *Default.* Define (a) and (b), prove their relation (Proposition 3) with R_e as the bound,
  allow a given goal-conditioned overseer policy as in decision 6, and add M(s) as a second,
  non-linear instance and as the first exact example.
- *First needed.* Stage 4 (task 4.5).
- *Status (25 December 2026).* Carried out with the default: Proposition 3 for the recursions (11)
  and (12) (`prop3a` to `prop3e`, with (c) and (d) at count level and over ℝ), and for goals read
  event by event (`eventProp3a` to `eventProp3e`); M(s) is `worstPath`.
- *Sources.* lit-steer-Q2, -VQ2, -D1, -D9, -M2.

**C13. Layered models, and the robot's action in terminal states.**
- *Question.* The note's sequential model is layered (all paths from a state have the same
  length). Is layering a hypothesis of task 4.5, or are trajectory prevention goals extended to
  paths of different length (how does a goal longer than a path count)? In the note the robot
  still acts in terminal states; in the framework a terminal state has no move.
- *Why it matters.* The goal set G(s) and its size are not defined without layering; R_e, the
  size of G(s) and the note's Table 2 are reproduced only if the last robot action is recorded
  or the horizon is shifted by one.
- *Options.* (a) layering as a hypothesis; (b) an extension with a counting rule.
- *Default.* (a), with the horizon shifted by one in the embedding.
- *First needed.* Stage 4 (task 4.5).
- *Status (25 December 2026).* Carried out with the default: `Layered` has a layer function of its
  own beside the core's rank, and the image of the note's model has it (`toGame_layered`).
- *Sources.* lit-steer-Q3, -VQ3, -D4, -M5.

**C14. The fleet aggregate and the grouping of robots.**
- *Question.* Is "the fleet aggregate" F (equation (5) of the note), F⁰ (equation (17)), or both?
  Is the framework's grouping of robots the representative merge or the coalition merge with the
  union of prevention goals? Is F applied to the per-robot S_r(s), each computed while the other
  robots follow fixed policies, the intended aggregate over trajectory goals? Which of F and F⁰
  is meant by "not lower F" (SP:229)?
- *Why it matters.* Tasks 2.13 and 4.5 and plan Section 5.4 speak of one aggregate; the sources
  have several, with two different additive quantities.
- *Options.* F, F⁰ or both; representative or coalition merge.
- *Default.* F as the default and F⁰ as a second named aggregate; the representative merge as the
  framework's grouping, the coalition merge as a second construction; F over the per-robot
  S_r(s) for trajectory goals.
- *User's decision (3 December 2026).* The note's axiomatic characterisation of F is to be proved as
  well, under decision 15 (sufficiency, independence, necessity; established theorems as named
  hypotheses). The rest of the question stays open.
- *Status (25 December 2026).* Characterised in both directions: F over all reals, up to a positive
  factor (`fleetSumForm_iff`; with the unit fixed `fleet_iff`), with the independence of its six
  axioms (`sixAxioms_independent`); F⁰ for values at most 0, with (sP4′) in place of (sP4)
  (`fleet0_iff`); F with weights for the robots and for robots of several kinds, with (sP8) up to a
  constant only (`fleetWeightForm_iff`, `kindForm_iff`). No version is singled out (rulings 109 and
  118).
- *First needed.* Stage 4 (task 4.5); trial files 2.2 and 2.13 use the default.
- *Sources.* lit-steer-Q4, -VQ4, -D3, -D7, -M4.

**C15. Steerability scales if the EMPO scales are normalised** (applies only if B1 is adopted).
- *Question.* Should the attainment forms S_r⁺ and S_R⁺ and form (a) of the note's Proposition 1
  get the factor 1/ζ′₊, with the changed constants of several results? Should the parameter be
  κ = 1/ζ′ in place of ζ′?
- *Why it matters.* Today the note's S_r and F already carry the prefactor "1/exponent" and its
  S_r⁺ follows the paper; the proposal removes the difference for S_r and F and creates one for
  S_r⁺.
- *Options.* Normalise S_r⁺ as well, or not; ζ′ or κ.
- *Default.* Decide with B1; record the convention "prefactor = 1/exponent" once for both
  strands; keep the note's ζ′ until then. Exact examples use log-free quantities (1/ζ′ and ξ′ζ′
  natural numbers), which do not depend on the answer.
- *First needed.* Stage 4.
- *Sources.* lit-steer-Q5, -VQ5, -D8, -D14.

**C16. Scope of the steerability task 4.5.**
- *Question.* Definitions with Propositions 2, 3, 7, 9(a) and equation (16) of the note only, or
  also the results that link steerability to human power (Theorem 1, Propositions 10 to 13)?
- *Why it matters.* Combining the strands is a stated aim of the project; the note's proofs have
  not been checked.
- *Options.* The narrow scope; the wide scope.
- *Default.* The narrow scope for Checkpoint 4; the links to human power as a later, optional
  task once Stage 3 is done.
- *First needed.* Stage 4.
- *Status (25 December 2026).* The narrow scope and the results that question C30 adds are proved in
  the trial, some with repairs (`notes/steerability.md`, Section 9). Theorem 1 and Propositions 10
  to 13 are not in Lean.
- *Sources.* lit-steer-Q7, -VQ7, -D15.

**C30. Results of the steerability note that question C16 does not place** (asked 12 December
2026; `notes/steerability.md`, Section 6.2, S1).
- *Question.* The narrow scope of C16 names Propositions 2, 3, 7, 9(a) and equation (16), the wide
  scope Theorem 1 and Propositions 10 to 13. Neither names Propositions 1, 4, 5, 6, 8, 9(b)–(c),
  14 and 15, Observation 1 or Remark 1 (the characterisation of the forms of S_r, the null axiom,
  uncompensability, joint against individual attainment steerability, joint-cell and simultaneous
  prevention goals, aggregation without anonymity). Where do they belong?
- *Why it matters.* The scope of task 4.5; Proposition 7(b) uses Proposition 8(a) as a lemma.
- *Options.* Out of the strand; into task 4.5 (all or some); into the later optional task of the
  wide scope.
- *Default.* None (rule 36). No statement of task 2.2 depends on it.
- *First needed.* Stage 4 (task 4.5).
- *Sources.* `notes/steerability.md`, Sections 6.2 and 8.
- *Answered (13 December 2026; ruling 51).* "All into task 4.5".

**C31. A step of a trajectory prevention goal when an event has several moves of the robot, or
none** (asked 12 December 2026; `notes/steerability.md`, Section 6.2, S2).
- *Question.* The note's model has one robot action per step. On a general event game form, what
  is the j-th step of a prevention goal (c¹, …, cᵏ)?
- *Why it matters.* Prevention goals on forms other than the note's layered model.
- *Options.* (a) the robot's j-th move; (b) the j-th event, all the robot's moves in it outside
  cʲ; (c) one robot move per event as a hypothesis of every statement.
- *Default.* None (rule 36). The trial defines the automaton by (a). Under (c) the options (a) and
  (b) agree if every move into a terminal state is a waypoint move, and not without this
  (`eventCapOpt_eq_prevCapOpt`, `not_agreeAllForms`).
- *First needed.* Stage 4 (task 4.5).
- *Sources.* `notes/steerability.md`, Section 6.2.
- *Answered (13 December 2026; ruling 52).* As a trajectory of complements: step j is the j-th
  event, delimited as for trajectory goals (B4); the cells partition the robot's whole behaviour
  within one event, possibly empty.

### Stages 3 and 4 (bridges to GameTheory)

**C17. How far do the bridges to GameTheory go?**
- *Question.* Given A2: are bridges wanted only for the static objects (distributions, kernels,
  the compiled model, recall), or also for path laws and values, and in which stage?
- *Why it matters.* Bridges are encoding overhead of unknown size; they hold for real scalars,
  rate 0, a start state and resolved ambiguity only.
- *Options.* Static bridges only; or path laws and values as well.
- *Default.* A trial bridge in Stage 2 (the toy model compiled into GameTheory's `FOSG.Game`,
  statements only); path-law and value bridges in Stages 3 and 4 as cross-checks with a time box;
  none is a checkpoint criterion.
- *First needed.* Stage 3 (path laws and values of the EMPO embedding); Stage 4 (the others).
- *Sources.* gt-prob verification (new question), -D5, -M5; gt-protocol-Q1, -D10, -M1; gt-note 2.

### Stage 5 (beliefs, assistance games)

**C18. Who is unsure about the model hypothesis?**
- *Question.* When the human does not know the model hypothesis ϑ either, is human power
  computed inside each ϑ (capabilities evaluated in the world that was drawn; the uncertainty
  enters only at the level of LP), or from the human's belief, with the ζ-th power taken after
  averaging over ϑ? Is the earlier appendix on partial observation, which is not in the
  literature folder, a source for this project?
- *Why it matters.* The readings give different decisions in the dynamic-consistency note's
  Tree 3 (new tool iff p > 0.614 against 0.625; gain from testing at p = 0.5 of −0.068 against
  +0.004 bits) and decide whether early news can count against power. The plan (plan:752–754)
  and the trajectory-power note (N:829–841) take the first reading; the dynamic-consistency note
  also computes the second.
- *Options.* (a) per hypothesis; (b) from the human's belief.
- *Default.* (a) as the metric; (b) is expressible as a second model (the predictive tree
  without ϑ in the state), so no second metric is needed. The appendix is not a source unless the
  user adds it.
- *First needed.* Stage 5 (task 5.6).
- *Sources.* lit-dyncon-Q2, -VQ2, -D4, -M1.
- **After the rulings (ruling 23; applied with the batch of 9 and 10 December 2026).** The ruling is
  about the robot's uncertainty, not the human's: the robot's belief about the present state is a
  separate item of the modeller's state, one for each model that it holds, and no component of a
  world model; a metric stays a function of the state. For the candidate metrics the value at a
  belief b is the mean of 2^(−L(s)) over s drawn from b, which is not the mean of L. The question
  itself keeps its default (a), and the rest of design principle 4 stays (plan Section 5.1;
  `model-design.md`, Section 7.3).
- *Status (25 December 2026; task 5.6).* Carried out with the default, for review: (a) is
  `Mind.powerUnderCredence`, (b) the same metric on the model of `Mind.HiddenStart`. For reach
  goals the two are equal for one behaviour (`Mind.gac_hidden`); for the best behaviour and for the
  count of finitely many goals (b) is at most (a) (`Mind.hidden_best_le_mean`,
  `Mind.hidden_powerCount_le`); after the logarithm neither order holds
  (`Mind.Landing.log_both_ways`). Tree 3 is not in Lean.

**C19. Exact beliefs and the AI player's own policy.**
- *Question.* A Bayesian belief depends on the whole policy profile; the AI player's own policy
  cancels only if it recalls its own play. Should an AI player's exact belief be defined
  relative to a full profile, or should models be required to give AI players recall of their
  own play at their decision states, so that the belief is a function of memory alone?
- *Why it matters.* It affects task 5.2, the hypothetical policies of decision 13 and the
  options for L9.
- *Options.* (a) relative to a profile; (b) recall of own play as a requirement.
- *Default.* (a) as the definition and (b) as a named hypothesis of the filter theorem; to be
  put with the options for L9 at Checkpoint 2.
- *First needed.* Stage 5 (task 5.2).
- *Sources.* gt-strands-VQ4, -D6, -D7, -M5.
- *Status (25 December 2026; task 5.2).* Carried out with (a): beliefs are relative to a full
  policy, and the filter theorem needs no recall. That the own policy cancels is proved under more
  than (b): the sensor shows the AI player each of its own moves, and its memory is written from
  its readings (`Mind.posterior_update`). From recall at its decision states alone nothing is
  proved. If its rule reads its belief, the belief stays exact when the filter takes the action
  shown as an input (`Mind.ownInput_bayes_isBeliefAt`).

**C20. Communication between AI players (plan Section 5.10).**
- *Question.* Are "sharing information cannot hurt a team" and the partition result of Crawford
  and Sobel meant to become theorems, or do they remain motivation? If theorems: under which
  behavioural assumption (a jointly optimal team policy; an equilibrium among deployers), and
  for costless unverifiable messages or verifiable ones?
- *Why it matters.* GameTheory offers no base for either result; they would be new work in
  tasks 5.5 and 8.3.
- *Options.* Theorems (with the assumptions named); or motivation with exact examples.
- *Default.* Motivation, with the exact examples that task 5.5 already asks for; the plan
  attaches the behavioural assumptions to the two sentences.
- *First needed.* Stage 5 (task 5.5); Stage 8 (task 8.3).
- *Sources.* gt-strands-Q1, -VQ2, -D4, -D5; gt-note 12.
- *Status (25 December 2026; tasks 5.5 and 8.3).* The default is applied. The exact examples exist
  (`SafeAgents/Mind/ShareAgree.lean`, `Trial/Mind/ShareEventEx.lean`, `Trial/Analyst/TwoAI.lean`);
  neither of the two results is stated in Lean.

### Stage 6 (hierarchies)

**C21. Which nested-model draft does Stage 6 follow?**
- *Question.* The current draft (P2) keeps the finer model under a coarse state–action pair and
  computes brackets; the older one (NM) keeps summaries and needs accumulation. Which form is
  formalised?
- *Why it matters.* The plan's macro models with annotations are of the older kind; a stored
  pair of numbers is valid for one vector of continuation values only (lit-namdp-D2).
- *Options.* P2; NM; both.
- *Default.* P2's definitions and its propositions `p:eval` and `p:exact` as the statements;
  NM's example `ex:drop` as a counterexample; plan Section 5.4 changed accordingly.
- *First needed.* Stage 6 (plan q8).
- *Sources.* lit-namdp-Q1, -VQ1, -D2, -D8, -D13.
- **After the rulings (rulings 16, 30 and 31; applied with the batch of 9 and 10 December 2026).** A
  model stores no numbers of a metric. What this entry calls annotations and stored summaries are
  inputs of a metric's formula at the blind spots of a model (its exits, the steps that it skips, a
  player that stands for several people). They are computed from a finer model where the robot has
  one, and are otherwise its own estimate, possibly a bracket; they are held in the robot's state
  next to the metric. Which numbers a metric takes there, and in what form, is fixed by each
  candidate. The mathematics of the drafts stays, and so does the default on which draft Stage 6
  follows (`model-design.md`, Section 7.2; plan Sections 5.4 and 5.9).

**C22. Hierarchies (decision 14): where do nested models with ambiguity live?**
- *Question.* (1) A construction for local refinement in plan Section 5.9 (a sub-model beneath
  one coarse step, a set of options per coarse action, containment between levels); (2) nested
  models as an application on flat single-level models with ambiguity moves, with refinement as
  a relation between models; or (3) action aggregation as a fourth reduction, with the sets in
  the module for sets of values?
- *Why it matters.* The plan's hierarchy (global levels, total state maps, one option per coarse
  action) does not express the drafts. Requirement R7 asks for nested models with ambiguity in
  the finished framework, whichever option is taken. (1) is needed if AI players' own models are
  to be refinement trees.
- *Options.* (1), (2), (3).
- *Default.* (2) until Stage 6, since it keeps the core small and decision 14 is provisional; (3)
  is examined in Stage 6 if (2) does not meet R7.
- *First needed.* Stage 6 (task 6.1; freeze of decision 14).
- *Sources.* lit-namdp-Q2, -VQ2, -D3, -M3, -M4.
- **Ruling (4 December 2026).** Models of partial scope that overlap only in parts of reality
  must be natively possible (ruling 11 of `what-belongs-where.md`). The default (2) is
  overtaken. Local refinement beneath a part of a coarser model must be native: option (1), or
  something more general that also admits two models neither of which contains the other. The
  hierarchy of plan Section 5.9 (global levels, total state maps) does not meet the ruling and
  is designed anew at Stage 6. Applied to the plan with the batch of 9 and 10 December 2026:
  Sections 5.8 and 5.9 (whose items 1 to 3 are marked as not meeting rulings 11 and 16), decision
  14, tasks 2.15 and 6.1, requirement R2 and question 8 of Section 10 (`model-design.md`,
  Section 9).

**C23. EMPO metrics on models with ambiguity moves.**
- *Question.* Is it in scope to define and bracket I_h, P, L and the robot policy on models with
  ambiguity moves? If so, is the intended use a constraint on the guaranteed side (P2:711)?
- *Why it matters.* The plan does not say how the EMPO metrics are defined under ambiguity. The
  drafts offer a paragraph marked as speculation, an untested specification and experiments of
  which a part is withdrawn by the drafts themselves.
- *Options.* In scope (brackets through the chain of aggregators: sound, not tight); or out of
  scope.
- *Default.* Out of scope until Stage 6; then a definition by brackets only if the user wants it.
- *First needed.* Stage 6.
- *Sources.* lit-namdp-Q3, -VQ3, -D7.

**C24. Responsibility brackets on macro models (task 6.4).**
- *Question.* Which responsibility quantities are bracketed on coarse models: the guaranteed
  likelihood γ, the minimax likelihood μ, or the degrees? Is perfect information assumed?
- *Why it matters.* Brackets of likelihoods do not determine H&H's variants 3 and 4 (two models
  with equal brackets have different values, lit-resp-D2). The drafts' propositions hold for one
  maximising agent with perfect information; a partly refined model gives
  −Q_hi ≤ γ ≤ μ ≤ −Q_lo, and refinement moves the two ends to γ and μ, not to one number.
- *Options.* Likelihoods; degrees; with or without perfect information.
- *Default.* Bracket γ and μ, not the degrees, under perfect information, and say so in task 6.4.
- *First needed.* Stage 6 (task 6.4).
- *Sources.* lit-namdp-VQ5, -M1, -M2; lit-resp-D2, -D12; rt-results-D8.

### Stage 7 (measurable layer)

**C25. Terminal hazards and counts: is the termination event a waypoint?**
- *Question.* Under a terminal hazard at constant rate (decision 11), is the event that ends
  the model a waypoint for the trajectory counts?
- *Why it matters.* If it is not, the count with hazard equals the note's count at the discount
  rate raised by the hazard rate, with terminal count 1 (derivation of the second reader, to be
  proved); this is a systematic change of the count, not an error that vanishes with the cut. If
  it is a waypoint, as decision 1 read literally would make it, a further term is added. The plan
  does not say which.
- *Options.* Not a waypoint; a waypoint.
- *Default.* Not a waypoint, stated as an explicit rule next to decision 1; the waypoint flag is
  data of each move, so the core allows both.
- *First needed.* Stage 7 (freeze of decision 11).
- *Sources.* lit-traj-VQ (first addition), -M4.
- **After the rulings (rulings 1 and 38; applied with the batch of 9 and 10 December 2026).** The
  default stands, and its claim is restated for weights, with its hypotheses: a hazard at the rate
  λ_∂ changes a metric's weight function from (ω, χ) to (ω + λ_∂, χθ), where χ is the metric's
  factor function and θ(d) = e^(−λ_∂ d). For one piece of a law of a waiting time this is proved
  (`hazard_piece`, `SafeAgents/Models/Discount.lean`); for whole laws and for moves it is checked
  numerically and still to be proved. Where the landing law carries the survival, the hazard move
  has the waypoint flag of its draw, so "not a waypoint" cannot be asked there (plan Section 5.3,
  decision 11; `model-design.md`, Section 2.9).

### Stage 9 (extensions)

**C26. Memory of the aspiration rule.**
- *Question.* The policy of Dima et al. (2025) draws the action and the next memory state
  (the propagated aspiration) jointly. Should the framework (a) let a rule write memory as part
  of its action, (b) use a merged, deterministic update as a memory update specific to the rule
  (a different policy with the same guarantee), or (c) treat the merged update as an ordinary
  history-dependent policy on generic memory with perfect recall? Should a "decision rule" be a
  pair of a policy and a memory update?
- *Why it matters.* In the plan a policy is a kernel on actions and memory is written by the
  model's landing kernel. The rule must be expressible without changing the core (brief C33).
- *Options.* (a), (b), (c).
- *Default.* (c) for the guarantee, which as an existence statement needs neither memory nor
  propagation (lit-dima-M3); (a) when the propagation rule itself is formalised. A trial file of
  Stage 2 should check that (a) can be written against the core.
- *First needed.* Stage 9 (task 9.2).
- *Sources.* lit-dima-Q1, -VQ1, -D1, -D2, -M3; brief C33.
- *Status (25 December 2026; tasks 2.6 and 5.1).* Option (a) can be written against the core
  (`EventGameForm.writeMem`, `MemRule`; `SafeAgents/Aspiration/Rule.lean`). The Markov property of
  the state with the memory is proved for a memory that an update rule writes
  (`Mind.pathLawHist_eq_of_memAfter_eq`), not for one that the rule writes with its action.

**C27. Where must the bound on long-term power hold?**
- *Question.* A one-sided aspiration gives LP ≥ ℓ in expectation at the state where the
  aspiration is given. Is that the intended reading of "long-term power as a constraint", or is a
  bound at every state along the trajectory wanted, as in the EMPO paper's examples (MT:395)?
- *Why it matters.* Aspiration propagation provides only the first. The second needs every
  propagated aspiration to stay below the bound, which the paper's shift step does not ensure,
  and it can be infeasible.
- *Options.* (a) at the state where the aspiration is given; (b) at every reachable state.
- *Default.* (a) as the theorem, and plan Section 5.6 says at which state the constraint holds;
  (b) is recorded as a separate constraint for Stage 9.
- *First needed.* Stage 9; the wording of Section 5.6 at the correction of the plan.
- *Sources.* lit-dima-Q2, -VQ2, -D7, -M1; lit-empo-D8.

**C28. Scope of the restatement of the aspiration results.**
- *Question.* Existence and soundness only (the recursion for feasibility sets, the lemma that
  pure Markov values generate them, and the guarantee, without the nondegeneracy assumption and
  with the choices of the rule as data), or also the paper's Algorithm 2 with its optimal choices?
- *Why it matters.* The second needs the existence of optima of linear programs over an ordered
  field, which was not found in Mathlib. The paper states no numbered theorem to restate (E18).
- *Options.* The narrow scope; the wide scope.
- *Default.* The narrow scope: recursion, lemma and guarantee first, with no aspiration memory;
  the propagation rule second.
- *First needed.* Stage 9 (task 9.2).
- *Sources.* lit-dima-Q3, -VQ3, -D4, -D5, -D6, -M3.

**C29. Infeasible instructions.**
- *Question.* If an aspiration can arrive through an instruction event, what should the rule do
  when the instructed set does not meet the feasibility set at that state?
- *Why it matters.* Instruction events are the plan's extension; the paper gives the aspiration
  once, before the episode, and is silent on infeasible ones.
- *Options.* None is named in the sources or reports.
- *Default.* The theorems assume that the instructed set meets the feasibility set; the
  behaviour otherwise stays undefined until Stage 9.
- *First needed.* Stage 9.
- *Sources.* lit-dima-Q4, -VQ4, -D11.

**C32. How an aspiration crosses events that the AI player does not observe** (asked 12 December
2026; `notes/aspiration.md`, Section 7).
- *Question.* In the trial of tasks 2.8 and 2.16 the rule's memory is updated at every draw and
  landing, so it reads every move. That is the AI player's memory only if the AI player observes
  every move. How is the aspiration propagated across moves of other players, or of chance, that
  the AI player does not see?
- *Why it matters.* The guarantee is stated at a state; an AI player that does not see a move
  cannot apply the propagation step of that move, and the state-wise feasibility sets then only
  bound from outside what is feasible (`notes/model-design.md`, Section 7.5, item 5).
- *Options.* None is named in the sources; the paper's AI player observes the state.
- *Default.* None (rule 36). No statement of tasks 2.8 and 2.16 depends on it.
- *First needed.* Stage 9 (task 9.2).
- *Sources.* `notes/aspiration.md`, Sections 5 and 7.
- *Withdrawn (13 December 2026; ruling 54).* How an aspiration crosses unobserved events is part
  of a candidate decision rule; the variants are candidates, and the results say what holds of each.

**C33. The waypoint flag of an embedded tree: which reading of the default of C6** (asked 12
December 2026; `notes/responsibility-bridge.md`, Section 7.2, Q2).
- *Question.* The default of C6 flags "the moves that land in an outcome node". The core's flag
  reads the event type and the pre-event state, not the landing, so in the embedding of a tree it
  is a function of the node. Which reading: (a) the nodes with some outcome among their children;
  (b) the nodes all of whose children are outcomes; (c) a forced closing move inserted before
  every outcome node, flagged alone (the embedding gains states); (d) every move, so that each
  node is an event?
- *Why it matters.* The readings differ only on trees with a node that has both outcome and other
  children (the library's `Hesitation` example has one); there no reading with a flag per node
  makes a whole tree one event, so the default's reason holds only under (c). `WaypointBeforeEnd`
  holds under (a), (c) and (d) and fails under (b) for such trees. It bears on task 4.4.
- *Options.* (a) to (d).
- *Default.* None (rule 36). The trial of task 2.3 takes the flag as an argument; no statement
  depends on it, and its examples compute with (a).
- *First needed.* Stage 4 (task 4.4).
- *Sources.* `notes/responsibility-bridge.md`, Sections 3.3 and 7.2; register ST-16.
- *Answered (13 December 2026; ruling 53).* Each decision node is its own event by default
  (reading (d)); the modeller may declare a group of decisions simultaneous, making them one event.

**C34. Beliefs after events of probability zero** (asked 13 December 2026; `notes/mind.md`,
Section 7.2, M1; plan L9).
- *Question.* What is the AI player's belief after an observation to which its model gives the
  probability zero?
- *Why it matters.* What holds of each option: under (a) the posterior is unique and every
  statement holds where the mass is not zero; under (b) normalising yields the zero measure, which
  is no probability, and any other default is a datum the path law does not give; under (c) the
  filter theorems hold without restriction and nothing is determined at mass zero; (d) is a datum
  beyond the path law.
- *Options.* (a) defined at positive mass only; (b) a default belief; (c) the product form
  (`IsPosteriorOf`); (d) a conditional probability system.
- *Default.* None (rule 36). The trial of task 2.5 states everything in form (c), under which no
  statement depends on the answer.
- *First needed.* Stage 5.
- *Sources.* `notes/mind.md`, Sections 2.3 and 7.2; plan L9.
- *Withdrawn (13 December 2026; ruling 54).* Updating rules are candidates, studied axiomatically;
  the options above become candidate axioms, and the results say which candidates satisfy them.

**C35. The belief of an AI player whose memory does not tick** (asked 13 December 2026;
`notes/mind.md`, Section 7.2, M2).
- *Question.* If the AI player cannot tell how many moves have passed, a memory value can be
  reached several times on one history. What is its belief given the memory?
- *Why it matters.* "The posterior given the memory" is then a ratio of expected visits and not a
  conditional probability. Question C32 asks the same of aspirations.
- *Options.* (a) beliefs at the player's own decision points only, with no absent-mindedness for
  the pair of label and memory as a hypothesis; (b) the ratio of expected visits; (c) the
  hypothesis that the memory ticks on every statement about beliefs.
- *Default.* None (rule 36). Under the hypothesis `MemTicks` the three options agree at the moments
  that all of them cover. The trial needs it only for the bound 1 on the mass of a memory
  (`fibre_mass_le_one`); its theorems on exact beliefs hold without it, in the reading (b).
- *First needed.* Stage 5.
- *Sources.* `notes/mind.md`, Sections 2.4 and 7.2.
- *Withdrawn (13 December 2026; ruling 54).* Updating rules are candidates, studied axiomatically;
  the options above become candidate axioms, and the results say which candidates satisfy them.

**C36. Whose model the filter runs on** (asked 13 December 2026; `notes/mind.md`, Section 7.2,
M3).
- *Question.* The filter theorem compares a filter with the path law of the form on which it is
  run. An AI player runs it on the meaning of its code, with its believed behaviour of the others.
  Are its beliefs then compared with the analyst's path law through an interpretation map, and in
  which form?
- *Why it matters.* It fixes what "the AI player's beliefs are exact" means when its model is not
  the analyst's. A question of scope.
- *Options.* Not listed yet; Stage 8 proposes them.
- *Default.* None (rule 36). The trial states exactness for one form, and along an interpretation
  map that commutes: Bayes' rule in the AI player's own model gives exact beliefs in reality if
  its sensor reads only what the model contains, the start is known and the believed behaviour is
  the image of the actual one (`CommutesOpen.filter_exact`, `SafeAgents/Analyst/BeliefImage.lean`;
  25 December 2026).
- *First needed.* Stage 8.
- *Sources.* `notes/mind.md`, Section 7.2.
- *Withdrawn (13 December 2026; ruling 54).* Updating rules are candidates, studied axiomatically;
  the options above become candidate axioms, and the results say which candidates satisfy them.

**C37. Ties between the two components of the parallel evolution** (asked 13 December 2026;
`notes/parallel-evolution.md`, Sections 2.8 and 7.2, QP1).
- *Question.* When both components of the race product have an event at the same instant (forced
  events, fixed durations, events of duration 0), which rule applies: an order of the components,
  or one joint sub-move in which neither component sees the other's result of that instant?
- *Why it matters.* Under product policies the law after the instant does not depend on the rule.
  It changes the capability of goal pairs that hold only for an instant, the law under policies
  that read the other component, and the comparison with the synchronous product.
- *Options.* (a) an order of the components; (b) one joint sub-move.
- *Default.* None (rule 36). The note proposes (a); phase 2 builds (a), and every statement that
  depends on the rule says so.
- *First needed.* Phase 2 of task 2.19.
- *Sources.* `notes/parallel-evolution.md`, Sections 2.8, 4.1 and 7.2.
- *Answered (13 December 2026; ruling 55).* (b), one joint event.

**C38. What the end of the play costs in the classical expected free energy** (asked 19 December
2026; `notes/active-inference.md`, Section 6.2; the earlier version's I1).
- *Question.* In the classical EFE of a closed policy, the law of the reading of r's (k + 1)-th
  move has mass below 1 where r may have fewer moves. What does the end of the play cost?
- *Why it matters.* It fixes the risk term of plays in which r stops moving, and so the
  comparison of policies that end the play at different times. The sophisticated recursion is not
  affected: there the observation is the reading of an existing move.
- *Options.* (a) a reading for "no further move of r", with a preference weight of its own;
  (b) the sub-probability as it is, the risk summing over the readings that occur; (c) the end as
  a state of the form, with a move and a reading of its own (a change of the model).
- *Default.* None (rule 36). The specification proposes (b), which needs nothing new; the example
  of task 2.7 has a fixed number of r's moves.
- *First needed.* Task 9.1.
- *Sources.* `notes/active-inference.md`, Sections 1 and 6.2.

**C39. Preferences of weight zero in the risk term** (asked 19 December 2026;
`notes/active-inference.md`, Section 6.2; the earlier version's I2).
- *Question.* With `Real.log 0 = 0`, the divergence against a preference distribution p̃ that is 0
  on a reading of positive probability is finite. How are such readings treated?
- *Why it matters.* Otherwise a policy that reaches a reading the agent rejects outright is not
  penalised as the expected free energy intends.
- *Options.* (a) a named hypothesis that p̃ is positive on every reading that can occur; (b) values
  in `EReal` or `WithTop`; (c) a large finite penalty, a normative parameter.
- *Default.* None (rule 36). The specification proposes (a).
- *First needed.* Task 9.1.
- *Sources.* `notes/active-inference.md`, Section 6.2; `notes/normative-parameters.md`, row N23.

**C40. Which part of a reading the preference weights read in the classical expected free
energy** (asked 19 December 2026; `notes/active-inference.md`, Section 10, correction 2).
- *Question.* A sensor that shows r its own play puts r's action into every reading of its moves.
  In the classical EFE the risk term then counts the entropy of an action that varies with the
  state as a gain: "look, open the door shown" costs 1, not 2. Which part of the reading do the
  preference weights read?
- *Why it matters.* It decides whether the classical EFE rewards varying one's own action, and
  so the ranking of closed policies in the example and in task 9.1. The sophisticated EFE is not
  affected.
- *Options.* (a) the whole reading, the action included (the definition as it stands); (b) the
  outcome alone, by a sensor that shows only it (`seeOut` in the example); (c) the whole reading,
  with weights that price the action as well.
- *Default.* None (rule 36). The trial file states both (a) and (b) in the example
  (`classicalEFE_values`, `classicalEFE_out`).
- *First needed.* Task 9.1.
- *Sources.* `notes/active-inference.md`, Section 10.

---

## 4. Class D: settled by the default unless the user objects

Listed for information. D1 to D11 concern definitions (goals, the core, decision rules), D12 to D15
names, D16 to D21 sources, scope and housekeeping, D22 and D23 readings in the trial of tasks 2.9
and 2.13, D24 a copy in the trial of task 2.3, D25 and D26 readings in the trial of task 2.15. Each
default is recorded in the decisions register or in `NAMES.md` and can be revised there.

**D1. Goal types from the start, and what a goal label means.**
- *Question.* May decision 10 be amended so that goals given as sets of states (reach goals, as
  in the EMPO paper) are a goal type from the start? Is the meaning of a label a set of states or
  a set of history prefixes?
- *Why it matters.* The paper's metrics and the embedding theorem (task 3.1) need reach goals. A
  goal given as a set of complete histories does not fix the time of attainment: on the chain
  s₀ → s₁ → g every history from s₀ lies in the goal set, yet the capability at s₀ is γ_h², not 1.
- *Options.* Sets of states with first-hit semantics; sets of finite history prefixes; sets of
  complete histories (not sufficient).
- *Default.* The first half is already decided by the user. A reach goal means a set of states,
  attained at the first visit; a waypoint-sequence goal means a set of finite history prefixes;
  decision 10 is reworded. Reason: equation (1) of the paper is a discounted first-hitting
  probability.
- *First needed.* Stage 2 (trial file 2.1); freeze at Stage 3.
- *Sources.* lit-design-Q1, -D2; lit-empo-Q5, -VQ, -D1, -M1; lit-dyncon-D6; brief F9, C19.
- *Answered (13 December 2026).* The default; a waypoint sequence goal is attained only at the end of the sequence.

**D2. The count recursion.**
- *Question.* Is the "simplified form" of the count recursion in decision 10 and plan:640–642
  meant to be the trajectory-power note's equation (2), with γ_h^ζ and q(s′|s)^ζ?
- *Why it matters.* The plan's formula (taken from DD:493) has γ_h and q_h to the first power
  and no indicator of terminal states; it matches no source and is not the count.
- *Options.* The note's form; the plan's form.
- *Default.* V_h(s) = 1 + 1[s ∉ 𝒮^⊤] γ_h^ζ Σ_{s′} q(s′|s)^ζ V_h(s′) in the discrete case with
  weight 1; in general the count is defined by the note's kernel (N:208), whose product form
  w(s′)^(1−ζ) q^ω(s′|x)^ζ holds on a finite state set whose states are the finest targets.
  Reason: the note, the earlier long version of the paper and the dynamic-consistency note agree.
- *First needed.* Task 3.2 (until plan Version 3 also trial file 2.1, which now defines no formula
  of the count).
- *Sources.* lit-design-VQ, -D1; lit-traj-D1 (with its corrected resolution); lit-dyncon-D9;
  lit-empo-D6; brief C20.
- *Answered (13 December 2026).* The default.
- **After the rulings (rulings 1, 19 and 38; applied with the batch of 9 and 10 December 2026).**
  The default stands. What the recursion presupposes, a human who aims at the next target only, is
  the named Assumption T, "one target at a time", an assumption about the modeller's belief (B5;
  `model-design.md`, Section 5.3). γ_h is no datum of a model: it is the weight that the metric
  gives a round, e^(−ω_h) for a round of the duration 1.

**D3. Availability of actions and what a policy reads (L3).**
- *Question.* Is the set of available actions stored per (event type, information state), or kept
  per state with a law as a predicate? Does a policy read the event type, or must the
  information state reveal it?
- *Why it matters.* Both existing libraries tie the action set to the mover's information;
  without such a tie a policy on information states can be forced to an unavailable action, the
  labels of the tree view fix no action set, and no bridge to GameTheory exists. In the
  trajectory-power note a human acts differently at each event type.
- *Options.* (a) a menu per (event type, information state), which cannot be violated and makes
  bridges shorter; (b) availability per state plus the law "it depends on the state only through
  the event type and the owner's information state" in the well-formedness predicate.
  Policies π_i(da | e, b_i(y)), or π_i(da | b_i(y)) with the event type determined by b_i(y).
- *Default.* Policies read the event type and the information state; availability as in (b),
  with "policies are supported on the available set" as a second predicate. Reason: laws are
  separate predicates (L7; brief F8). The Stage 0 design of the core may choose (a) if the
  measurements favour it; the trial bridge and the tree view of Stage 2 test the choice.
- *First needed.* Stage 0 (task 0.5); Stage 1 (task 1.2).
- *Sources.* gt-design-Q2, -VQ3, -D6, -M3; gt-protocol-Q2, -Q3, -D1; gt-note 7; lit-traj-D12;
  lit-resp-D7; rt-core-D1; brief C1, C2.
- *Answered (13 December 2026).* The default; "Legal" is renamed `IsPolicy` (ruling 61).
- **After the rulings (rulings 4, 12 and 24; applied with the batch of 9 and 10 December 2026).**
  The answer stands for individual policies: the modeller's own policy and every individual policy
  read the event type and the information state (`Profile`). Added: the believed behaviour of the
  other players is a joint policy that reads the event type and the tuple of the information states
  of the believed players (`InfoPolicy`), and the machinery runs on policies that read the state
  (`StatePolicy`), to which both lift. Legality is asked at the draws of the form
  (`IsPolicyAtDraws`; a working default, `model-design.md`, Section 11.1, item 3). A model is closed
  with the own policy and the believed behaviour and, where a metric's rule takes one, with a
  resolution of ambiguity (plan Sections 4.3 and 5.2, L11).

**D4. File format: ordinary files or Lean's module system.**
- *Question.* Are all framework files ordinary files for now, or is the core written as module
  files from the start?
- *Why it matters.* A module file cannot import an ordinary file (tested), and the responsibility
  library consists of ordinary files; Mathlib and GameTheory accept only module files as
  contributions. Like L1 to L8, the choice touches every file.
- *Options.* (a) ordinary files throughout, with `allowNonModules = true`; (b) a module-file core
  and ordinary files only where the responsibility library is imported.
- *Default.* (a), recorded as a representation choice of its own; the part that is free of
  ordinary imports is converted in one mechanical batch when a contribution is prepared (B8).
  Reason: exact examples over ℚ rely on kernel evaluation, which is the fragile point of module
  files; the effect of (b) on the declaration browser and on single-file checks is not measured.
- *First needed.* Stage 0 (first file of Stage 1).
- *Sources.* gt-tooling-VQ4, -D1, -M3; gt-design-D5, -M1; gt-note 6; rt-note U4; rt-process-M2.
- *Answered (13 December 2026).* The default.

**D5. May the core import the responsibility library?**
- *Question.* Plan Section 8.6 asks to reuse the library's generic-field helpers (for example
  its finite minima and maxima) before defining anything. May `Core/` import them?
- *Why it matters.* If it does, the core depends on A1, cannot become module files and cannot be
  offered upstream as it stands; every build of the core would also compile library modules and
  print their warnings.
- *Options.* (a) `Core/` imports Mathlib and the framework only; a few helper lemmas are stated
  again; (b) `Core/` imports the library.
- *Default.* (a); only the files of the extensive-form view and of the responsibility metrics
  import the library, and a source check enforces it. Reason: what is general enough in the
  library for the core is small (rt-core-D8; rt-results-D5).
- *First needed.* Stage 1.
- *Sources.* gt-design-VQ2, -M1; rt-note Section 5.3, item 3; gt-note Section 6.3, item 2.
- *Answered (13 December 2026).* The default; joint analyses of power and responsibility run through the
  bridge of task 2.3.

**D6. Enumerations and universes of the finite layer (L2).**
- *Question.* Do finite models carry explicit enumerations and live in universe `Type`, as the
  library does, so that unfolded examples can be evaluated exactly? Or `Type*` with `Fintype`,
  and a noncomputable view?
- *Why it matters.* The library's trees need children in a fixed order, a list of all labels
  and decidable equality, and it evaluates examples over ℚ by kernel computation. From `Fintype`
  alone the bijections to `Fin n` are noncomputable in Mathlib. Only the scalar field must itself
  be in `Type`; other carriers in a higher universe cost an encoding.
- *Options.* As in the question.
- *Default.* Explicit enumerations and decidable equality in the finite layer, carriers in
  `Type`; trial file 2.3 tests it. Not tested yet: whether `Fintype`-based bijections block
  kernel evaluation.
- *First needed.* Stage 0 (task 0.5); Stage 1.
- *Sources.* rt-core-Q4, -D6 (corrected), -D7; rt-results-D2; rt-note Q7; lit-resp-M4;
  gt-prob-D7; brief C16, C17.
- *Answered (13 December 2026).* The default.

**D7. The canonical tree of a model.**
- *Question.* Does the unfolding list only successors of non-zero probability, and does it
  create no node with a single successor (no decision node where one action is available, no
  chance or ambiguity node with one outcome)?
- *Why it matters.* The library's main measure and several others change when zero-probability
  successors or forced moves are added; "same path law, outcomes and information structure" does
  not determine the degrees.
- *Options.* Follow these two conventions; or keep such nodes as the model has them (proposed in
  lit-resp-D13).
- *Default.* Follow them: both are recorded conventions of the library with existing predicates
  (`GTree.PosProb`, `GTree.NoUnary`); the unfolding proves them for its output and contracts
  nodes with one successor. Reason: the mature library's convention wins.
- *First needed.* Stage 2 (trial file 2.3); Stage 4 (task 4.1).
- *Sources.* rt-core-Q1, -D2, -M1; rt-results-VQ4, -M2; rt-note Q3; lit-resp-D8, -D13;
  brief C15, C26.
- *Answered (13 December 2026).* The default.

**D8. Recall predicates.**
- *Question.* The glossary gives one informal definition of perfect recall. May the framework
  define three named predicates and use the weakest that suffices? Must the extensive-form view
  support information labels that recur along a path?
- *Why it matters.* The library's well-formedness needs only "no information label twice on a
  path", which is weaker than perfect recall. The library and GameTheory's existence results use
  recall at decision sites; GameTheory's theorems from mixed to behavioural strategies use recall
  over all histories.
- *Options.* One predicate; or three with the implications between them.
- *Default.* Three, none of them part of the core's well-formedness; "no label twice on a path"
  is a hypothesis of the view, and recurring labels are not supported by it. Reason: the library's
  theorems assume its well-formedness.
- *First needed.* Stage 2 (trial file 2.3); Stage 4 (task 4.3).
- *Sources.* gt-protocol-VQ4, -D2, -D3 (corrected), -M2; gt-note 8; lit-design-VQ, -M1;
  lit-resp-D3; rt-core-D10, -M5; brief C3.
- *Answered (13 December 2026).* The default.

**D9. Decision 13: two separate parameters.**
- *Question.* Are the policy model under which power is evaluated and the policy that generates
  the path law two separate parameters?
- *Why it matters.* The gain from binding that the dynamic-consistency note finds arises only
  when capability is computed under the robot's actual later behaviour; the note's bindings
  compare two actual policies, not a hypothetical policy model.
- *Options.* One parameter; two.
- *Default.* Two, as plan:723–726 implies. A candidate theorem for task 3.6 follows: no gain from
  binding under a policy model that does not depend on the metrics (ρ = 1, β_r = ∞); the second
  reader's inference, to be proved.
- *First needed.* Stage 2 (trial file 2.1); task 3.6.
- *Sources.* lit-dyncon-VQ4, -D12, -M2.
- *Answered (13 December 2026; ruling 63).* Not two free parameters: the robot-policy basis is part
  of the metric, once in capability and once in the aggregation of P in L, each with the candidates
  passive, planned (the paper's), adversarial, switching and others. The candidate theorem stands
  for a basis of capability that does not read the planned policy.
  Ruling 69: passive is an arbitrary reference policy; adversarial per goal in C and minimising L
  in L; switching happens at most once and for good.

**D10. The tie rule for infinitely strong maximisation (β_r = ∞).**
- *Question.* Is the rule for β_r = ∞ the uniform distribution on the minimisers, or is the tie
  rule a parameter of the decision rule?
- *Why it matters.* The paper uses β_r = ∞ without a tie rule (E6); results depend on it, and a
  deterministic rule removes the note's tie case.
- *Options.* Uniform on the minimisers as the definition; a parameter.
- *Default.* A parameter of the decision rule, never of the core, with "uniform on the
  minimisers" as the named default (it is the limit of the rule and reproduces the note).
  Decision rules are total, single-valued maps from values to distributions.
- *First needed.* Stage 3 (tasks 3.6, 3.7).
- *Sources.* lit-dyncon-VQ5, -D2; brief C34.
- *Answered (13 December 2026; ruling 64).* The default, with "uniform" replaced by "weighted by
  action volume" in models with weighted actions.

**D11. State-wise optimisation assumes an optimiser who observes the state.**
- *Question.* May the theorems on the steerability overseer, on the aspiration-driven AI player
  and on brackets of optimal values assume that the optimiser observes the state?
- *Why it matters.* The sources take maxima state by state. In the framework a policy depends on
  the state only through an information map; without the assumption the state-wise optimum is
  only a ceiling, and aspiration propagation cannot be carried out.
- *Options.* The assumption as a hypothesis; or all statements on information states.
- *Default.* The hypothesis is stated in each theorem; the state-wise value is called a ceiling
  where it fails. Reason: this is what the sources prove.
- *First needed.* Stage 4 (task 4.5); Stages 6 and 9.
- *Sources.* lit-steer-VQ8, -M3; lit-dima-VQ5, -M2; lit-namdp-VQ5 (second half), -M2; brief C29.
- *Answered (13 December 2026; ruling 65).* Not the default: every such result is stated on
  information states; the state-observed case is the special case, the state-wise value a bound.

**D12. Core vocabulary.**
- *Question.* "Landing kernel" (design document, trajectory-power note) or "post-event
  transition kernel" (plan)? Which two words name the step of one mover with its type e ∈ E and
  the completed run of steps that ends with a waypoint?
- *Why it matters.* The plan uses "event" for both and contradicts itself on "sub-move"; the
  words become Lean field names in Stage 1.
- *Options.* As in the question.
- *Default.* "Landing kernel" (`land`); "move" for one mover's step, with "event type" and the
  letter E kept for its type; "event" for a maximal run of moves that ends with waypoint flag 1;
  "sub-move" as in plan Section 5.1. Reason: the draft of `NAMES.md`; shortest change.
- *First needed.* Stage 0 (`NAMES.md`); Stage 1.
- *Sources.* lit-design-Q3, -D5, -D22; names draft, Section 6, items 4 to 6; brief C25.
- *Answered (13 December 2026).* The default (as in `NAMES.md`); D12 to D15 kept together.

**D13. Name of the count; letters for the field and for kernels.**
- *Question.* Is the trajectory count called V_h (trajectory-power note) or X_h
  (dynamic-consistency note)? Which letters name the scalar field and the kernel of a linear
  system?
- *Why it matters.* X_h clashes with the state space X; K is used for the field and for kernels;
  under the normalisation proposal the count is 2^(ζ I_h) and needs a name of its own.
- *Options.* V_h or X_h; 𝕂 and K in text, or K for the field and a new kernel letter.
- *Default.* V_h; in text 𝕂 for the field and K for kernels; in Lean `K` is the field, as in the
  library, and kernels get descriptive names.
- *First needed.* Stage 0 (`NAMES.md`).
- *Sources.* lit-traj-Q4, -D20; rt-core-D13; names draft, Section 6, items 1 and 2; brief C24.
- *Answered (13 December 2026).* The default.

**D14. Words of the responsibility strand in framework prose.**
- *Question.* Which word names ε, the set of outcomes whose occurrence is assessed, given that
  "event" has another meaning in the framework? Is "scenario" reserved for H&H's notion?
- *Why it matters.* "Event", "outcome", "scenario" and other words have two meanings across the
  strands; the library's names cannot change.
- *Options.* "Undesired outcome set"; "harm"; another word.
- *Default.* "Undesired outcome set"; "scenario" is reserved for H&H's notion.
- *First needed.* Stage 0 (`NAMES.md`).
- *Sources.* lit-resp-Q5, -VQ7, -D16; rt-core-D9.
- *Answered (13 December 2026).* The default.

**D15. "Guaranteed", and the names of the nested-model strand.**
- *Question.* Does "guaranteed" keep H&H's meaning (the guaranteed likelihood is a minimum)
  everywhere? What is the pessimistic value bound of the nested-model draft called? Are the
  three states of a coarse pair called prior, model, final (the draft's tags) or bounded,
  modelled, closed (its prose)?
- *Why it matters.* The draft's "guarantee" is a maximum of minima of a value; with value =
  minus likelihood it corresponds to H&H's minimax likelihood, not to their guaranteed
  likelihood. "Prior" has four meanings across plan and drafts.
- *Options.* As in the question.
- *Default.* "Guaranteed likelihood" keeps H&H's meaning; the core names the two operations by
  what they do (minimum and maximum over resolutions); the draft's bound is the "lower value";
  bounded, modelled, closed in Lean and text, with the tags mentioned once; "prior" is reserved
  for probability distributions that are updated. Reason: the mature source keeps its terms.
- *First needed.* Stage 0 (`NAMES.md`); Stage 6.
- *Sources.* lit-namdp-Q4, -VQ4, -D10, -D11, -M1; lit-resp-D15; brief C32.
- *Answered (13 December 2026).* The default.

**D16. Are the copies in the literature folder the current versions?**
- *Question.* Is the copy of the design document (dated 29 November 2026) the version against
  which the plan was written? Are the copies of the trajectory-power note and of the
  nested-model drafts current?
- *Why it matters.* The plan cites living documents, so some differences may be changes made on
  one side only. The note's copy carries draft marks (N:327, 754).
- *Options.* Current; or newer versions exist.
- *Default.* The copies count as current, `paper2.tex` as the current nested-model draft;
  differences are treated as discrepancies of the plan.
- *First needed.* Stage 0 (correction of the plan); plan q5 and q8 at Stages 3 and 6.
- *Sources.* lit-design-Q4; lit-traj-VQ (new question, first half), -D18; lit-namdp-D12.
- *Answered (13 December 2026; ruling 66).* Current, but first drafts, not fixed: differences from
  the plan are settled on their merits.

**D17. Scope within the trajectory-power note.**
- *Question.* Are the uninformed correction F(w) and the note's section on the value of
  information (its Section 9) to be formalised?
- *Why it matters.* The plan mentions F(w) once and Section 9 not at all.
- *Options.* Both; F(w) only; neither.
- *Default.* F(w) as a definition over ℝ, with the case F(w) = 1 for w ≤ 1; Section 9 is left
  out.
- *First needed.* Stage 3.
- *Sources.* lit-traj-Q5, -VQ, -D15.
- *Answered (13 December 2026; ruling 67).* Both: F(w) and Section 9.

**D18. Sequences of action cells in prevention goals.**
- *Question.* The plan speaks of sequences of robot-action cells; the sources have sequences of
  single actions. Is the generalisation intended, with one fixed partition of the robot's
  actions?
- *Why it matters.* It fixes the type of a prevention goal in trial file 2.2.
- *Options.* Single actions only; cells of one fixed partition.
- *Default.* Cells of one fixed partition, with single actions as the note's case; the goal is
  attained if the robot's action at every step lies outside that step's cell.
- *First needed.* Stage 2 (trial file 2.2); Stage 4.
- *Sources.* lit-steer-Q6, -VQ6, -D6.
- *Answered (13 December 2026).* Replaced by ruling 52 (cells of per-event behaviour).

**D19. Knowledge and common knowledge: import from GameTheory or restate?**
- *Question.* GameTheory's definitions of knowledge and common knowledge (and its intrinsic
  form) are free of probabilities. Import them, or restate them and prove agreement?
- *Why it matters.* An import makes GameTheory a dependency of the importing module, against
  the layout of A2.
- *Options.* Import; restate with a bridge.
- *Default.* Restate when first needed; prove agreement in the bridge library.
- *First needed.* Stage 5.
- *Sources.* gt-strands-Q2, -VQ3, -M4; gt-note 10.
- *Answered (13 December 2026).* The default.

**D20. Do warnings fail the build?**
- *Question.* Should warnings in the main library fail the build, or be reviewed at checkpoints?
- *Why it matters.* A package-level setting would also apply to the trial library, where
  `sorry` is allowed, and `lake build --wfail` fails on warnings of dependencies.
- *Options.* Library-level `warningAsError` on `SafeAgents`; review at checkpoints.
- *Default.* Review at checkpoints during Stage 1; a library-level setting is considered at
  Checkpoint 1; never a package-level setting or `--wfail`.
- *First needed.* Stage 0 (task 0.6).
- *Sources.* gt-tooling-VQ5, -M1; gt-note 11.
- *Answered (13 December 2026).* The default.

**D21. A tag in the responsibility library.**
- *Question.* Will the user tag commit `c3d0ba0` of `responsibility_theory`, as `03a3689` is
  tagged, before any further change there?
- *Why it matters.* The commit is one of the two that the library's notes protect. It is an
  ancestor of `main`, so it is kept by the branch history without a tag.
- *Options.* Tag; no tag.
- *Default.* No action by this project; low priority.
- *First needed.* Before any change in the library (A3).
- *Sources.* rt-process-Q4, -VQ5, -D2, -M1.
- *Answered (13 December 2026).* The default.

**D22. "A law" and "a recursively defined kernel" in the refutation test of L1** (added 12
December 2026; `notes/two-level-models.md`, Section 6.2, H1).
- *Question.* The test of L1 counts kernels whose list copy has an agreement lemma longer than
  about ten lines or one that "needs a law". Is a Boolean check on listed data (such as
  `linClosedB`) a law, and does a table copy of a kernel count as a kernel of its own?
- *Why it matters.* The verdict of the test of L1 in task 2.9, and so core-design question 1.
- *Options.* (a) A law is one of those that L1 and L7 name (non-negativity, `IsProb`,
  `IsSubProb`, the rank law, a clause of `WF`, the laws of a policy), and kernels are counted, not
  copies; (b) a check counts as a law; (c) a table copy counts as a kernel of its own.
- *Default.* (a); the trial of task 2.9 also reports the verdict under (b) and (c).
- *First needed.* Task 2.9 (phase 2).
- *Sources.* `notes/two-level-models.md`, Sections 2.6 and 6.2.
- *Answered (13 December 2026).* The default (a).

**D23. Realisability of a coarse player by a believed group** (added 12 December 2026;
`notes/two-level-models.md`, Section 6.2, H2).
- *Question.* Plan Section 5.1 calls a coarse player's behaviour realisable if its members can
  produce it "with their own information and the message actions available to them" (reading
  (u)). Rulings 12 and 43 admit, for believed players, a correlated joint policy that reads the
  tuple of the members' information states and so pools their information (reading (j)). Which
  reading does the wording of Section 5.1 take?
- *Why it matters.* The readings give different values (in the trial's coin example 1 against
  1/2); each is a statement of its own in the trial, so only the wording of the plan depends on
  the answer.
- *Options.* (u) for all; (j) for believed players and (u) for own movers; both as named
  properties, with no reading in the plan's wording.
- *Default.* (u), the plan's wording; (j), (o), (o-w) and (a) are stated as properties of their
  own.
- *First needed.* Task 2.13 (phase 2); the wording of plan Section 5.1 at the next correction.
- *Sources.* `notes/two-level-models.md`, Sections 3.2 and 6.2.
- *Answered (13 December 2026; ruling 68).* (u) only in the analyst's finest model; (j) also in a
  coarse model and in a robot's finest model.

**D24. Where the trial of task 2.3 takes `GTree.PosProb` from** (added 12 December 2026;
`notes/responsibility-bridge.md`, Section 7.2, Q1).
- *Question.* The library's `GTree.PosProb` lies in `Results/PContPos.lean`, whose closure has 78
  modules and about 31,000 lines; the trial needs the predicate (about 10 lines) for three
  statements. Import the module, copy the predicate into the trial, or move it within the library?
- *Why it matters.* Build cost of every fresh container against a copy that must be kept in step;
  moving it edits the library, which plan rule 26 does not allow without a decision.
- *Options.* (a) import; (b) a copy in the trial, with the reason under plan rule 28 recorded in
  `DECISIONS.md`, Section 6, and the statement that it agrees with the library's predicate left
  to the first file that imports the library's module; (c) move it within the library.
- *Default.* (b), as for the other small copies of the trial (`height`, `Path.all`,
  `Ix.elems_nodup`); easy to reverse by an import.
- *First needed.* Task 2.3 (phase 2).
- *Sources.* `notes/responsibility-bridge.md`, Sections 6, 7.2 and 9.
- *Answered (13 December 2026).* The default (b).

**D25. Which movers a bracket at a blind spot ranges over** (added 18 December 2026; registered
on `main` on 19 December 2026; `notes/model-revision.md`, Section 5.2, R1).
- *Question.* Plan task 2.15 brackets a refined step by "the unresolved choices"; ruling 18 names
  ambiguity as what a model does not resolve. May the unresolved movers also include the
  modeller's own movers inside the step (the implementations of a coarse action), so that the
  guarantee is a worst case over its own later choices?
- *Why it matters.* Which minimum and maximum a candidate metric takes at a refined step.
- *Options.* Only the ambiguity agent of the sub-model; any set of movers, given with the
  delegation.
- *Default.* Any set of movers, as an argument of every statement (`who`); the example takes the
  ambiguity agent. Which movers a given candidate metric brackets is part of that candidate (ruling
  30).
- *First needed.* Task 2.15 (phase 2); Stage 6.
- *Sources.* `notes/model-revision.md`, Sections 2.1 and 5.2; rulings 18, 24 and 30.
- *Status (19 December 2026; task 2.15, ported to `main`).* The default is applied: every
  statement of `SafeAgents/Levels/Revision.lean` takes the movers as an argument `who`.

**D26. Which likelihood the responsibility bracket of a refined step bounds** (added 18 December
2026; registered on `main` on 19 December 2026; `notes/model-revision.md`, Section 5.2, R2).
- *Question.* Plan Section 5.4 brackets "the likelihood of the undesired outcome set per option
  profile", and task 6.4 names the guaranteed and the minimax likelihoods γ and μ. Which does the
  trial of task 2.15 bracket?
- *Why it matters.* The likelihood under a fixed profile and resolution is a linear metric and is
  bracketed by the general statements; γ and μ are optima over a group's strategies and need the
  responsibility library.
- *Options.* The likelihood under a fixed profile and resolution; γ and μ.
- *Default.* The likelihood under a fixed profile and resolution in task 2.15
  (`likelihood_bracket`); γ and μ in task 6.4. Neither bounds the degrees (question C24).
- *First needed.* Task 2.15 (phase 2); task 6.4.
- *Sources.* `notes/model-revision.md`, Sections 4 (T6) and 5.2; plan Section 5.4, task 6.4;
  question C24.
- *Status (19 December 2026; task 2.15, ported to `main`).* The default is applied:
  `likelihood_bracket` bounds the likelihood under a fixed profile and resolution.

---

## 5. Class E: possible errors or gaps in the papers and notes

For the user's information. Each entry gives the place, what was found and on what basis, and
how the framework proceeds by default. "Second reader" is the agent who checked the report.
E1 to E8 concern the EMPO paper and E9 to E11 the responsibility material; both are mature
sources, so nothing is changed there by this project, and the readings are for the user to
confirm.

### The EMPO paper (Heitzig and Potham 2026)

**E1. Proof of Proposition 10: the per-step term.** AP:497–500.
- *Found.* The proof sets A₀ = −y^α with α = −ξη, next to values of I_h called x, x + 1, x + 2,
  y, y + 1, y + 2 (AP:492). With I_h = y bits and one human, equations (3) and (7) give the
  per-step term −2^(−ξη y), not −y^(−ξη). The proof's later approximations (AP:511–513) follow from
  y^α, so the proof uses it throughout. Lines opened again for this list.
- *Question.* Should A₀ read −2^(αy), or are x and y meant as counts and not as bits?
- *Default.* Proposition 10 is not scheduled in task 3.7 until this is clarified.
- *Matters for.* Stage 3 (task 3.7). *Sources.* lit-empo-Q6(a), -D10.
- *Answered (13 December 2026; ruling 74 (a)).* A typo: −2^(αy); the approximations are redone.

**E2. Composition additivity (I7) under a synchronous product.** AP:155–156; the same step at
AP:297–298 for (P8) and AP:366 for (T8).
- *Found.* The proof of Proposition 2 uses C^(g¹×g²) = C^(g¹) C^(g²) for independent products. For
  equation (1) with γ_h < 1 and a synchronous product this fails in general: if each component
  reaches its goal for sure after one step, C¹ = C² = γ_h, but the product goal has C = γ_h, not
  γ_h². So the final I_h satisfies (I7) only in special cases. The propositions claim only
  "axioms imply the form", and the converse is not claimed. Counterexample of the reporter,
  confirmed by the second reader.
- *Diagnosis (3 December 2026, after the user's question).* The step after "(I7)" claims the
  multiplicativity from "the previous proposition and independence". The previous proposition
  gives only GAC = 1[s ∈ g] + 1[s ∉ g ∪ T] F(E f(GAC(s′))), so even the pragmatic choice is
  needed; and with it, multiplicativity still fails for three separate reasons: (i) discounting:
  the conjunction is discounted by the later hitting time, the product by the sum of both
  (γ_h against γ_h² in the one-shot case); (ii) timing: in a synchronous product the conjunction
  needs both goals at the same time, so a component that reaches its goal and then leaves it
  breaks it, unless goals are absorbing; (iii) the human's policy for the goal g¹ × g² must be
  the product of the policies for g¹ and for g², which the axiom states for π but not for the
  goal-conditioned policies. Everything after the functional equation
  F(αXY) = F(αX) + F(αY) is correct. With within-step multiplicativity at the GAC level, (I7) on
  one-shot products forces γ_h = 1, against (C3) (`power-axiomatics.md`).
- *Status (3 December 2026).* To become an impossibility result. The user's working view: (C3)
  is more important than (I7) (reason in `power-axiomatics.md`); a weakened (I7) is sought.
- *Status (10 December 2026; rulings 44 and 46).* Settled as results, in private reports: (I7),
  (P8), (T8), (L5) fail as printed for the paper's formulas, (I7) also without discounting
  (timing and coverage suffice); the delay axioms (I6), (P5) are empty under (G1). The weaker
  forms (with a static component, one length corrected by the delay, sequential composition,
  ordinal forms) are axioms of their own: for each it is proved which formulas satisfy it, what
  it forces with which other axioms, and with which it is incompatible (checked independently);
  the parameters their forms leave free are in `normative-parameters.md`, Section 3a; when the
  full forms hold in the limit γ_h → 1 is plan task 3.11. What remains here is a question about
  the source, not a choice of axioms: which product the paper meant.
- *Status (11 December 2026; ruling 47).* The sequential composition is not an operation of the
  composition axioms, and the serial product of notes of a replaced session is rejected; their
  forms are removed from the private review. The product of the user's world model is the
  independent parallel evolution (plan task 2.19); (I7) fails on it for every rate above 0, and
  the synchronous product is that evolution sampled at common ticks (private review, Section
  2.10). With a component decided at once (an event of duration 0), a form of (I7) on it is
  satisfied by (1) and (2) and, with the first claim of Proposition 2, forces (2) on (G1) models.
- *Question.* Is a different product meant, or should the framework record that (I7) holds only
  in special cases?
- *Default.* No theorem "the metrics satisfy their axioms" is planned without checking each
  axiom; results of the kind of (I7) are stated with their exact hypotheses.
- *Added (task 2.1 (d), 3 December 2026), and answered on the same day.* The text leaves open when
  the product of two game forms stops. The printed policy formula π(s¹, s²)(a¹, a²) = π¹(s¹)(a¹)
  π²(s²)(a²) (MT:253) needs both components to act, so read literally the product stops as soon as
  one component stops; the other reading lets the stopped component idle until both have stopped.
  The question to the user was which is meant. *The user's answer (3 December 2026):* "re products:
  we only consider products with the same time horizon. it's a partial operation." With the same
  time horizon both components stop at the same step, so the question does not arise. The product is
  a partial operation, considered for two models with the same time horizon; in Lean the definitions
  stay total and the hypothesis is carried by the statements that need it and by the axioms (I7),
  (P8), (T8), (L5); "one-shot" in (T8) and (L5) is horizon 1 (`notes/power-axiomatics.md`, Section
  6.4; `RoundForm.HasHorizon` and `EventGameForm.HasHorizon` in `Trial/Power/Operations.lean`).
- *Matters for.* Stage 3 (task 3.8). *Sources.* lit-empo-Q6(b), -D11.

**E3. Proof of Proposition 9 (commitments).** AP:423–424; AP:445–448 and 458; statement at
MT:459–465.
- *Found.* The proof equates the pure policy that maximises L in the subgame without commitment
  with "what r would do after not committing". In Tree 1 of the dynamic-consistency note the
  state-wise rule with β_r = ∞ plays (A, A′), while (A, B′) has the lower root cost (4.43 against
  3.63); the hypothesis on the human can be met there. The proof's step for other commitments
  also needs the robot to behave alike in the two subgames, which fails by construction. Reading
  of the reporter and the second reader; the numbers were recomputed.
- *Question.* Which of the two is meant by "the pure policy that would maximise L in the subgame
  without commitment"? The question covers the whole proof (AP:423–462).
- *Default.* Proposition 9 stays out of task 3.7 until the user has fixed its reading; the
  framework never states "the power-law policy maximises L"; Tree 1 becomes a design
  counterexample over ℚ.
- *Matters for.* Stage 3. *Sources.* lit-dyncon-Q3, -VQ3, -D3, -M4.
- *Answered (13 December 2026; ruling 74 (b)).* "Check later": the default stands.

**E4. The hedge against corruption: which terms change sign?** AP:636–637; the same sentence
at LONG:1320–1321.
- *Found.* The text multiplies L(s′) and P(s) by −1. Read literally, the intact robot counts a
  corrupted future at the reciprocal of its discounted cost: for a constant present cost c over a
  discounted length S this is c/S where the true value is c·S (in the note's run 0.088 against a
  true 11.36 and an intact 4.08). The literal reading weakens the hedge strongly; at the root of
  that example the cost still rises with the hazard. The dynamic-consistency note computes with
  the flips applied to the terms −2^(−L(s′)) and −2^(−ηP(s)) of equation (7) (DC:353). Re-derived
  by the second reader; lines opened again for this list.
- *Question.* Are the flips meant for these two terms, so that the appendix needs a correction?
- *Default.* The framework defines the corrupted mode on the log-free cost quantities, as the
  note computes it, and does not call it "the paper's" hedge until the user confirms.
- *Matters for.* Stage 3 (task 3.6). *Sources.* lit-dyncon-Q1, -VQ1, -D1.
- *Answered (13 December 2026; ruling 74 (c)).* "Switching only": the hedge is the switching
  basis of rulings 63 and 69; neither sign-flip form is defined.

**E5. Examples that are not finite and acyclic as stated.** MT:143 against MT:431, 443, 446;
AP:386, 389, 406, 485, 497, 504.
- *Found.* The setting is "finite and acyclic". Proposition 8 returns to a state and sums over
  infinitely many rounds; Proposition 10 has a state that is its own successor and an infinite
  geometric sum. In Propositions 7 and 8 the robot chooses any integer k ≥ 1, so the action set
  is not finite. Proposition 7 uses e^(β_h), which is irrational for rational β_h ≠ 0.
- *Default.* Task 3.7 starts with Corollary 1 and with Proposition 7 for a bounded k and the
  parameter b = e^(β_h); Propositions 8 and 10 are treated as truncations with continuation
  values or as closed forms (B3).
- *Matters for.* Stage 3. *Sources.* lit-empo-D10, -M3; lit-empo Findings, Section 1.8, item 1.

**E6. No tie rule for β_r = ∞.** MT:464; AP:493.
- *Found.* The paper uses β_r = ∞ without saying how ties are broken; a search of main text and
  appendix found no rule. The result depends on it: with single-outcome goals in Tree 1 of the
  dynamic-consistency note, I_h at the root is −0.06 bits under uniform ties and 0.94 bits under
  a deterministic choice (recomputed by the second reader).
- *Default.* D10.
- *Matters for.* Stage 3. *Sources.* lit-dyncon-D2.

**E7. The conditions (G1) and (G2) on goal sets.** MT:201–203; LONG:335; AP:404–410, 565–576.
- *Found.* (G2), closure under intersection, is commented out in both versions; only (G1) is
  required. The plan and the dynamic-consistency note (DC:171–172) say the paper requires (G2).
  The paper's own Propositions 3, 7 and 8 and its Appendix C use goal sets that do not satisfy
  (G1); Appendix C then has negative I_h in one case.
- *Default.* (G2) is deleted from the plan; (G1) is an optional predicate, a hypothesis where
  I_h ≥ 0 or positivity is needed.
- *Status (10 December 2026; ruling 44).* Results of the private report on weaker forms: (G1)
  does more than give I_h ≥ 0. On (G1) models the premise of the printed delay axioms (I6) and
  (P5) is never met, so both are empty, and the one-length form of (I7) has no content (the
  sequential form, which had none either, was removed by ruling 47); the weaker coverage (G1′)
  ("from every state some goal is attained with positive probability") gives the printed (I6)
  and (P5) content. The limit theorem of task 3.11 (a) needs (G1): without it there is a
  counterexample. No change to the default; (G1) and (G1′) stay predicates that enter as
  hypotheses.
- *Matters for.* Stage 3. *Sources.* lit-empo-D2; lit-design-D15; lit-dyncon-D8.

**E8. Small slips in the EMPO paper.** None changes a stated result.
- *Found.* AP:389: the proof of Proposition 7 writes C(s_k) for what is C^ζ and omits the factor
  γ_h. AP:326–328: the proof of Corollary 1 adds the term c of the remaining humans where it
  should subtract it (opened again for this list). MT:323: (P7) reads "I_h′(s) = I_h′(s)".
  AP:190: the stated range [−ld k, ld k] fits I_h only for ζ = 2 (compare AP:575–580). MT:378:
  Proposition 6 says "there is λ" without stating that λ > 0.
- *Matters for.* Stage 3. *Sources.* lit-empo Findings, Section 1.8, item 4, and the fact checks
  of its verification; lit-empo-D16 (verdict).

### The responsibility material

**E9. A stand-alone example file of the library does not compile.**
`Responsibility/Examples/clbodm_GA_Standalone.lean:109–113`;
`paper_v2/supplement/S4_repository.tex:14`.
- *Found.* The supplement presents the file as a self-contained copy of one complete proof. Its
  inductive type is declared with two parameters and used with three; the build fails, under the
  library's own toolchain as well as under `v4.36.0`. The trial repaired a scratch copy by editing
  36 lines. The file is not reachable from the library's root file, so a build of the root file does
  not show the error. Separately, `tools/rat_theorems.txt` is older than the sources.
- *Question.* Should the file be repaired in that repository now, or at its next change?
- *Default.* No change by this project (plan Section 8.6); the repair is made in the library
  under its own rules, together with the next change there (A3).
- *Sources.* gt-tooling-Q3, -VQ3; trial-upgrade report, Sections 1, 4 and 9; gt-note (closing
  remark of Section 8.1).

**E10. Order of two simultaneous moves: the statement holds for single agents only.**
RP:1329–1331.
- *Found.* The paper states that the order of two simultaneous moves shifts backward
  responsibility between the agents under variants 1 and 2 but not under 3 and 4. For the pair
  of both movers, under the owner's information model, variants 2, 3 and 4 give different
  backward values in the two orders (16, 8 and 8 of 64 event–outcome cases in a model with two
  movers and two actions each); under group recall no case differs. Computation of the second
  reader, also checked by hand on one case; not a Lean theorem and not in a source.
- *Default.* C6 and C7.
- *Matters for.* Stage 4. *Sources.* lit-resp-M1, -D1 (verdict).

**E11. Printed forms that the library has already corrected.** RP:729, 775–777; RP:1716–1722.
- *Found.* The printed forms of two of the paper's differences of values are corrected in the
  library (`Values.lean:14–15, 183–203`). The printed claims that two invariance axioms hold for
  variants 1 to 4 fail in the library: one fails for variants 1 to 4 and 6 to 8 and is replaced
  by a form for nodes of complete information, the other fails for variants 0 and 2
  (`Results/Printed.lean:66, 110, 224, 233`; `AXIOMS.md:49–50`). The differences are recorded in
  the library and are deliberate.
- *Default.* The framework reuses the library's values, not the printed ones. No action.
- *Sources.* lit-resp Findings (table of differences between paper and library), -D5, -D8.

### The trajectory-power note

**E12. Assumption A in a joint model.** N:118–123; N:436–439.
- *Found.* Assumption A bounds every landing distribution by the weight. In a joint state space
  on which Ψ is diffuse, an event that leaves some components unchanged lands on a set of
  Ψ-measure zero, so the assumption cannot hold. The note's example keeps it only because the
  unchanged component is discrete. Inference of the reporter, judged sound by the second reader.
- *Default.* B4; in finite models the law "landing probability ≤ weight" is a separate predicate.
- *Added (task 2.1 (a), 3 December 2026).* In a game form whose events consist of several sub-moves,
  the predicate can be asked of the landing kernel of every waypoint move, for every action of its
  owner (a law of the game form alone), or of the law of the next waypoint under a given profile
  (the note's form, in which the other agents' actions are mixed by their policies). The first
  implies the second for every legal profile, if the weight is not negative. Default: the first,
  `LandingBound` of the trial file; whether a result of the note needs the second is examined in
  task 3.2 (`notes/power-axiomatics.md`, Section 6.1).
- *Matters for.* Stages 1 and 3. *Sources.* lit-traj-D8, -D9.
- **After the rulings (ruling 25 and question B10; applied with the batch of 9 and 10 December
  2026).** The weight on the states is derived, not stored: Ψ is a datum of the world model
  (`WorldModel.importance`), p₀ a parameter of the trajectory goal set (`GoalSet.trajectory`), and
  `PowerData.stateWeight` went. The landing bound stays a named predicate of a weight on the states
  (`EventGameForm.LandingBound`, `Trial/Power/Data.lean`). For a goal set the named property is
  "capability at most volume" (`GoalSet.CapBelowVolume`), a different statement, which the landing
  bound implies under stated hypotheses; that implication is checked numerically, not proved
  (`model-design.md`, Section 5.6). The finding of this entry is not touched.

### The steerability note and its short paper

**E13. Equation (11) is not the probability of the goal event in general.** SN:271–276 with
SN:249–251.
- *Found.* The equation treats the robot's action in a state as independent of the transition
  out of that state. Example: the robot takes a or b with probability ½ each; a leads to a state
  where it takes a₂, b to one where it takes b₂. The goal (a, a₂) has probability ½; equation
  (11) gives ¼. In the second reader's test the equation differed from the probability of the
  event for all 3,600 goals of length 2 or 3. It is exact if the successor does not depend on the
  robot's current action, and also if the robot's action is a function of the state (both proved:
  `capExact_eq_capNote`; the example is computed in `SafeAgents/Steer/Sequential.lean`).
- *Question.* Should the note add this hypothesis to equation (11)?
- *Default.* C11.
- *Matters for.* Stage 4. *Sources.* lit-steer-VQ1, -D5; lit-steer Findings, Section 2.6.

**E14. The axioms for the fleet aggregate and the standard S_r.** SN:933–935; Table 1 of the
note.
- *Found.* The claim that the fleet axioms give F for the standard S_r is not secured: one of
  them holds for F only at ζ′ = ∞ by the note's own remark, and the delay axiom, read literally,
  can fail when ξ′ζ′ ≠ 1 (two fleets change their order under a common factor 0.5 for ζ′ = 1,
  ξ′ = 3; recomputed by the second reader). Undiscounted capabilities also violate the second
  half of the EMPO paper's (C3) (MT:214).
- *Default.* The axiomatic characterisation of F is treated as unproved; no Lean theorem on it
  is planned.
- *Matters for.* Stage 4. *Sources.* lit-steer-D14; lit-steer Findings, Section 1.6.
- *Status (25 December 2026, task 4.5).* The default is overtaken: for S_r⁺ the fleet aggregate is
  characterised by six axioms over all reals (`fleetSumForm_iff`, `fleet_iff`,
  `Steer/StrategicFleet*.lean` in `SafeAgents/` and `Trial/`; definitions for review). For the
  standard S_r, whose values are at most 0, it stays unproved, and the same axioms do not fix F [by
  hand].
- *Status (25 December 2026, later).* In Lean: for values at most 0 the axioms do not give F
  (`not_fleetNonposClaim`); F over the standard S_r violates the additivity (sP8) at every finite ζ′
  (`fleet_steer_not_sP8`) and the delay axiom (`fleet_steer_delay_fails`: ζ′ = 1, ξ′ = 3, factor
  1/2). With (sP4′) in the place of (sP4) the forms for values at most 0 are F⁰ and the plain sum,
  and (sP6) leaves F⁰ (`fleetZeroForm_iff`). F and F⁰ stand side by side, each with its axioms.

**E15. Wording of the short paper against the note.** SP:97–101, 125, 129, 134, 145, 150, 160.
- *Found.* The short paper drops "layered" (SP:145, 150), although the goal set needs it;
  abbreviates the recursion for M(s) so that it is ambiguous if read literally (SP:160); says
  that two further axioms must be weakened, against its own Proposition 1 (SP:97–101, 104);
  says that a robot randomising uniformly over many cells has S_r close to 0, which is true only
  for small ζ′ (SP:125); states one axiom more strongly than the note (SP:129 against SN:1212);
  and omits a hypothesis of one result (SP:134 against SN:366).
- *Default.* The framework follows the note.
- *Matters for.* Stage 4. *Sources.* lit-steer Findings, Section 2.5; lit-steer-D4, -D13.

### The dynamic-consistency note

**E16. Points in the note.** DC:171–172; CC:339–342; DC:428, 606.
- *Found.* The note says the paper requires (G2) (see E7). One quantity of its tables, the
  "largest later loss", is defined only in its script. Its smallest hazard value 0.01 equals
  1 − γ_r and so does not meet the paper's condition δ > 1 − γ_r (AP:631) strictly. Its "shared
  uncertainty" case rests on a reading of an appendix that is not in the literature folder and
  departs from the trajectory-power note (C18). Nothing in the note is proved, while the plan
  cites it in support of a decided decision (decision 2).
- *Default.* The plan cites the paper for linearity and adds the note's status to its reference.
- *Matters for.* Stages 3 and 5. *Sources.* lit-dyncon-D8, -D13, -M1, -M5 and the fact checks of
  its verification.

### Dima et al. (2025)

**E17. The nondegeneracy assumption cannot hold.** M:342–344 with M:183.
- *Found.* The paper assumes that all reference simplices have full dimension. At a
  non-terminal state all of whose successors are terminal, the value of every policy after a
  given action is the same point, so the set in question is a single point. Derivation of the
  reporter. A Lean theorem that copied the assumption would be vacuous.
- *Default.* The restatement drops the assumption (C28).
- *Matters for.* Stage 9. *Sources.* lit-dima-D4, -D12.

**E18. The main guarantee is not a numbered theorem, and its hypotheses differ.** M:263–266,
301–304, 825–831; M:230 against M:243.
- *Found.* The guarantee is stated in prose; the only theorem stands in a block that is commented
  out. Three different hypotheses occur (the aspiration set inside the feasibility set; inside
  the reference set; meeting the reference set), and a first step that replaces the aspiration
  set by a non-empty convex subset of the intersection is missing.
- *Default.* The statement to formalise is fixed by the project (a convex aspiration set that
  meets the feasibility set at the start state) and recorded as the framework's, not as the
  paper's wording.
- *Matters for.* Stage 9. *Sources.* lit-dima-D6; lit-dima Findings, Section 1.11.

**E19. Further slips in Dima et al. (2025).**
- *Found.* M:288–289 against M:475: reference policies are declared possibly randomised, but
  are used as pure. M:231 against M:438: one aspiration per action in Algorithm 1, several in
  Algorithms 2 and 3. M:510: a "positive multiple" that can be 0 (the lemma still holds).
  M:315–316: "a convex set is the convex hull of its vertices" holds for polytopes only. M:79:
  the example set is unbounded, so it is not a polytope. M:136, 251: finiteness of the set of
  reachable aspirations is not argued. M:221: convexity of feasibility sets is called clear,
  without proof. M:360: a wrong equation reference. Supplement, line 93: "strictly larger" where
  only "weakly larger" holds. The cost claim of the abstract is partly conjectured in the body.
  Typing slips at M:374, 453, 455, 491, 541, 883, 895.
- *Matters for.* Stage 9. *Sources.* lit-dima Findings, Section 1.11; lit-dima-D9, -D10.

### The nested-model drafts

**E20. Points in the drafts and their scripts.** P2:259–263, 284–285, 641–644 against
NM:476–478, 584–585 (places as in lit-namdp-D8); `code/empo_tree.py:106–107, 119`;
`code/empo_big.py:70–71`; the drafts' `refs.bib:205–213`.
- *Found.* "Only tighten" and "sound" need a consistency assumption on the oracle and
  non-emptiness; the older draft states non-emptiness, the current one does not. The EMPO
  scripts deviate from the paper in three inputs: the goal family of the current generator
  violates (G1); the other humans act uniformly where the paper averages the goal-conditioned
  policy over goals; γ_h = γ_r = 1 and η = 1.1 in floating point. The bibliography entry for the
  EMPO paper combines the title of one version with the identifier of another. The drafts' own
  notes mark part of the EMPO experiments as withdrawn.
- *Default.* No EMPO definition is taken from the drafts or their scripts; the scripts serve as
  numerical cross-checks only after they are aligned with the paper.
- *Matters for.* Stage 6. *Sources.* lit-namdp-D8, -D14, -M5.

### The design document

**E21. Inconsistencies in the design document.** DD:127, 200, 491; DD:383; DD:493.
- *Found.* It says both that GameTheory has a finite-support library (DD:200) and that it uses
  Mathlib's `PMF` (DD:127, 491); the second is right. It names ordered semirings once (DD:383)
  and ordered fields three times as the scalars of the linear core. Its count recursion (DD:493)
  has no ζ-th powers and no indicator of terminal states (D2); the plan copied it.
- *Default.* The plan follows the sources named in D2 and the present state of GameTheory.
- *Matters for.* Stage 0 (correction of the plan). *Sources.* gt-design-D1; lit-design-D1, -D7.

---

## 6. Traceability, checks and open points

### 6.1 Where each source question went

| Source | Question → entry |
|---|---|
| gt-design | Q1 → A2, B8; Q2 → D3; Q3 → B7; VQ1 → B8; VQ2 → D5; VQ3 → D3; VQ4 → B7 |
| gt-prob | Q1 → B8; Q2(a) → B1; Q2(b) → B2; verification: adoption first → B1; scope of the bridge → C17 |
| gt-protocol | Q1 → A2, C17; Q2 → D3; Q3 → D3; VQ4 → D8 |
| gt-strands | Q1 → C20; Q2 → D19; Q3 → C1; VQ1 → C1; VQ2 → C20; VQ3 → D19; VQ4 → C19 |
| gt-tooling | Q1 → A2; Q2 → A3; Q3 → E9; VQ1 → A1, A2; VQ2 → A3; VQ3 → E9; VQ4 → D4; VQ5 → D20 |
| rt-core | Q1 → D7; Q2 → C7; Q3 → B6; Q4 → D6 |
| rt-results | Q1 → C4; Q2 → C10; Q3 → C6; Q4 → B6; Q5 → C7; VQ1 → C4, C10, B6; VQ2 → C6; VQ3 → C7; VQ4 → D7; VQ5 → C8 |
| rt-process | Q1 → A1; Q2 → A1, A4; Q3 → A3; Q4 → D21; VQ1 → A1; VQ2 → A1, D4; VQ3 → A4; VQ4 → A3; VQ5 → D21 |
| lit-design | Q1 → D1; Q2 → B1, B2; Q3 → D12; Q4 → D16; VQ: factor on T → B1; count recursion → D2; recurring labels → D8; reuse → A1 |
| lit-empo | Q1 → B1; Q2 → B2; Q3 → C2; Q4 → C1; Q5 → D1; Q6 → E1, E2; VQ → C1, D1 |
| lit-traj | Q1 → B3; Q2 → B5; Q3 → B4; Q4 → D13; Q5 → D17; VQ: decision 13 → B3; hazard → C25; canonical goal types → B5; current copy → D16; note restated → C3 |
| lit-steer | Q1, VQ1 → C11, E13; Q2, VQ2 → C12; Q3, VQ3 → C13; Q4, VQ4 → C14; Q5, VQ5 → C15; Q6, VQ6 → D18; Q7, VQ7 → C16; VQ8 → D11 |
| lit-dyncon | Q1, VQ1 → E4; Q2, VQ2 → C18; Q3, VQ3 → E3; Q4, VQ6 → C3; VQ4 → D9; VQ5 → D10; closing remark → B2, C1, D1 |
| lit-dima | Q1, VQ1 → C26; Q2, VQ2 → C27; Q3, VQ3 → C28; Q4, VQ4 → C29; VQ5 → D11 |
| lit-namdp | Q1, VQ1 → C21; Q2, VQ2 → C22; Q3, VQ3 → C23; Q4, VQ4 → D15; VQ5 → C24, D11; VQ6 → B2; VQ7 → not in this file (Section 0) |
| lit-resp | Q1, VQ1 → B6; Q2, VQ2 → C5; Q3, VQ6 → C9; Q4, VQ4 → C7; Q5, VQ7 → D14; Q6, VQ5 → C6; VQ3 → C4 |
| rt-note | U1, U2 → A1; U3 → A3; U4 → D4; U5 → C10; U6 → A4; Q1 → A1, A3, A4; Q2 → C4; Q3 → D7; Q4 → C6; Q5 → C7; Q6 → B6; Q7 → D6; Q8 → C8 |
| gt-note | 1 → A2; 2 → A2, C17; 3 → B7; 4 → B8; 5 → A2; 6 → D4; 7 → D3; 8 → D8; 9 → C1; 10 → D19; 11 → D20; 12 → C20; closing remark → A3, E9 |

### 6.2 Checks made for this list

- Opened again in the sources: AP:155–156, 326–328, 423–424, 492–500 and 631–637 of the EMPO
  paper's appendix (E1 to E4, E8). They read as the reports say.
- Read in `plan.md`: Sections 6, 7.2 to 7.4, 8.6, 9.6 and 10, for the stages, the freezing
  points and the questions the plan already holds.
- Read: Section 4 of the framework's `HISTORY.md` (the user's later decisions), the design
  brief, the trial-upgrade report and the report on the Lake experiments.
- All other source lines are those of the reports and their verifications.

### 6.3 Points this list could not settle

1. **The core design of task 0.5 was not available** when the list was written. The defaults of
   D3 and D6 are those of the reports and the design brief; the design may replace them.
2. **Not tested:** that Lake builds the responsibility library at its present commit, with its
   own older pin files, under the framework's toolchain (A3); whether `Fintype`-based bijections
   block kernel evaluation (D6).
3. **Reasons that are derivations of a reporter or second reader, not statements of a source,**
   and still to be proved: the uniqueness certificate for cyclic systems and the truncation bound
   for counts (B3); a terminal hazard as extra discounting of counts (C25); the order dependence
   of responsibility for groups (C6, E10); "no gain from binding" (D9); agreement of per-state
   and per-history resolution for a single minimum or maximum (B6); the nondegeneracy argument
   (E17).
4. **Class boundaries.** B1 and B2 do not block Stage 1, but an answer at Checkpoint 0 would
   save a second rewording of plan Section 3.3. A4 is in class A for urgency only. D3 to D6 are
   needed in Stage 0 and are in class D because a default exists and Stage 2 tests it; if the
   user wishes to decide a representation choice in person, these four are the ones to move to A.
5. **A conflict between two reports** is resolved in D7 in favour of the library's recorded
   convention (no node with a single successor) against lit-resp-D13.
6. **C29** has no options, since no source or report names any.
7. **Which copy is current** (D16) cannot be established from the files.

---

## 7. Counts

| Class | Meaning | Questions |
|---|---|---|
| A | needed at Checkpoint 0 | 4 |
| B | needed before the core is frozen (Checkpoint 2) | 12 |
| C | needed at a later stage | 40 |
| D | settled by the default unless the user objects | 26 |
| E | possible errors or gaps in the papers and notes | 21 |
| | **Total** | **103** |

Of these, 83 were found in Stage 0; B9 to B12 were added in Stage 2 (the review of 3 December 2026).
C30 and C31 were added on 12 December 2026 (the specification of task 2.2), and C32 on the same day
(tasks 2.8 and 2.16). D22 and D23 were added the same day (the specification of tasks 2.9 and 2.13),
and C33 and D24 (the specification of task 2.3). C34 to C36 were added on 13 December 2026 (the
specification of tasks 2.5, 2.6 and 2.10). C37 was added the same day (the specification of task
2.19). D25 and D26 were added on 18 December 2026 (the specification of task 2.15) and registered on
`main` on 19 December 2026, with the port of that task. C38 and C39 were added on 19 December 2026
(the specification of task 2.7, ported to any updating rule), and C40 the same day (its result).

Class C by stage: Stage 2: 1 (C37); Stage 3: 3 (C1 to C3);
Stage 4: 16 (C4 to C16, C30, C31, C33); Stages 3 and
4: 1 (C17); Stage 5: 5 (C18 to C20, C34, C35); Stage 6: 4 (C21 to C24); Stage 7: 1 (C25); Stage 8: 1 (C36); Stage 9: 8
(C26 to C29, C32, C38 to C40).

Class E by source: EMPO paper 8; responsibility material 3; trajectory-power note 1;
steerability note and short paper 3; dynamic-consistency note 1; Dima et al. (2025) 3;
nested-model drafts 1; design document 1. Six entries carry a question to the user (E1 to E4,
E9, E13).

Input: 67 questions of the sixteen reports; the remaining and new questions of their
verifications (the verification of `rt-core` lists none); 14 items of the draft note on
`responsibility_theory` (U1 to U6, Q1 to Q8); 12 items and the closing remark of the draft note
on GameTheory.
