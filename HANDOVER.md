# Handover

Everything a new session (possibly under another account) needs in order to continue. Keep this file
current and short: update it whenever the state changes, and push. What was done before, step by
step, is in `HISTORY.md`.

## Resume here (26 December 2026, 18:06 UTC)

- **State.** `main` is at merge batch 79 of wave 12 (GATE-OK, standard axioms only). The Stages 3 to
  5, 7 and 8 have closed checkpoints (`checkpoints/CHECKPOINT-3.md` to `CHECKPOINT-5.md`, `-7`,
  `-8`), and so have the Stages 6 and 9 on their criteria (`CHECKPOINT-6.md`, `-9`; of task 9.2
  set-valued elimination is not stated); the tasks 6.1 and 6.6 have two rounds each; of Stage 4 task
  4.2 is done for the variants 0 to 4 and 4.4 for metrics that read a model at its waypoints. The 58
  main theorems and all that they rest on are in the library `SafeAgents/`; `Trial/` holds other
  versions, links, verdicts and examples (batch 75). Definitions do not wait for the user (ruling
  123, 26 December): the main session checks them against their sources. `MAP.md` says which module
  holds what and which definitions a main theorem rests on; `notes/readings.md` says what these
  definitions mean and what else could be meant.
- **Running**: one helper, `versions-g` (counts that read kinds and durations; births with several
  kinds of persons and a divisor; a critical power over time). Done, with reports in the private
  folders `drafts/task-versions-d/`, `task-versions-e/` and `task-versions-f/`: `versions-d` (the
  metrics; 11 of 12 statements in Lean, the last one on paper as planned), `versions-e` (rules,
  responsibility, steerability; all 12) and `versions-f` (beliefs, assistance games, hierarchies,
  continuous models; 14 of its 15 statements, the last one went to `versions-g`). They write in the
  main checkout, in new files only. The user's ruling 123 (26 December): "only ask me decisions that
  cause lock ins. remember, we don't settle on any candidates, just characterize them and might
  recommend some in papers".
- **Next, in this order.** (1) Batch 80: the table of known measures
  (`Trial/GoalFree/KnownMeasures.lean`, `KnownPlans.lean`, `KnownGoals.lean`; Lean,
  `notes/goal-free.md`, Section 17, and the registers are written, not yet merged), births and
  deaths over time for **any** metric of one moment in which a common gain counts in full
  (`Trial/Power/BirthsAnyKinds.lean`, `BirthsAny.lean`, `BirthsAnyLists.lean`,
  `BirthsAnyOrder.lean`, `BirthsAnyWhole.lean`; Lean, `notes/weighted-metric.md`, Sections 6.1 and
  8, and the registers and the private paper are written) together with the results of the three
  helpers and the rows of `notes/readings.md`. The briefs with sketches of the proofs are
  `versions-D.md`, `versions-E.md` and `versions-F.md` in the private folder
  `drafts/briefs-2026-12-26/`; more than two thirds of the 39 items are done. (2) The private site
  with the texts of `notes/readings.md` after that. (3) The private paper draft has the table of
  known measures, the theorems on births and deaths and the weaker axioms of batches 77 and 78 now;
  left: which passages move to an appendix. (4) In work by the main session: the axiom on seen lots
  **follows** from the other five axioms of the list for the metrics of order β on prospects
  (`notes/goal-free.md`, Section 18, asks this). An earlier version of this entry said the opposite;
  the metric named there breaks the axiom "one after the other", because the second plan may depend
  on the first outcome. Lean in work, in new files only, `Trial/GoalFree/NoLots*.lean` (all compile
  without errors): `NoLotsBasics` (the list `NoLotAxioms`, a general comparison of two prospects),
  `NoLotsNumbers` (single outcomes, choices between outcomes), `NoLotsBelow` and `NoLotsTypes`
  (bound from below by random code books, then for `n` copies), `NoLotsAbove` and `NoLotsLevels`
  (bound from above by random rooms, then for `n` copies), `NoLotsValue` (`PointForm.timed_eq`: two
  metrics with the same three numbers agree on all prospects with finitely many plans and fixed
  times). To come: from fixed times to all prospects (time slots, a finite net of plans, `n`
  copies), then docstrings and notes. The axiom on seen lots then holds because the formula has it.
  (5) The open points of `notes/proposed-rule.md`, Section 10, and of `notes/weighted-metric.md`,
  Section 8.
- **Questions to the user**: only decisions that lock the project in (ruling 123: "only ask me
  decisions that cause lock ins. remember, we don't settle on any candidates, just characterize them
  and might recommend some in papers"). Axioms, metrics, rules and readings are versions side by
  side and are not asked. If there is a question: one at a time, in a question box, clear and
  self-contained, with pros, cons and a recommendation (ruling 115). None is open. Not asked, but
  only to be mentioned: a section on axioms without goals for the published note is drafted (private
  `drafts/note-goalfree/`) and goes online only at the user's word; the paper stays one draft until
  a submission is near (private `drafts/paper-power/SPLIT.md`).
- **How the work is organised.** All work goes to `main` (ruling 114); the public branch
  `ccr-bf0cd22b-nf1891` is kept at the same commit by the scripts. There are two working copies: the
  main checkout `/home/user/lean_safe_agent_design`, where Lean files are changed and tried, and the
  worktree `/home/user/lsad-gate`, where a batch is assembled, passes the gate and is committed. The
  scripts for this are in the private folder `drafts/merge-tools/` (read `README.md` there first;
  `w12assemble`, then `w12chain`; `w12finish docs` for Markdown only, `w12finish tools` for
  scripts). Agents work with uncommitted files in the main checkout and never commit; briefs are in
  the private `drafts/briefs-2026-12-24/` (standing rules: `wave12-common.md`), reports in
  `drafts/task-<name>/`. At most three agents at a time.
- **Usage limits and automatic resumption.** The limit is a window of five hours that starts with
  the first use after a reset; on 26 December the resets fell on about 03:00 and 08:00 UTC, and they
  can move. The user's instructions: "make sure to always automatically resume all sessions when the
  limit resets!", "and keep autoresuming", and (25 December, 12:15 UTC) "can you please make sure to
  always automatically resume? mabye by setting a regular trigger?"; if one model's limit is used
  up, continue on the other. The scheduled task "Wave 12 watchdog" (`trig_015Bnc1RdwxrDKMjox8xkmjx`,
  hourly at minute 3, no end time) wakes the main session, which resumes its agents and moves the
  task if the minute of the resets has moved; two more scheduled tasks wake the helper sessions A
  and B, which are idle. An agent whose context has grown beyond about 250 000 tokens is retired
  after its round, and a fresh one continues from its report. The machine is stopped during a pause
  and started again afterwards: files stay, processes are gone.
- **Wave 12 so far.** Launched on 24 December at 10:04 UTC by the session of waves 1 to 11. What
  each step has given is in the entries of the merge batches 1 to 79 below. (The entries before
  batch 70 are in `HISTORY.md`; the results are described in the notes, see `notes/README.md`.)
- **Merge batch 70 (26 December, GATE-OK at 08:17 UTC): the rule with several principals, in three
  versions.** At one choice: one sum of all values, the worst off first (the mean over persons of
  the note's metric), or a lottery between the rules of the single persons. Each is singled out by
  axioms (`sum_iff`, `worst_iff`, `lottery_iff`); the idea behind the first two and the idea behind
  the lottery hold together only if one person decides alone (`one_decides_iff`). With the sum and
  with the worst off first everybody can take over by exaggerating; with the lottery nobody's say
  exceeds their weight, and everybody is assured of their share, but a compromise that is nearly the
  best for both of two persons loses all its probability if the robot assists firmly
  (`PrincipalsSay.lean`, `PrincipalsWorst.lean`). In the model of the note: exactly one behaviour
  for each version, and bounds (`PrincipalsRule.lean`). `notes/proposed-rule.md`, Section 9.3.
- **Merge batch 71 (26 December, GATE-OK at 08:26 UTC): several harms, overseers and principals on a
  hierarchy of models.** Of what batches 68 to 70 proved about the rule in rounds, this holds on
  hierarchies, too: exactly one behaviour and bounds over a play with any further cost
  (`Trial/Rules/HierPlus.lean`), so with several overseers; with several harms, charged one by one
  or together, the expected total damage of a play is exactly a number of the start plus the
  expected sum of the charges (`HierDamage.lean`); with several principals, one number for all or a
  lottery (`HierPrincipals.lean`). In rounds only: the axioms for several harms, the two overseer
  versions "one is enough" and "together", and `Held.play_conflict`. `notes/proposed-rule.md`,
  Section 9.4.
- **Merge batch 72 (26 December, GATE-OK at 09:47 UTC): every argument is explained.** The
  docstrings of 4,863 declarations in 545 files of `Trial/` and `SafeAgents/` (without the frozen
  core) name the role of every argument, as ruling 102 asks: 20,606 entries were missing. Where one
  name has one meaning in a whole file the text is that of the declarations beside it; the rest
  comes from lists by name and type that were written for this purpose, so some texts are general.
  Only comments have changed; the code without comments was compared file by file. 182 arguments are
  left, mostly of derived instances without a docstring.
- **Merge batch 73 (26 December, GATE-OK at 11:10 UTC): definitions that stood twice become one.**
  Fourteen groups of definitions had the same body under two or three names, since each topic had
  begun with a copy of its own; now each is defined once (180 Lean files changed, no statement
  changes its meaning). New shared file `Trial/Basics.lean` (`IsLaw`, `players`, `leastOf`); the
  library's `expFactor` takes the place of `discExp`, `limitIHit` that of `hitValue`;
  `WholeAgg.groupPower` serves every kind of situation. The sketch of the core, `Trial/CoreSketch/`,
  is deleted; what was still used of it is in `Trial/Aspiration/Sets.lean`. Old and new names:
  `NAMES.md`; reasons for the groups that stay apart: `[[twice]]` in `tools/map/topics.toml`. Two
  docstrings corrected after the check of the review texts: the laws of the data on a hierarchy ask
  nothing of the moves under an order of the overseer (`HierProposal.Ok`), and "time goes on" says
  that in every loop some move can take time (`OpenHier.TimeRuns`).
- **Merge batch 74 (26 December, GATE-OK at 12:10 UTC): the trial layer sorted, dead files gone.**
  Three agents read the 672 trial modules that no main theorem needs. `tools/map/kinds.tsv` has one
  of nine kinds for each (another version, a link, verdicts, a proof that an axiom is needed, an
  example, tools, covered, outdated, loose), and the map shows it. Only 17 are covered by another
  file or had no content of their own; 14 of them are deleted (listed at the top of
  `Trial/REGISTER.md`), the other three hold definitions or an example that nothing else has. About
  270 files have a title that says what they show instead of a task number. The comments of the
  library no longer say from which trial file something was moved, and no comment calls a proved
  statement open. The readings that stood only in deleted files are in the headers of
  `SafeAgents/Models/GoalSets.lean`, `SafeAgents/Models/Humans.lean` and
  `SafeAgents/Power/Axioms/Objects.lean`. `GoalFree.people_power_needed` takes the place of the
  deleted `Trial/GoalFree/PeopleNeeded.lean`. No statement changes its meaning.
- **Merge batch 75 (26 December, GATE-OK at 13:23 UTC): what the main theorems rest on is in the
  library.** The files with the 58 main theorems and all trial files that they rest on, 348 files
  with 156,000 lines, moved from `Trial/` to `SafeAgents/`, each as a whole and under the same path;
  three have another name (top of `DECISIONS.md`). No declaration changed its name or its statement.
  The folders have layers now, which `scripts/check_sources.py` checks (plan Section 7.3). `MAP.md`
  at the top of the repository replaces `Trial/MAP.md`: all modules of both layers by topic;
  `tools/map/map.py` fails if a main theorem rests on the trial layer. The default build compiles 20
  modules of `Responsibility`, 14 of `RevealingGoals` and Brouwer's theorem from the package
  `fixed-point-theorems`, since files of the library import them. The remarks "for review", "trial"
  and "no `sorry`", and when and by whom something was done, are gone from the comments. The trial
  layer keeps other versions, links, verdicts, counterexamples and examples. New note
  `notes/readings.md`: 170 entries on the definitions behind the main theorems, each with what it
  says, what else could be meant and whether that version is in Lean (80 are, 64 in part, 15 are
  not, 11 name no other version); 67 of them end with a statement or an example that is still open.
- **Merge batch 76 (26 December, GATE-OK at 13:43 UTC): helping well enough.** A level for the
  present goal of the principal can be promised: numbers for the states that some action hands on
  from choice to choice. The proposed rule keeps a promise up to `(α·U + log N + e)/b_G` for each
  choice that is left, in rounds (`Trial/Rules/Promise.lean`) and on hierarchies of models
  (`HierPromise.lean`); every fraction of the best chance that listed actions give is a promise, and
  no promise is above the best chance (`PromiseBest.lean`). Three ways to hand a level on after
  luck, each singled out by axioms: the same fraction of what is possible, the same level where it
  is possible, the same shortfall where something is promised (`PromiseLuck.lean`,
  `PromiseLuckLevel.lean`). The form of the rule with a cost for too little and one for too much,
  each with a strength of its own, follows from axioms, too (`SafeAgents/Rules/SeveralExact.lean`);
  the theorem on several constraints is now the special case without such levels.
  `notes/proposed-rule.md`, Section 9.5. Two definitions of the library that stood there twice are
  one each now, with their lemmas (`evW`, `ticks`), and `MAP.md` says of the other pairs with the
  same words why there are two.
- **Merge batch 77 (26 December, GATE-OK at 14:41 UTC): births and deaths by axioms, and other
  versions of the definitions behind the main theorems.** 50 new files in `Trial/`, no Lean file
  changed. *Births and deaths at one moment* (`Trial/Power/BirthsMeans*.lean`,
  `BirthsNumbers*.lean`, `BirthsCritical.lean`): the axioms that do not compare different numbers of
  humans leave exactly the metric of the note divided inside by a function `u(N)` of the number of
  humans (`Births.numbers_iff`); each further axiom on births is a condition on `u`; the total, the
  mean and the versions with a critical level each have a list of axioms. *Power*: single plans in
  the place of lots of plans leave the same metrics; what is left if more is only never worse, or
  without the axiom on compensation; own numbers in each situation. *Rules of the robot*: the
  overseer's capability is the best of all behaviours (`OverseerPlans*.lean`); the least harm that
  can be promised if people do not see what the robot draws; some behaviour fits the proposed rule
  where situations recur, and there may be three; the decision rules that may leave an action out.
  *Aspirations, beliefs, options, models*: aspirations met in every play, preferences about states,
  options that are left early, a law on model states in the place of one. `notes/readings.md` has
  now 92 other versions in Lean, 57 in part, 10 not, and 55 open statements.
- **Merge batch 78 (26 December, GATE-OK at 15:35 UTC): births and deaths over time by axioms, and
  the second round on other versions of the definitions behind the main theorems.** 53 new files in
  `Trial/`, no Lean file changed. *Births and deaths over time* (`Trial/Power/BirthsKinds.lean`,
  `BirthsSeen*.lean`, `BirthsWhole*.lean`): a metric that sees of each human whether it lives now
  and there has exactly one weight for each of the four cases (`Births.seenAxioms_iff`); of the
  axioms *absent*, *death* and *own values* each two leave exactly one of the three rules
  (`all_iff`, `there_iff`, `now_iff`), and all three contradict each other; the same for metrics
  that may look at whole lives, where no axiom of the lists can be left out (`whole_needed`), with
  the verdicts on eight rules (`who_table`). *Versions of the metric*
  (`Trial/Power/VersionsDeadline*.lean`, `VersionsEndWeight.lean`,
  `Trial/GoalFree/VersionsHandOver.lean`): the count without "some wait leaves something", the power
  at the end of a move, a fixed factor for what comes later. *The robot's rules*
  (`Trial/Rules/Versions{Habit,Stopped,Hint,Copies,Signs,Seen}*.lean`): from any habit the rule ends
  at the policy that fits; stopping the robot; free hints; copies of an action, with the finding
  that (K14) holds for no rule in which every action keeps a chance (`axiomK14_excl`); numbers of
  any sign; humans who see the action first. *Models and beliefs*
  (`Trial/Analyst/VersionsError*.lean`, `Trial/Levels/VersionsRounding*.lean`,
  `Trial/Measurable/VersionsCut*.lean`, `Trial/CIRL/VersionsBelief*.lean`,
  `Trial/Mind/VersionsSensor*.lean`, `VersionsAgree*.lean`): errors with a number for each state,
  times rounded to the nearest multiple, cuts with a mean number of events, when values read from
  the plain belief are right, sensors with errors, beliefs that merge in the long run. In
  `notes/readings.md` 108 of 170 entries now have their other version in Lean and 44 a part of it;
  39 statements are open. The states in `NAMES.md` say again what is in the library and what is in
  `Trial/`, and no row waits for a review.
- **Merge batch 79 (26 December, GATE-OK at 16:03 UTC): explanations for the last arguments that had
  none.** Docstrings only, in 53 files (8 in `SafeAgents/`, 45 in `Trial/`): entries for the 398
  arguments, in 194 declarations, that `scripts/check_argdocs.py` listed after batch 78. The only
  change besides: the five hypotheses of the constructor `RoundModel.Reaches.step`
  (`SafeAgents/Power/Axioms/LimitI.lean`) have names now, so that the explanation can refer to them.
  No statement and no proof changed.
- **Status block of wave 12** (refreshed by `w12heartbeat` while agents keep backups in
  the private repository; at present there are none; stop it with `touch /tmp/w12heartbeat.stop`):

<!-- wave12-status:start -->
  Status at 26 December, 18:03 UTC (written by a script from the private progress commits):
  versions-a: backup 14:25, "versions-a: report, items 1 to 4 proved, 5 to 7 open"
  versions-b: backup 14:28, "versions-b: report, items 1 to 3"
  versions-c: backup 14:18, "versions-c: items 1 to 4 done, report"
  versions-d: backup 17:55, "versions-d: report, item 12 on paper, rows and statements"
  versions-e: backup 17:31, "versions-e: report"
  versions-f: backup 17:12, "versions-f: report, items 1-14 done, 15 open"
  versions-g: backup 17:56, "versions-g: item 2 done (kinds of persons and a divisor)"
  versions-e: backup 17:31, "versions-e: report"
<!-- wave12-status:end -->

- **Helper sessions.** Two sessions on machines of their own worked on the branches `wave12-a` and
  `wave12-b` (brief `notes/helper-sessions.md`); their files are merged, and they are idle. The
  branches are deleted when the wave ends.
- **The two build trees.** Each working copy has its own `.lake/build` (11 to 12 GB); `syncbuild`
  copies the compiled files of modules with the same source from the worktree to the main checkout
  after a merge, `presync` the other way round before a gate, so that nothing is compiled twice.
  While `/tmp/w12-nosync` exists, `syncbuild` does nothing (for long builds in the main checkout).
  Never two builds in one working copy at the same time: the second one takes away files that the
  first one reads.
- **Lean slots** (container with 4 cores, 15 GB). Lean is started only through
  `/home/user/bin/leanslot <command>` (four slot locks; it waits for a free slot and for 3.5 GB of
  available memory) or `/home/user/bin/leancheck <file>` (one file, summary only). Copies of both
  scripts are in the private `drafts/merge-tools/`. A fresh container needs them again.
- **The generated files.** `tools/browser/build.py` (about 5 minutes, 9 GB of memory, never during a
  Lean build) writes the dump of all declarations, `tools/map/map.py` the map `MAP.md` of both
  layers from it. Both, and `scripts/check_argdocs.py`, are run again after every batch that changes
  many Lean files; the checks say when the dump is older than the files.

## 1. What this project is

A Lean 4 / Mathlib library (root namespace `SafeAgents`) giving one formal framework for human-power
metrics, steerability, responsibility, assistance games and world-model updating. Where to read:
`README.md` (what there is and how far it has come), `plan.md` (the governing document; Sections 1
to 4 first), `DECISIONS.md` (the rulings of the user and what was decided), `notes/README.md` (the
notes, by topic), `MAP.md` (all modules, by topic), `Trial/README.md` (the trial layer), `NAMES.md`
(names).

## 2. Repositories

| Repository | Visibility | Role | Access needed |
|---|---|---|---|
| `mensch72/lean_safe_agent_design` | public | this repository; work on `main` | push |
| `mensch72/-claude-sandbox` | private | storage across sessions: unpublished literature, drafts, briefs, reports, scripts; work on `main`, only through `privpush` | push |
| `mensch72/mensch72.github.io` | public pages | the user's pages; holds the published note on the metric (only on the user's word) | push |
| `mensch72/responsibility_theory` | private | the original of the responsibility library; never edited; its Lean sources live here as `Responsibility/` | none |
| `elazarg/GameTheory` | public | external game-theory library (Lean `v4.36.0`), to stay compatible with | read |
| `RuizSerra/revealing-goals` | public | source of the copied library `RevealingGoals/` (branch `lean-v2`, commit `56efe0f`; MIT licence) | read |
| `mensch72/chatlog` | — | passive chat log, written by a hook; ignore it | none |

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
on first use; the default build compiles nothing of GameTheory. `lake build Trial` compiles the 23
modules of it that the trial bridge imports (about 30 s).

Unpublished background material is not in this public repository. Restore it from the private
repository (see `literature/README.md` for what belongs where):

```bash
cp -r ../-claude-sandbox/lean_safe_agent_design/literature-unpublished/. literature/
```

The paths are listed in `.gitignore`; never commit them here.

## 4. What the user has decided

Everything is in `DECISIONS.md`, as numbered rulings with the user's words. The list that stood
here, with the decisions of the first weeks, is in `HISTORY.md`, Section 4.

## 5. State of the work

`README.md` has the overview by stage, the checkpoint notes in `checkpoints/` say what was reached
at each, and `MAP.md` lists the main theorems by topic. The state in the first half of
December is in `HISTORY.md`, Section 5.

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

- No axiom is required, kept, dropped, wanted or chosen (ruling 46; plan rule 41): versions stand
  side by side, with a verdict table and characterisations. The user has had to repeat this many
  times; do not make them repeat it again.
- Defects with a proper repair (the user, 15 December 2026: "in similar cases, always repair
  things properly immediately without asking"): a drafting slip, a statement that holds only
  emptily by mistake, a missing hypothesis that the plan or a ruling already settles, and the like
  are repaired at once and reported afterwards; ask only where the repair is a genuine choice that
  no rule, ruling or the plan settles.
- `notes/normative-parameters.md` (the user, 10 December 2026): whenever a theorem, or a result
  on paper, proves a functional form that leaves a parameter, a function or another normative
  choice free, update its row in the same commit, naming the theorem and its status.
- Never touch `responsibility_theory`; the live copy of the library is `Responsibility/` here
  (plan Section 8.6). Build it with `lake build Responsibility`, one Lean process at a time.
- Run the citation check as `python3 scripts/check_cites.py --lib SafeAgents --lib Trial`: the
  notes cite namespaces of trial files (`SafeAgents.CIRL`, `SafeAgents.Mind`, …), which an index
  of `SafeAgents` alone reports as unknown (20 false problems on 14 December 2026).
- Commit Lean changes only through `scripts/gate.sh` (full build, `Trial`, `Audit`, textual
  audit): `scripts/gate.sh && git add … && git commit …`. A pushed commit once broke the build
  because `&&` after a pipeline without `pipefail` always succeeds.
- Single files: `scripts/check.sh <file>` after building its imports.
- Do not fix a formula or a decision the user has left open; write it as "Open" and ask. Private
  material (unpublished papers, the user's drafts) goes only to the private repository.
- The code base recommends nothing on normative grounds, at most on technical ones (ruling 119); no
  text calls a version better or preferred.
- Docstrings name the role of every argument (ruling 102); `scripts/check_argdocs.py` lists what is
  missing.
- `SafeAgents/Core/` is frozen (ruling 96). Never `lake update`, never `lake clean`.
- Pull requests only at checkpoints, and only when the user asks.
- No model identifiers in repository files; British spelling; brief and precise text.
- The user, 10 December 2026: "when you resume, make sure you always push and keep the HANDOVER.md
  up to date frequently so that a different account can take over at any time." So: commit and push
  after every unit of work, in both repositories, and at least every 15 minutes during work (ruling
  113); write the state of a running task into this file (and, for private work, into a
  `PROGRESS.md` beside it) before starting anything long; never leave results only in a session. A
  background agent of one account cannot be resumed by another: its brief and its progress file must
  suffice to start a new one.
