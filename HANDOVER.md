# Handover

Everything a new session (possibly under another account) needs in order to continue. Keep this file
current and short: update it whenever the state changes, and push. What was done before, step by
step, is in `HISTORY.md`.

## Resume here (26 December 2026, 10:55 UTC)

- **State.** `main` is at merge batch 72 of wave 12 (GATE-OK, standard axioms only). The Stages 3 to
  5, 7 and 8 have closed checkpoints (`checkpoints/CHECKPOINT-3.md` to `CHECKPOINT-5.md`, `-7`,
  `-8`), and so have the Stages 6 and 9 on their criteria (`CHECKPOINT-6.md`, `-9`; of task 9.2
  set-valued elimination is not stated); the tasks 6.1 and 6.6 have two rounds each; of Stage 4 task
  4.2 is done for the variants 0 to 4 and 4.4 for metrics that read a model at its waypoints. Most
  definitions behind these results are in `Trial/` and wait for the user's review (review site, see
  "Next"). `Trial/MAP.md` says which module holds what and which definitions the 58 main theorems
  rest on.
- **Running**: three agents (A: topics 1 to 17, B: 18 to 27, C: 28 to 47) sort the 672 trial modules
  that no main theorem needs by kind (version, link, verdicts, needed, example, tools, covered,
  outdated, loose), brief `status/BRIEF.md` in the scratch folder, results `status/out-A.tsv` to
  `-C.tsv`; the result goes to `tools/map/kinds.tsv`, which the changed `tools/map/map.py` (main
  checkout, uncommitted) shows in the map, and what is covered, outdated or loose is then removed
  after a check (batch 74). Before that three agents compared the texts of the review site with the
  Lean code; all three reports are in (`check/report-A.md` to `-C.md` in the scratch folder `rev2/`
  and in the private `drafts/review/check/`), every finding was looked up in the code and confirmed,
  and the texts of all ten pages are corrected; the main session works on batch 73 (repeated
  definitions become one): 15 groups are joined in the main checkout (180 files, uncommitted), new
  shared file `Trial/Basics.lean`, `Trial/CoreSketch/` deleted; two full builds there showed three
  files to repair (a line break; the shared definitions `WholeAgg.groupPower`, `players`, `leastOf`
  and `IsLaw` now accept types of any universe), the third one is under way (`build-73f.log`). A
  script for batch 74 is ready (`t74.py` in the scratch folder: titles of 36 files without internal
  codes, remarks that still call things unproved, five trial files without a declaration). In work,
  too: a tool that moves what the main theorems of an approved review page need from `Trial/` to the
  library, cutting each file in two (`split/split.py` in the scratch folder; all ten pages together:
  3,328 declarations, 63,000 lines out of 290 files). The user will go through the review pages
  tonight (26 December) and asked at 09:30 UTC: "i can only do that tonight. keep working until then
  autonomously." So until then no questions. The ten review pages are now one private site with an
  overview (177 decisions behind the 58 main theorems, 18 of them put first: those that neither the
  note, nor the EMPO paper, nor a ruling settles), built from the dump of batch 72 and tested in a
  browser; it takes the place of the first page, under the same link, and keeps its answers. The
  user's review of the state came at 08:42 UTC. Its four concerns: the definitions that await review
  are the bottleneck; the trial layer is hard to navigate; the README and the generated files lag
  behind; the pace may cost depth. So the main session has stopped adding new theorems and
  consolidates. Done: README corrected; a fresh dump (1,287 modules, 25,657 declarations); the audit
  of the texts of batches 60 to 71 applied to the notes; a private review page for the user on the
  first package (the published metric, by axioms that name no goal: 123 definitions put into 30
  decisions, each with the other possible reading). Where the page is, how it is made and where the
  answers are: the private `drafts/review/README.md`. A map of `Trial/` (`Trial/MAP.md`, written by
  `tools/map/map.py`): 962 modules under 47 topics, each topic with its question, its main theorems
  and what to read first; 132 modules hold the 673 definitions that the 58 main theorems use
  (earlier entries say 53 theorems; that was a miscount); the map also lists 61 groups of
  definitions with the same body. The commit gate now asks for exactly one topic for every module.
  `Trial/README.md` is short now; its old table is the history `Trial/REGISTER.md` and is not
  continued. The checks of citations and of argument explanations now say when the dump they read is
  older than the Lean files; the dump is to be committed packed (`decls.json.gz`), and `summary.md`
  counts by folder instead of listing 17,000 lines; all three come with the new dump after batch 72.
  The paper part of audit 13 is applied to the private draft (91 pages). Batch 72 gives every
  argument in `Trial/` and in `SafeAgents/` (without the frozen core) its explanation. In work: the
  new dump, then the review pages.
- **Next, in this order.** (1) Read the user's answers on the review site (private
  `drafts/review/README.md`); an objection reopens the definition. (2) Definitions that stand twice
  in `Trial/` become one (batch 73; the section "Same definition, two names" of the map). (3)
  Definitions that the user has approved move from `Trial/` to the library, with their proofs. (4)
  Only then new theorems: a level for the present goal that is handed on from choice to choice
  (`notes/proposed-rule.md`, Section 4, "Well enough"), and the open points of that note.
- **Questions to the user** (rulings 115 and 117): only what the main session cannot decide; one at
  a time, in a question box, clear and self-contained, with pros, cons and a recommendation. Two
  decisions wait for an evening when the user has time: whether the section on axioms without goals
  joins the published note (private `drafts/note-goalfree/`), and whether the paper draft becomes
  one paper or several (private `drafts/paper-power/SPLIT.md`).
- **How the work is organised.** All work goes to `main` (ruling 114); the public branch
  `ccr-bf0cd22b-nf1891` is kept at the same commit by the scripts. There are two working copies: the
  main checkout `/home/user/lean_safe_agent_design`, where Lean files are changed and tried, and the
  worktree `/home/user/lsad-gate`, where a batch is assembled, passes the gate and is committed. The
  scripts for this are in the private folder `drafts/merge-tools/` (read `MERGE.md` there first;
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
  each step has given is in the entries of the merge batches 1 to 72 below. (The entries before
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
- **Status block of wave 12** (refreshed by `w12heartbeat` while agents keep backups in
  the private repository; at present there are none; stop it with `touch /tmp/w12heartbeat.stop`):

<!-- wave12-status:start -->
  Status at 26 December, 10:55 UTC (written by a script from the private progress commits):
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
  Lean build) writes the dump of all declarations, `tools/map/map.py` the map of `Trial/` from it.
  Both, and `scripts/check_argdocs.py`, are run again after every batch that changes many Lean
  files; the checks say when the dump is older than the files.

## 1. What this project is

A Lean 4 / Mathlib library (root namespace `SafeAgents`) giving one formal framework for human-power
metrics, steerability, responsibility, assistance games and world-model updating. Where to read:
`README.md` (what there is and how far it has come), `plan.md` (the governing document; Sections 1
to 4 first), `DECISIONS.md` (the rulings of the user and what was decided), `notes/README.md` (the
notes, by topic), `Trial/README.md` and `Trial/MAP.md` (the trial layer), `NAMES.md` (names).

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
on first use; the default build compiles nothing of them. `lake build Trial` compiles the 23 modules
of GameTheory that the trial bridge imports (about 30 s).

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
at each, and `Trial/MAP.md` lists the main theorems by topic. The state in the first half of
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
