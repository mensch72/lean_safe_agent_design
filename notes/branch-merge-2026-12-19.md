# The merge of 19 December 2026: two branches into `main`

*19 December 2026. Both repositories now have one working branch, `main` (ruling 114).*

## What happened

From 12 December 2026, 18:44 UTC, two sessions worked on separate branches. The session on
`ccr-bf0cd22b-nf1891` took over the work of `claude/focused-albattani-qeqytd` at that commit
(public `214e398`, private `ad09079`), passed Checkpoint 2 (14 December, ruling 96) and went on
into Phase A of Stage 3 (rulings 50 to 113; last commit public `3728890`, private `5ba21bb`). The
session on `claude/focused-albattani-qeqytd` was stopped by the weekly usage limit from 12
December, 19:25 UTC, to 18 December, 10:00 UTC; it then resumed by its hourly check-in, without
knowing of the other branch, and redid Stage 2 tasks on its own branch until 19 December, 07:33
UTC (public 59 commits, last `5f51507`; private 92 commits, last `5077e2e`).

## How the branches were merged

- **Public.** `main` is a merge commit with both branches as parents. Its tree is the tree of
  `ccr-bf0cd22b-nf1891` (the approved checkpoint, the frozen core and everything after it), plus
  this note, ruling 114 and the HANDOVER entry. Nothing of the other branch's content enters the
  tree: every item of it is listed below, with where it now stands. Its files stay in the history
  (`git show 5f51507:<path>`).
- **Private.** The private repository is merged the same way into its `main`, keeping the
  content of both branches (details in `HANDOVER.md`).
- Neither old branch is deleted.

## The items of `claude/focused-albattani-qeqytd` (public), 18 and 19 December 2026

| Item (commit) | On `main` | Where it stands |
|---|---|---|
| Tasks 2.9, 2.13: `Trial/Levels/Hierarchy.lean`, `Entity.lean`, `MacroWeight.lean` (`d82b7dc`) | no | superseded: tasks 2.9 and 2.13 done on 13 December (`Trial/Levels/`) |
| Task 2.3: `Trial/Resp/` (`e62da8c`) | no | superseded: done on 13 December (`Trial/Resp/`) |
| Tasks 2.5, 2.6, 2.10: `Trial/Mind/Belief.lean`, `Code.lean`, `Embedded.lean`, `Open.lean` (`d6b4bb4`, `744286e`) | no | superseded: done on `main` (`Trial/Mind/`, a different and larger `Belief.lean`) |
| Task 2.11: `Trial/Measurable/Signatures.lean` (`339a92b`, `6e635d5`) | no | superseded: done on 14 December (ruling 87; `Trial/Measurable/`) |
| Task 2.15, model revision at one blind spot: `Trial/Levels/Revision.lean` (1589 lines, all proved), `notes/model-revision.md` (`013e3db`, `b89e463`, `0d8b531`) | yes, ported on 19 December 2026 | `Trial/Levels/Revision.lean` (statements and proofs unchanged; `LegalAtDraws` renamed to `IsPolicyAtDraws`, ruling 61; docstrings of ruling 102; wording of ruling 65) and `notes/model-revision.md`; questions D25 and D26; plan task 2.15, Done. Tasks 2.7 and 2.15 had been put off by the user at Checkpoint 2 (ruling 77); the user asked on 19 December 2026 for the original work to be contributed |
| Task 2.4: `Trial/Mind/Assist.lean`, `AssistOpen.lean`, `notes/assistance.md` (`00c0039`, `e9f2213`, `19fb59a`) | no | superseded: done on 14 December (ruling 86; `Trial/CIRL/`, `notes/assistance-games.md`) |
| Task 2.7, active inference: `Trial/Mind/Inference.lean`, `InferenceOpen.lean`, `notes/active-inference.md` (`00c0039`, `e9f2213`, `19fb59a`) | yes, ported to any updating rule on 19 December 2026 | `Trial/Mind/Inference.lean` and `InferenceOpen.lean` written anew on `main`'s `Trial/Mind/Belief.lean`, with the updating rule as a parameter (ruling 54); `notes/active-inference.md` (specification, review, result); questions C38 to C40 (the earlier I1, I2 and a new one); plan task 2.7, Done |
| Task 2.17, the remedy: `Trial/Eval/Layers.lean`, `Trial/Examples/GridLayers.lean` (`73d3a54`, `939c408`) | no | superseded: remedy done on 14 December (`Trial/Examples/EvalRemedy.lean`, in the core by ruling 76); the other branch's measurements (a check by a mask of keys, 38 s to 7 s) are in its `notes/design-examples.md`, Section 9 |
| Claims audit of its Checkpoint 2 draft (`066901d`) | no | concerns that branch's files only |
| Task 2.19 (b): `Trial/Power/Parallel.lean`, the parallel product (`cd00699`, `9aba5b7`) | no | superseded: (b) to (d) done on 13 December (`notes/parallel-evolution.md`; the product in `SafeAgents/Models/Domains/Parallel/`, trials in `Trial/Parallel/`) |
| `par_split`: false without the profiles on the menu (`Trial/Power/ParallelCounter.lean`), then proved with them (`Trial/Power/ParallelSplit.lean`, 783 lines) (`7132733`, `c39bd63`) | no | for that branch's product; `main` has its own finding on actions off the menu (`Trial/Parallel/OffMenu.lean`). Two general lemmas of the proof may still serve the core: the path law is the same for every fuel at least the rank (under `WF` and a policy on the menu), and binds of independent measures commute (commutative scalars) |
| Task 2.18, the batch move (`4ee6bd6`), with layer rules in `scripts/check_sources.py` (check 4) | no | superseded: done on 14 December, to the same layout; the layer rules are not on `main` (a candidate) |
| Checkpoint 2 note (`5a1edc1`) and its addendum | no | superseded: Checkpoint 2 was passed on 14 December (`checkpoints/CHECKPOINT-2.md` of `main`) |

