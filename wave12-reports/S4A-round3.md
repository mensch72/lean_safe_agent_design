# S4A, round 3: the library's theorems on the variants 0 to 4, applied to models (task 4.2)
Branch `wave12-a`. The agent stopped at a usage limit; the session lead finished the last file,
ran the checks and wrote this report. Files: `Trial/Resp/Apply*.lean` (12). Nothing of
`Responsibility/` is copied or changed; every theorem names its measure (C4 stays open).
## Setting
`viewRb R G opened π x₀ ε Gr q`, `viewRf …`: the library's backward and forward responsibility of
the measure `R` in the tree view of `G` from `x₀` (`Apply.lean`; for review). Hypotheses: `G.WF`,
`π.IsPolicy`, and the label condition `NoAbsentMindedness` where the library asks `GTree.WF`.
## Proved, by library axiom or theorem
- `Apply.lean`: values in [0, 1]: `viewRf_mem_lbods`, `_quwods`, `_odquws`, `_odquwns`,
  `viewRb_mem_clbodm`; `viewRb ≥ 0` for variant 1 and for minimax measures; the transfer of (GSM),
  (BIL), (FIU), (MBF): `view_GSM`, `view_BIL`, `view_FIU`, `view_MBF`.
- `ApplyVariants.lean`: `groupMonotone_variants` (0, 1); `luck_variants` (0 to 4: luck after the
  last decision does not count); `forward_of_label_*` (2, 3, 4); `realised_*` (1, 2, 4).
- `ApplyPlay.lean`: `viewRb_eq_zero_of_no_decision` (0 to 4: no responsibility without an own
  decision move in the play).
- `ApplySafe.lean`: `view_NUR`; `avoidable_quwods` (2), `avoidable_odquwns` (4): a group has a pure
  profile under which the plays for which it is responsible have probability 0.
- `ApplyVoid.lean`: on models without uncertainty (`NoUncertainty`, for review): `noVoid_clbodm`
  (0), `noVoid_odquws` (3); `viewRb_lbods_allAgents` (1: all deciding movers together bear exactly
  1); `viewRb_lbods_le_odquws` (variant 1 at most variant 3, for a group that decides alone).
- `ApplyGroups.lean`: `subadditive_odquws` (3), `additive_clbodm` (0, disjoint groups);
  `viewRb_lbods_mem_of_noUncertainty` (1: in [0, 1] without uncertainty).
- `ApplyReading.lean`: **the reading in the model**: `viewRf_odquws_isGreatest_closed`: the forward
  responsibility of variant 3 at a label is the greatest difference of two conditional
  probabilities of the outcome set in the closed model that a change of the group's choices makes.
- `ApplyNode.lean`: `exists_node_of_possible`: every possible draw of a decision move is a node of
  the view (the converse of `nodeProb_treeView`, for decision draws; open in round 2).
  `ApplyReach.lean`: the tools for conditional probabilities at a node.
- `ApplyDominant.lean`: `noBlame_of_dominant_odquws` (3), `noBlame_of_dominant_odquwns` (4): no
  responsibility along a plan that is dominant at each own decision (`DominantAlong`, for review).
- `ApplyCheck.lean`: `OneChoice`, a model on which the variants 0 to 4 are computed by the kernel:
  1 for the bad play, 0 for the good one (`values_bad`, `values_good`), in accord with the theorems.
## Disproved, with the repair (`ApplyRecall.lean`)
- `CompleteInformationCounts` is false (`not_CompleteInformationCounts`): `CompleteInformation` of
  `Recall.lean` (the label determines the history) does not give the library's complete
  information: a mover may not tell apart two draws after one history.
- repair, proved: `label_unique_of_completeInformation`, from `CompleteInformationAtDraws` (for
  review), which is stronger than `CompleteInformation`.
## Open
Perfect group recall in the library's sense from `PerfectGroupRecall` (no theorem used here needs
it); the reading in the model for the variants 0, 2 and 4, backward; the library's working main
measure (second by the plan's default); positive results on voids with uncertainty.
## Checks
- the twelve modules build, 0 errors, no `sorry`; `#print axioms` of ten main results (among them
  `view_NUR`, `noVoid_odquws`, `viewRf_odquws_isGreatest_closed`, `noBlame_of_dominant_odquws`):
  `[propext, Classical.choice, Quot.sound]`. `check_argdocs.py`: 0 arguments without an entry.
- `ApplyDominant.lean` needs `Responsibility.Results.Sweep12L` (many library modules): the gate
  must build it. Not checked: a full build of the branch with these files.
## To merge
Twelve modules `Trial.Resp.Apply*`; `Trial/README.md`: one row per file, text as above. `NAMES.md`:
`viewRb`, `viewRf`, `NoUncertainty`, `CompleteInformationAtDraws`, `DominantAlong`.
