# S6A progress (round 1)

- Done: `macroForm_weight` is proved as `macroForm_weight'` in
  `Trial/Levels/HierarchyWeight.lean` (leancheck: 0 errors, 0 warnings). The hypothesis `hnone`
  is not used.
- Done: `macroForm_wf` is proved as `macroForm_wf'` in `Trial/Levels/HierarchyWF.lean`
  (leancheck: 0 errors, 0 warnings; imports `Trial.Levels.HierarchyWeight`). The instance
  `[DecidablePred (WaitWF.WF : D → Prop)]` of the statement is not used.
- In progress: delete the two `sorry` statements from `Trial/Levels/Hierarchy.lean` in one edit,
  with a pointer to the two files; rename the primed theorems to the original names (headers
  already name them so); rebuild `Trial.Levels.Hierarchy`, `Trial.Levels.HierarchyWeight`,
  `Trial.Levels.HierarchyWF` and `Trial.Levels.Entity` (the only other importer of `Hierarchy`).
- Next: the report `wave12-reports/S6A-round1.md`; then, if time remains, the statement of the
  exactness theorem of Stage 6 for macro models (plan task 6.2).
