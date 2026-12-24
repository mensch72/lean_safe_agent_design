# S6A progress (round 1)

- Done: `macroForm_weight` is proved as `macroForm_weight'` in
  `Trial/Levels/HierarchyWeight.lean` (leancheck: 0 errors, 0 warnings). The hypothesis `hnone`
  is not used.
- In progress: `macroForm_wf`, to be proved as `macroForm_wf'` in `Trial/Levels/HierarchyWF.lean`
  (plan: the five easy clauses by unfolding; `land_prob` by induction on the fuel of
  `elimKernelL`; `hold_wf` by `rankFix_rel` on `exitDurL` and `hmix` for `condHold`).
- Next: at the end of the round delete the two `sorry` statements from
  `Trial/Levels/Hierarchy.lean`, rename the primed theorems to the original names, rebuild
  `Trial.Levels.Hierarchy`, `Trial.Levels.Entity` and the new modules. Then the exactness theorem
  of Stage 6 for macro models.
