# S6A, round 1: the two open statements of the hierarchies of models (task 2.9; Stage 6)
Both statements are proved, unchanged. The agent was cut off by a usage limit after the proofs;
the final renaming, the checks and this report were done by the leading session.
For `Trial.lean`: `import Trial.Levels.HierarchyWeight`, `import Trial.Levels.HierarchyWF`.
## Items
- **proved** `macroForm_wf` (`Trial/Levels/HierarchyWF.lean`): the macro form satisfies
  `EventGameForm.WF`, under the hypotheses of the statement (with `hlive`, without which it fails:
  `LiveExample.not_wf`). Lemmas: `elimKernelL_isProb`, `elimDurL_charges`, `condHold_wf`,
  `macroForm_pre_charges`.
- **proved** `macroForm_weight` (`Trial/Levels/HierarchyWeight.lean`): the weighted closed kernel
  of the macro form is the mixture of the lumped exit kernels of the weighted fine kernel. The
  step for one option is `macroForm_weight_option`; the lemmas on landing weights are
  `Meas.landWeight_*`, `elimDur_landWeight`, `exitDurL_landWeight`, `condHold_weight`.
- Nothing disproved; no new definition that carries meaning. No `sorry` is left in `Trial/Levels/`.
- **open, not started**: the exactness theorem of Stage 6 for macro models (plan, Stage 6, first
  task).
## Moves
- The two `sorry` statements left `Trial/Levels/Hierarchy.lean` (2738 lines before, 2659 now) for
  the two files above, under their original names. `Hierarchy.lean` points to the new files in its
  header and at the two places. Nothing else in the repository used the two statements.
- **Rename**: `macroForm_weight'` and `macroForm_wf'`, on `main` since batches 1 and 5, are now
  `macroForm_weight` and `macroForm_wf`. The three files `Hierarchy*.lean` must be merged together
  (`main` still has the two `sorry` statements under these names). On `main` the primed name occurs
  in `DECISIONS.md` (3498), `HANDOVER.md` (86), `Trial/README.md` (134), `two-level-models.md` (604).
## Checks
- Unchanged statements: the texts are equal up to white space, and Lean derives each original
  statement, in its original variable context, from the moved theorem (scratch file: 0 errors).
- `leancheck`, each rc=0 errors=0 warnings=0: `Hierarchy.lean` (169 s with waiting for a slot),
  `HierarchyWeight.lean` (9 s), `HierarchyWF.lean` (7 s).
- `lake build` of `Trial.Levels.HierarchyWF`, `Trial.Levels.Entity` and `Trial.Levels.Revision`
  (all modules that import `Hierarchy`): completed successfully.
- `#print axioms` of `macroForm_wf` and `macroForm_weight`:
  `[propext, Classical.choice, Quot.sound]`.
## Points for review
- `macroForm_weight` does not use its hypothesis `hnone` (`δ noWait = 1`); the statement is kept as
  reviewed, and its docstring says so. A stronger form without `hnone` would have the same proof.
## Proposed rows
- `NAMES.md`: `macroForm_wf`, `macroForm_weight` | proved | files as above.
- `Trial/README.md`: `Levels/HierarchyWeight.lean`, `Levels/HierarchyWF.lean`: the proofs of the
  weighted macro form and of its well-formedness; `Levels/Hierarchy.lean` has no `sorry`.
- `notes/two-level-models.md`: the test of L7 is proved in general (`macroForm_wf`).
## Next round
The exactness theorem of Stage 6 for macro models: state it, then prove it.
