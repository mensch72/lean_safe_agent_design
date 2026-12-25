# S6A progress

- Round 1 finished: `macroForm_weight` and `macroForm_wf` are proved under their original names in
  `Trial/Levels/HierarchyWeight.lean` and `Trial/Levels/HierarchyWF.lean`; `Hierarchy.lean` has no
  `sorry`. Report: `wave12-reports/S6A-round1.md`.
- Round 2, in progress: the exactness theorem of task 6.2 for policies over options.
  `Trial/Levels/HierarchyOptions.lean` has the definitions (`optionForm`, `MacroSpec.behaviour`,
  `InputsAgree`) and the statement `linValueRepl_macro_options` (with `sorry`).
- Next: the recursion over exits (`optionsValue`); proof in two steps (coarse value = recursion;
  recursion = value of the behaviour, by rank induction); then the hypotheses on `BldgExample`;
  then the variant with the option drawn at the landing (memory without extra moves).
