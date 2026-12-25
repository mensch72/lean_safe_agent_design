# S6A progress

- Round 1 finished: `macroForm_weight` and `macroForm_wf` (report `wave12-reports/S6A-round1.md`).
- Round 2 finished: the macro model is exact for policies over its options, at every retained state
  (`linValueRepl_macro_options`) and on average (`linValueRepl_macro_mean`); files
  `Trial/Levels/HierarchyOptions*.lean`, no `sorry` (report `wave12-reports/S6A-round2.md`).
- Open, for a next round: the maximum over policies over options; the counts of task 6.2; one-sided
  bounds where neither `InputsAgree` nor `CellsKept` holds.
- Kernel evaluations on `BldgExample`: one option and one coarse state at a time, with the weights
  written out (`wDisc`); one evaluation over all of them exceeded 12 GB.
