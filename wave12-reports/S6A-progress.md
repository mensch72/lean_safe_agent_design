# S6A progress

- Round 1 finished: `macroForm_weight` and `macroForm_wf` (report `wave12-reports/S6A-round1.md`).
- Round 2, in progress: the exactness theorem of task 6.2 for policies over options. Proved, no
  `sorry`: `linValueRepl_macro_options` (drawn options, `HierarchyOptionsExact.lean`), from
  `linValue_optionForm` (the recursion over exits is the value of the induced behaviour,
  `HierarchyOptionsValue.lean`); the option form is well-formed, the behaviour is a policy and a
  profile (`HierarchyOptionsWF.lean`); criteria for the hypotheses and the case of one option
  (`HierarchyOptionsCells.lean`). Definitions: `HierarchyOptions.lean`.
- Next: the hypotheses on `BldgExample` with a policy that changes the option and a metric that
  collects inside the stretches (`HierarchyOptionsEx.lean`); the variant with the option written
  into a memory by `EventGameForm.augment` (`HierarchyOptionsMem.lean`); the report.
