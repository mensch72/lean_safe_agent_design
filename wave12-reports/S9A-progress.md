# S9A progress (round 1)

Done (compiled, committed):
- `Trial/Aspiration/SetValuedSplit.lean` (new): `convexHull_subset_mix`, `SetSpec.exists_drawSplit`,
  `exists_actSplit`, `exists_landSplit` proved, statements unchanged; helpers
  `exists_expect_eq_of_mem_setSum` (merging by convexity), `setSum_singleton`, `setSum_map`,
  `convexHull_subset_mix_of_any` (no hypothesis on the sets).
- `Trial/Aspiration/SetValued.lean`: the five `sorry` statements deleted (0 `sorry` left).
- `Trial/Aspiration/Rule.lean`: the section of the guarantee deleted (0 `sorry` left).
- `Trial/Aspiration/RuleGuarantee.lean` (new): `feas_eq_values_hist` proved, `guarantee` with its
  proof, statements unchanged; helpers `hist_value_eq`, `hist_value_mem_feas`, `hist_value_congr`,
  `exists_hist_value_eq`.
- `Trial/Aspiration/RuleExists.lean`: `exists_rule` proved, statement unchanged.  It is true for an
  unintended reason: labels `Set V` can code the histories (`exists_rule_of_meets`).
- `Trial/Aspiration/RulePropagates.lean` (new): the notions `AspRule.Reached`, `PropagatesFrom`
  (weak reading), `PropagatesAt` (strong reading), and the intended statement
  `ExistsPropagatingRule` (closed `def`).
- `Trial/Aspiration/RuleCounter.lean` (new): `not_existsPropagatingRule` (the hidden coin).
- `Trial/Aspiration/RuleRepair.lean` (new): the repairs `exists_rule_of_sharedDrawsAgree` (general),
  `exists_rule_of_sourceDetermined` and `exists_rule_sourceLabel`, proved; the rule writes point
  aspirations only.
- `Trial/Aspiration/SetValuedMarkov.lean`, `SetValuedJoint.lean` (new), `SetValuedLemma1.lean`:
  `SetSpec.feas_eq_convexHull_pure` (Lemma 1) proved, statement unchanged; on the way
  `SetSpec.feas_eq_values_markov` (one memoryless state policy reaches every feasible value).
- `Trial/Aspiration/SetValuedCounter.lean` (new): Lemma 1 fails without `SourceDetermined`
  (`HiddenCoin.feas_ne_convexHull_pure`) and with a negative factor
  (`SignedFactor.feas_ne_convexHull_pure`).

No `sorry` is left in `Trial/Aspiration/`.  Report: `wave12-reports/S9A-round1.md`.
