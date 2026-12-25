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
- `Trial/Aspiration/RulePropagates.lean` (new): the intended statement `ExistsPropagatingRule`
  (closed `def`), the notions `AspRule.Reached`, `KeepsInside`, `PropagatesAt`; the repairs
  `exists_rule_of_sourceDetermined` and `exists_rule_sourceLabel` proved.
- `Trial/Aspiration/RuleCounter.lean` (new): `not_existsPropagatingRule` (the hidden coin).

- `Trial/Aspiration/SetValuedMarkov.lean`, `SetValuedJoint.lean` (new), `SetValuedLemma1.lean`:
  `SetSpec.feas_eq_convexHull_pure` (Lemma 1) proved, statement unchanged; on the way
  `SetSpec.feas_eq_values_markov` (one memoryless state policy reaches every feasible value).

No `sorry` is left in `Trial/Aspiration/`.

Next step: counter-models for the hypotheses `SourceDetermined` and `0 ≤ κ` of Lemma 1
(`Trial/Aspiration/SetValuedCounter.lean`); then the report `wave12-reports/S9A-round1.md`.
