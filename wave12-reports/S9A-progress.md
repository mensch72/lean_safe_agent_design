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

Open (statement unchanged, `sorry`):
- `Trial/Aspiration/RuleExists.lean`: `exists_rule`.  Obstacle: the rule's law `r.pol ℓ e y` reads
  the label and `(e, y)` but not the source `x`, while `ActSplit` depends on `x`.
- `Trial/Aspiration/SetValuedLemma1.lean`: `SetSpec.feas_eq_convexHull_pure` (Lemma 1).

Next step: decide `exists_rule` (true or false as stated), with a repair beside it; then Lemma 1.
