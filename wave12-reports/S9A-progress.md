# S9A progress (round 1)

Done (compiled, committed):
- `Trial/Aspiration/SetValuedSplit.lean` (new): `convexHull_subset_mix`, `SetSpec.exists_drawSplit`,
  `exists_actSplit`, `exists_landSplit` proved, statements unchanged; helper
  `exists_expect_eq_of_mem_setSum` (merging by convexity), `setSum_singleton`, `setSum_map`,
  `convexHull_subset_mix_of_any` (no hypothesis on the sets).
- `Trial/Aspiration/SetValued.lean`: the five `sorry` statements deleted (0 `sorry` left).
- `Trial/Aspiration/SetValuedLemma1.lean` (new): `SetSpec.feas_eq_convexHull_pure`, statement
  unchanged, still `sorry` [open].

In progress / next:
- `Rule.lean`: `feas_eq_values_hist` (used by `guarantee`), `exists_rule` (see the round report:
  the rule's law reads the label and `(e, y)` but not the source `x`).
- Lemma 1.
