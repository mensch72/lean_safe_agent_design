# S3BG progress (round 1)

Task: one worked example over ℚ on the Round domain with exact numbers (Checkpoint 3).

- Done: `Trial/Examples/PowerCount.lean` (count-level definitions `countPower`,
  `countAggregate`, `countLongTerm` with congruence lemmas; leancheck 0 errors; built).
- In progress: `Trial/Examples/PowerRound.lean` (the model: 2 humans, 1 robot, 3 rounds,
  8 states; the table of GAC values agrees with an independent computation in exact fractions).
- Next: kernel proofs of the GAC table through `gac_eq_table`, then `X_h` for ζ = 1, 2, `Y`,
  `W`; then `model.WF`.
