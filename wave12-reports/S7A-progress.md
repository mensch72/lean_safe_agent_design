# S7A progress (wave 12, Group B, task 2.11, Stage 7)

Round 1.

## Done (leancheck 0 errors)
- `restLaw_expWait`, `raceKernel_eq_race` (and the auxiliary `expWait_Ici`): proved in
  `Trial/Measurable/ProofsClock.lean` (imports `Trial.Measurable.Clock`).

## In progress
- DONE `measurable_cons` (ProofsCons.lean), DONE `WaitLaw.isProbabilityMeasure_toMeasure`
  (ProofsFamily.lean, imports ProofsClock and Stated); 6 `sorry` left in Stated.lean. Was:
  lemmas on the σ-algebra of a `Sigma` type; being checked.
- The proved statements are deleted from `Trial/Measurable/Stated.lean` (to be re-checked).

## Next, in this order
1. `WaitLaw.isProbabilityMeasure_toMeasure` (new file `ProofsFamily.lean`; the definitions
   `WaitPiece.toMeasure`, `seqMeasure`, `WaitLaw.toMeasure` stay in `Stated.lean`, so that file
   would import `Stated.lean`; or move the definitions).
2. `isProbabilityMeasure_moveLaw`, `stepAt_le_one`, `pathLaw_isProb` (needs `measurable_cons`).
3. `measurable_linValue`, `pathLaw_toKernelForm` (E6), `WaitLaw.laplaceWeight_toMeasure`.
