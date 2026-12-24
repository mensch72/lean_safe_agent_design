# S3TK, round 3: `InvariantGeneratorScale` proved; corollaries without Q2; what remains

Branch `wave12-a`. The named hypotheses in `Classical.lean` and the trial file are unchanged.

## Items
- **proved** `invariantGeneratorScale_holds` (`SafeAgents/Axiomatics/ClassicalProofsScale.lean`):
  the statement of the trial claim `InvariantGeneratorScale`, unfolded verbatim. The `def` was
  not copied, to avoid a clash of names with `Trial/Power/Axioms/FirstTheorems.lean` (new
  rule); checked in a scratch file importing both:
  `example : SafeAgents.InvariantGeneratorScale := SafeAgents.invariantGeneratorScale_holds`
  compiles. To move: put the `def` (with its docstring) into the library and delete the trial
  copy; the proof needs no change.
- The claim is on `(0, 1]` with factors in `(0, 1)`, so `invariantGeneratorShift_holds` (whole
  line) does not give it; the chain was repeated on the half-line (`x = e^{-s}`, `s ≥ 0`). All
  proved, same file: `exists_nat_div_of_pos_rat`, `halfline_additive_linear` (monotone Cauchy
  on `[0, ∞)`), `halfline_two_weights`, `halfline_shift_ratio`, `halfline_cauchy_twisted`,
  `halfline_shift_forms` (Q2 on `[0, ∞)` for shifts `e > 0`: `a x + b`, `a e^{r x} + b` or
  `-a e^{-r x} + b` there). Continuity is not used.
- **proved** five corollaries without `InvariantGeneratorShift`
  (`SafeAgents/Power/Axioms/UncondQ2.lean`; theorems of `FirstL.lean` applied to
  `invariantGeneratorShift_holds`; Q1 for lotteries stays): `firstL_generator_uncond` (no
  named hypothesis left), `firstL_forms_pos_uncond`, `firstL_forms_uncond`,
  `firstL_forms_RA_uncond`, `firstL_forms_T4_uncond`.
- **not done** corollaries for the trial theorems taking `InvariantGeneratorScale`
  (`not_firstTheoremIP_of`, `not_firstTheoremIP` in `Trial/Power/Axioms/FirstIPVerdict.lean`,
  `not_firstTheoremIP'` in `FirstIPVerdictUncond.lean`): their `hQ2` can now be discharged.

## Which named hypotheses remain (grep over `SafeAgents/`, binders and `… →` in claims)
Q2 and Q3 are proved; only Q1 remains: `QuasiArithRepSeq` (S; 31 files, 83 occurrences) and
`QuasiArithRepLottery` (L; 27 files, 88 occurrences). Of the 29 files whose theorems or claims
carry `AdditiveOuter` or `InvariantGeneratorShift` (75 and 21 occurrences):
- none remains (unconditional once Q2/Q3 are applied): `FirstIP.lean`, `Axiomatics/Steps.lean`
  (theorems with Q3 only), and in `FirstL.lean`/`FirstLCore.lean` the theorems
  `firstL_generator`, `generator` (Q2 only);
- S remains: `FirstPRoundSum`, `FirstPRoundMean`, `FirstIP7S`, `FirstTSC`, `FirstP`;
- L remains: `FirstL`, `FirstLCore` (the `forms*` theorems), `SMFirstGAC`, `I6VerdictsClaim`,
  `LevelCEndClaims`;
- S and L remain: `SMFirstPMean`, `SMFirstPOne`, `SMFirstPSumModel`, `SMFirstPWScale`,
  `SMIPC01`, `SMEvChainReal`, `SMFirstLGadget`, `SMInstForms`, `FirstLRound`, and the claim
  files `SMFirstLEvClaim`, `SMFirstPMeanClaim`, `SMFirstPOneClaim`, `SMFirstPWScaleClaim`,
  `SMFirstPSumClaim`, `SMFirstTEvClaim`, `SMIPC01Claim`, `SMIPC01LogClaim`.
The list is by file, from `grep -E`; it was not checked theorem by theorem.

## Checks
- `leancheck SafeAgents/Axiomatics/ClassicalProofsScale.lean: rc=0 errors=0 warnings=0`
- `leancheck SafeAgents/Power/Axioms/UncondQ2.lean: rc=0 errors=0 warnings=0`
- `lake build SafeAgents.Axiomatics.ClassicalProofsScale SafeAgents.Power.Axioms.UncondQ2`:
  completed successfully (18341 jobs).
- `'SafeAgents.invariantGeneratorScale_holds' depends on axioms: [propext, Classical.choice,
  Quot.sound]`; the same for `SafeAgents.firstL_forms_uncond`.
- New names were grepped for clashes in `SafeAgents` and `Trial` before use (none).

## To merge
- New files: `SafeAgents/Axiomatics/ClassicalProofsScale.lean` (about 375 lines),
  `SafeAgents/Power/Axioms/UncondQ2.lean` (about 130 lines). Import lines:
  `import SafeAgents.Axiomatics.ClassicalProofsScale` (`SafeAgents.lean`),
  `import SafeAgents.Power.Axioms.UncondQ2` (`SafeAgents/Power.lean`).
- No new definition that carries meaning. `NAMES.md` rows: the eight theorems of
  `ClassicalProofsScale.lean` and the five `_uncond` theorems of `UncondQ2.lean`.
- `Trial/README.md`: `InvariantGeneratorScale` is proved (`invariantGeneratorScale_holds`).

## For the user's review
- `InvariantGeneratorScale` was excluded as a named hypothesis because it is stronger than its
  sources (rule 8a); it is now a theorem, so results may use it freely.
- Both invariance results hold without continuity of the generator.

## Next round (proposal)
Unconditional forms of the trial verdicts that take `InvariantGeneratorScale`; a theorem-by-
theorem table of remaining hypotheses; Q1 stays out of scope.
