# S3TK, round 2: corollaries without Q3; Q2 (`InvariantGeneratorShift`) proved

Branch `wave12-a`. The named hypotheses in `Classical.lean` are unchanged (rule 8a).

## Items
- **proved** five corollaries without `AdditiveOuter` (`SafeAgents/Power/Axioms/UncondQ3.lean`,
  each a library theorem applied to `additiveOuter_holds`; Q1 stays an argument):
  `logMeanForm_uncond`, `logSumForm_uncond`, `weightedForm_uncond`, `separable_of_C01_uncond`,
  `firstTheoremPRoundSum_uncond`. Docstrings now list every argument singly (ruling 102).
- **proved** `invariantGeneratorShift_holds : InvariantGeneratorShift`
  (`SafeAgents/Axiomatics/ClassicalProofsShift.lean`). The whole chain compiled; nothing of it
  remains open. The lemmas of the chain, all proved, same file:
  1. `shift_two_weights`: the hypothesis of Q2 for tuples of `p` copies of one entry and `q` of
     another (`Fin.append`, `Fin.sum_univ_add`);
  2. `ratio_eq_of_nat_cuts`: positive ratios with the same cuts `m / k` are equal;
  3. `shift_ratio`: for `a < c`, all `b`, all `d` (any sign):
     `(f (b + d) - f (a + d)) * (f c - f a) = (f b - f a) * (f (c + d) - f (a + d))`;
  4. `cauchy_twisted`: a strictly increasing `g` with `g 0 = 0` and
     `g (x + y) = g x + g y + k * g x * g y` is `g 1 * x` (`k = 0`), or `1 + k g x = e^{r x}`
     (`k > 0`), or `1 + k g x = e^{-r x}` (`k < 0`), `r > 0` (uses
     `additive_strictMono_linear` on `± log (1 + k g)`);
  5. the theorem, with `g x = f x - f 0`, `k = ((f 2 - f 1) - (f 1 - f 0)) / (f 1 - f 0)^2`.
- **finding** the proof does not use the continuity of `f` (strict monotonicity and the shift
  hypothesis for all `n` suffice); the route differs from the round-1 sketch (no Jensen lemma,
  no perturbation: rational cuts of ratios of differences instead).
- **open** the trial claim `InvariantGeneratorScale` (`Trial/Power/Axioms/FirstTheorems.lean`):
  not started (statement not yet read); expected from `invariantGeneratorShift_holds` by
  `x = e^t`, or directly by the same chain with products for sums.
- **open** corollaries without `InvariantGeneratorShift`: none written; the theorems taking
  it are the closed claims of `SMFirstLEvClaim.lean` (six statements) and their proofs; list
  to be completed by `grep -rln InvariantGeneratorShift` next round.

## Checks
- `leancheck SafeAgents/Power/Axioms/UncondQ3.lean: rc=0 errors=0 warnings=0`
- `leancheck SafeAgents/Axiomatics/ClassicalProofsShift.lean: rc=0 errors=0 warnings=0`
- `lake build SafeAgents.Axiomatics.ClassicalProofsShift SafeAgents.Power.Axioms.UncondQ3`:
  completed successfully (18409 jobs).
- `'SafeAgents.invariantGeneratorShift_holds' depends on axioms: [propext, Classical.choice,
  Quot.sound]`. `#print axioms` was not run on the five corollaries (one-line applications
  of theorems already in the library and of `additiveOuter_holds`).

## To merge
- New files: `SafeAgents/Axiomatics/ClassicalProofsShift.lean` (about 245 lines),
  `SafeAgents/Power/Axioms/UncondQ3.lean` (about 125 lines). Import lines:
  `import SafeAgents.Axiomatics.ClassicalProofsShift` (`SafeAgents.lean`),
  `import SafeAgents.Power.Axioms.UncondQ3` (`SafeAgents/Power.lean`).
- No moves, no trial copies to remove, no new definition that carries meaning.
- `NAMES.md` rows: `invariantGeneratorShift_holds` (Q2 proved), `shift_two_weights`,
  `ratio_eq_of_nat_cuts`, `shift_ratio`, `cauchy_twisted`, and the five `_uncond` theorems.
- `DECISIONS.md`/notes: Q2 and Q3 are proved in the library; only Q1 (`QuasiArithRepSeq`,
  `QuasiArithRepLottery`) remains a classical hypothesis not proved here.

## For the user's review
- Q2 holds without continuity; the docstring of `InvariantGeneratorShift` could say so, and a
  variant of the hypothesis without `Continuous f` would be a (slightly) stronger statement.
- As in round 1: keep both forms (with the hypothesis and `_uncond`) or drop the arguments.

## Next round
`InvariantGeneratorScale` (copy rule); the list and the main corollaries without
`InvariantGeneratorShift` (`UncondQ2.lean`).
