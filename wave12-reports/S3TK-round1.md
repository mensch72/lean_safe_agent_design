# S3TK, round 1: Q3 (`AdditiveOuter`) proved

Branch `wave12-a`. Round kept small at the session lead's instruction (Q3 only; Q2 is round 2).

## Items
- **proved** `additiveOuter_holds : AdditiveOuter` (`SafeAgents/Axiomatics/ClassicalProofs.lean`).
  The named hypothesis Q3 is a theorem; `Classical.lean` is unchanged (rule 8a). The multiple is
  `λ = G e · log 2`.
- **proved** `additive_strictMono_linear` (same file): for `g : ℝ → ℝ`, `StrictMono g` and
  `∀ s t, g (s + t) = g s + g t` give `0 < g 1 ∧ ∀ t, g t = g 1 * t`. Proof: `map_rat_smul` on the
  rationals, then a rational between `t` and `g t / g 1` contradicts monotonicity.
- **open** `InvariantGeneratorShift` (Q2) and the trial claim `InvariantGeneratorScale`: not
  started in Lean (round 2). Plan [by hand, a sketch]: (1) for fixed `d < 0` put
  `φ = f (· + d) ∘ f⁻¹` on the open interval `I = range f`; the hypothesis for all `n` says
  `∑ uᵢ < ∑ vᵢ → ∑ φ uᵢ < ∑ φ vᵢ` on `I`; with continuity this gives
  `u₁ + u₂ = v₁ + v₂ → φ u₁ + φ u₂ = φ v₁ + φ v₂` (Jensen), so `φ` is affine on `I`:
  `f (x + d) = α(d) f x + β(d)`, `α(d) > 0`; (2) the equation extends to all `d` (inverse and
  composition); `α` is multiplicative and measurable-free: `α (d + d') = α d · α d'`, continuous
  as a quotient of differences of `f`, so `α d = e^{r d}` (via `additive_strictMono_linear` or
  the continuous version on `log α`); (3) `r = 0` gives `f` additive up to a constant, hence
  affine; `r ≠ 0` gives `f x = a e^{r x} + b` by symmetry in `x`, `d`. Missing library lemma:
  none known in Mathlib for step (1) (Jensen-affine and continuous on an interval implies
  affine); to be proved, about 150 lines. Estimate for Q2: 400 to 600 lines, two files.
- **not done** unconditional corollaries (`SafeAgents/Power/Axioms/Uncond*.lean`): round 2 or 3.

## Library theorems whose hypothesis `AdditiveOuter` can now be discharged (not proved here)
Theorems taking `(hAO : AdditiveOuter)` directly: `logMeanForm` (`SMFirstPMean.lean`),
`weightedForm` (`SMFirstPWScale.lean`), `logSumForm` (`SMFirstPSumModel.lean`),
`logForm_filled`, `one_linear` (`SMFirstPOne.lean`), `separable_on_unit`, `separable_of_C01`
(`SMIPC01.lean`), `smEvRealisationFresh` (`SMEvChainReal.lean`), `forms` (`SMFirstLGadget.lean`).
Closed claims with `AdditiveOuter →` in the statement (142 occurrences in all, `grep -rn`):
files `SMFirstLEvClaim`, `SMFirstPMeanClaim`, `SMFirstPOneClaim`, `SMFirstPWScaleClaim`,
`SMFirstPSumClaim`, `SMFirstTEvClaim`, `SMIPC01Claim`, `SMIPC01LogClaim`, `I6VerdictsClaim`,
`LevelCEndClaims`, `FirstPRoundSum`, `FirstPRoundMean`, `FirstIP7S`, `FirstIP`, `FirstP`,
`FirstTSC`, `FirstLRound`, `SMFirstGAC`, `SMInstForms`, `Axiomatics/Steps` (all under
`SafeAgents/`), and 19 files under `Trial/Power/`. Each corollary is the theorem applied to
`additiveOuter_holds`. Proposed five for `Uncond*.lean`: `logMeanForm`, `weightedForm`,
`logSumForm`, `separable_of_C01`, and the round form in `FirstPRoundSum.lean` (the other named
hypotheses, Q1, remain arguments).

## Checks
- `leancheck SafeAgents/Axiomatics/ClassicalProofs.lean: rc=0 errors=0 warnings=0 seconds=162`
- `lake build SafeAgents.Axiomatics.ClassicalProofs`: completed successfully (4159 jobs).
- `'SafeAgents.additiveOuter_holds' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'SafeAgents.additive_strictMono_linear' depends on axioms: [propext, Classical.choice,
  Quot.sound]`

## To merge
- New file `SafeAgents/Axiomatics/ClassicalProofs.lean` (78 lines); import line for
  `SafeAgents.lean`: `import SafeAgents.Axiomatics.ClassicalProofs`. No moves, no trial copies.
- No new definition that carries meaning.
- `NAMES.md` rows: `additiveOuter_holds` (Q3 proved; `AdditiveOuter` stays a named hypothesis,
  results may be stated with or without it); `additive_strictMono_linear` (monotone Cauchy).
- `DECISIONS.md`/notes: record that Q3 is proved in the library (ruling 112 variant), so
  "under Q3" in status paragraphs can read "Q3 (proved, `additiveOuter_holds`)".

## For the user's review
- Whether theorems should now drop the argument `hAO` or keep both forms (default taken: both,
  the hypothesis unchanged and corollaries beside it).

## Next round
Q2 by the plan above (file `ClassicalProofsShift.lean`), then `InvariantGeneratorScale` by
`x = e^t`, then the five corollaries.
