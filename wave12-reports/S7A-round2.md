# S7A, round 2 (wave 12, Group B; task 2.11, Stage 7): the measurable layer

The three statements left open in round 1 are proved, each under its name and with its
statement unchanged. All ten `sorry` statements of `Trial/Measurable/Stated.lean` are now
proved; the directory `Trial/Measurable/` has no `sorry`.

## Items
- proved `WaitLaw.laplaceWeight_toMeasure`: `Trial/Measurable/ProofsLaplace.lean`
- proved `KernelForm.measurable_linValue`: `Trial/Measurable/ProofsValue.lean`
- proved `EventGameForm.pathLaw_toKernelForm` (E6): `Trial/Measurable/ProofsPath.lean`
Nothing disproved, nothing open; no new definition that carries meaning.

## Auxiliary lemmas (new, proved)
- ProofsLaplace: `measurable_expNeg`, `norm_expNeg_le_one`, `integrable_of_le_one`,
  `integral_expWait`, `setIntegral_Ici_expWait` (the discounted tail, by memorylessness),
  `WaitPiece.integral_toMeasure` (a piece), `WaitPiece.integral_seqMeasure` (a sequence: the
  product of the weights), `WaitPiece.mixture_integral`.
- ProofsValue: `KernelForm.measurable_linOp`, `KernelForm.measurable_linValue_of_rank`.
- ProofsPath: the instance `List.instMeasurableSingletonClassLengths`.

## Trial copies
The three `sorry` copies are deleted from `Stated.lean` (53 lines now). It keeps only the
definitions `WaitPiece.toMeasure`, `WaitPiece.seqMeasure`, `WaitLaw.toMeasure`; its header says
where each of the ten statements is proved. Its name no longer fits: a rename (for example to
`Family.lean`) is for the main session, since `ProofsFamily.lean` imports it.
Nothing moves to `SafeAgents/`: all statements name objects of `Trial/Measurable/`.

## Files and import lines to merge (for `Trial.lean`)
`import Trial.Measurable.ProofsLaplace`, `import Trial.Measurable.ProofsValue`,
`import Trial.Measurable.ProofsPath` (with the four lines of round 1).
Chains: ProofsLaplace ← ProofsFamily; ProofsValue ← Form; ProofsPath ← ProofsCons, Embed.

## Checks
- `leancheck Trial/Measurable/ProofsLaplace.lean: rc=0 errors=0 warnings=0`
- `leancheck Trial/Measurable/ProofsValue.lean: rc=0 errors=0 warnings=3`
- `leancheck Trial/Measurable/ProofsPath.lean: rc=0 errors=0 warnings=0`
- `leancheck Trial/Measurable/Stated.lean: rc=0 errors=0 warnings=0`
- `lake build` of the eight modules (Stated and the seven proof files): "Build completed
  successfully (18289 jobs)".
- `#print axioms` of each of the three: `[propext, Classical.choice, Quot.sound]`.

## Points for review
- `measurable_linValue` holds without three of its hypotheses: the 3 warnings are the unused
  `hσm`, `hb` and `hc`. The proof uses only the measurability of the rank (from `hd`) and of
  `w`, `cm`, `κ`, `cont`; neither the bounds `C` nor the s-finite instances are needed.
  The stronger form is `KernelForm.measurable_linValue_of_rank`. Reason: the Bochner integral
  of a measurable function against a kernel is measurable in the source, integrable or not.
  Whether the value means anything without the bounds is another question (the integral is 0
  where the integrand is not integrable).
- `WaitLaw.laplaceWeight_toMeasure`: the core's weight of a cut piece,
  `Λ/(Λ+ω) · (1 − s χ(d))/(1 − s)`, agrees with the conditioned exponential law exactly when
  `s = e^(−Λ d)`, as the hypothesis `hcut` says; no repair was needed.
- `measurable_linValue` and E6 did not need `linValue_eq` or the rank law.

## Proposed rows
- `Trial/README.md`: `Measurable/Proofs{Laplace,Value,Path}.lean` as above; `Stated.lean`: the
  finite family as measures (definitions only, no `sorry`).
- `notes/measurable-layer.md`, Section 6.5: all statements marked S and P are proved; the
  docstring of `WaitPiece.discount` in the core says "by hand, not proved here": it is proved
  over ℝ for the pieces by `WaitPiece.integral_toMeasure` (the core is frozen: a note only).
- `NAMES.md`: the three names with their files, and the auxiliary names above.

## Next round
The task of Section 4 ("the statements not yet proved") is finished. Possible follow-ups, for
a decision: the rename of `Stated.lean`; `raceKernel_fixed` in `Clock.lean` through
`expWait_Ici`; the removal of the `#print axioms` lines at the end of the proof files.
