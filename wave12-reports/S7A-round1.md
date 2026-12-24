# S7A, round 1 (wave 12, Group B; task 2.11, Stage 7): the measurable layer

Seven of the ten `sorry` statements of `Trial/Measurable/Stated.lean` are proved, each under
its name and with its statement unchanged, in four new files. Three remain open (not attempted).

## Items
- proved `restLaw_expWait` (memorylessness): `Trial/Measurable/ProofsClock.lean`
- proved `raceKernel_eq_race`: `Trial/Measurable/ProofsClock.lean`
- proved `measurable_cons`: `Trial/Measurable/ProofsCons.lean`
- proved `WaitLaw.isProbabilityMeasure_toMeasure`: `Trial/Measurable/ProofsFamily.lean`
- proved `KernelForm.isProbabilityMeasure_moveLaw`: `Trial/Measurable/ProofsLaws.lean`
- proved `KernelForm.stepAt_le_one`: `Trial/Measurable/ProofsLaws.lean`
- proved `KernelForm.pathLaw_isProb`: `Trial/Measurable/ProofsLaws.lean`
- open `KernelForm.measurable_linValue`: `Trial/Measurable/Stated.lean` (`sorry`)
- open `EventGameForm.pathLaw_toKernelForm` (E6): `Trial/Measurable/Stated.lean` (`sorry`)
- open `WaitLaw.laplaceWeight_toMeasure`: `Trial/Measurable/Stated.lean` (`sorry`)
Nothing disproved; no statement changed; no new definition that carries meaning.

## Auxiliary lemmas (new, proved)
`expWait_Ici` (ProofsClock); `measurable_sigmaMk`, `measurableEmbedding_sigmaMk`,
`measurable_of_prod_sigma`, `measurable_finCons` (ProofsCons; Mathlib lacks them);
`expWait_Iio_ne_zero`, `WaitPiece.isProbabilityMeasure_toMeasure`,
`WaitPiece.isProbabilityMeasure_seqMeasure`, `WaitPiece.mixture_univ` (ProofsFamily);
`KernelForm.moveLaw_univ`, `KernelForm.isMarkovKernel_pathLaw` (ProofsLaws).

## Trial copies
The seven `sorry` copies are already deleted from `Stated.lean` (I own it; nothing else used
them); its header lists where each is proved. `Stated.lean` keeps the definitions
`WaitPiece.toMeasure`, `WaitPiece.seqMeasure`, `WaitLaw.toMeasure` and the 3 open statements.
None of the proofs moves to `SafeAgents/`: all name objects of `Trial/Measurable/`.

## Files and import lines to merge (for `Trial.lean`)
`import Trial.Measurable.ProofsClock`, `import Trial.Measurable.ProofsCons`,
`import Trial.Measurable.ProofsFamily`, `import Trial.Measurable.ProofsLaws`.
Chains: ProofsClock ← Clock; ProofsCons ← Form; ProofsFamily ← ProofsClock, Stated;
ProofsLaws ← ProofsCons, Embed. Changed: `Trial/Measurable/Stated.lean`.

## Checks
- `leancheck Trial/Measurable/ProofsClock.lean: rc=0 errors=0 warnings=0`
- `leancheck Trial/Measurable/ProofsCons.lean: rc=0 errors=0 warnings=0`
- `leancheck Trial/Measurable/ProofsFamily.lean: rc=0 errors=0 warnings=0`
- `leancheck Trial/Measurable/ProofsLaws.lean: rc=0 errors=0 warnings=0`
- `leancheck Trial/Measurable/Stated.lean: rc=0 errors=0 warnings=3` (the 3 `sorry`)
- `lake build` of the five modules: "Build completed successfully (18283 jobs)".
- `#print axioms` of each of the seven proved statements:
  `[propext, Classical.choice, Quot.sound]` (the lines are at the end of each file).
- The machine's first build: SETUP_DONE, BUILD_OK and TRIAL_OK were all in the log.

## Proposed rows
- `Trial/README.md`: `Measurable/Proofs{Clock,Cons,Family,Laws}.lean`: proofs of seven
  statements of `Measurable/Stated.lean`; `Stated.lean` now has 3 `sorry`.
- `notes/measurable-layer.md`, Section 6.5: mark the seven statements proved; `measurable_cons`
  (marked P) is proved, so `KernelForm.pathLaw` is not the junk value 0.
- `NAMES.md`: the seven names with their files, and the auxiliary names above.

## Points for review
- `stepAt_le_one` and `pathLaw_isProb` hold at terminal states too (mass 0, point mass at `[]`).
- `WaitLaw.isProbabilityMeasure_toMeasure` uses of `WaitPiece.WF` only `0 < Λ` and `0 < d`
  for a cut piece; the survival field `s` plays no role in `toMeasure`.
- The proof files end with `#print axioms` lines, which print at each build; remove if unwanted.

## Next round
1. `WaitLaw.laplaceWeight_toMeasure`: first compare the cut piece with `WaitPiece.discount` of
   the core (if the forms differ: disprove and repair, ruling 108); then pieces, sums, mixture.
2. `measurable_linValue`: induction on the rank. 3. E6: induction on the fuel.
