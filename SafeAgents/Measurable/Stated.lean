import SafeAgents.Measurable.Clock

/-!
# The finite family as measures (task 2.11)

Specification `notes/measurable-layer.md`, Sections 3.3 and 6.5. This file held the statements
of the measurable layer that were not proved; all ten are proved now, under the same names, and
only the definitions of the finite family as measures remain here: `WaitPiece.toMeasure`,
`WaitPiece.seqMeasure`, `WaitLaw.toMeasure`.

Where the statements are proved (all in `Trial/Measurable/`): `measurable_cons` in
`ProofsCons.lean`; `restLaw_expWait` and `raceKernel_eq_race` in `ProofsClock.lean`;
`WaitLaw.isProbabilityMeasure_toMeasure` in `ProofsFamily.lean`;
`KernelForm.isProbabilityMeasure_moveLaw`, `KernelForm.stepAt_le_one` and
`KernelForm.pathLaw_isProb` in `Trial/Measurable/ProofsLaws.lean`; `WaitLaw.laplaceWeight_toMeasure`
in `SafeAgents/Measurable/ProofsLaplace.lean`; `KernelForm.measurable_linValue` in
`Trial/Measurable/ProofsValue.lean`; `EventGameForm.pathLaw_toKernelForm` (E6) in
`SafeAgents/Measurable/ProofsPath.lean`.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### The finite family as measures (Section 3.3) -/

/-- a piece as a measure: a fixed duration is a point mass, a clock the exponential law, a cut
clock the exponential law conditioned on `[0, d)`

The result is the function from the pieces over ℝ to measures on `ℝ≥0`. -/
noncomputable def WaitPiece.toMeasure : WaitPiece ℝ → Measure ℝ≥0
  | .fixed d => Measure.dirac d.toNNReal
  | .clock Λ => expWait Λ
  | .cut Λ d _ => (expWait Λ)[|Set.Iio d.toNNReal]

/-- a sequence of pieces as a measure: the convolution of its pieces (the law of the sum of
independent waits; the empty sequence is the point mass at 0)

The result is the function from lists of pieces to measures on `ℝ≥0`. -/
noncomputable def WaitPiece.seqMeasure : List (WaitPiece ℝ) → Measure ℝ≥0
  | [] => Measure.dirac 0
  | p :: ps => (p.toMeasure.prod (seqMeasure ps)).map fun q => q.1 + q.2

/-- **a law of the finite family as a measure**: the mixture of its sequences,
`∑_{(ps, p) ∈ l} p · seqMeasure ps`

* `l`: the law, a weighted list of sequences of pieces

The result is a measure on `ℝ≥0`. -/
noncomputable def WaitLaw.toMeasure (l : WaitLaw ℝ) : Measure ℝ≥0 :=
  (l.entries.map fun q => ENNReal.ofReal q.2 • WaitPiece.seqMeasure q.1).sum

end SafeAgents
