import Trial.Measurable.Clock

/-!
# Statements of the measurable layer that are not proved (trial of task 2.11)

Specification `notes/measurable-layer.md`, Section 6.5: the statements marked S, so that
`Form.lean`, `Embed.lean` and `Clock.lean` are free of `sorry`. Each `sorry` below is a statement
that is not proved, not a claim. E6 (`pathLaw_toKernelForm`) was marked P in the note and is not
proved in phase 2.

Proved since, under the same names: `measurable_cons` in `Trial/Measurable/ProofsCons.lean`;
`restLaw_expWait` and `raceKernel_eq_race` in `Trial/Measurable/ProofsClock.lean`;
`WaitLaw.isProbabilityMeasure_toMeasure` in `Trial/Measurable/ProofsFamily.lean`;
`KernelForm.isProbabilityMeasure_moveLaw`, `KernelForm.stepAt_le_one` and
`KernelForm.pathLaw_isProb` in `Trial/Measurable/ProofsLaws.lean`.

The finite family as measures (Section 3.3) is defined here, since only its statements use it.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)
  [Countable S.E] [Countable S.A]

/-! ### Values -/

/-- a linear metric with measurable bounded data is measurable in the state

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[MeasurableSpace D]`: the σ-algebra on the laws
* `[IsSFiniteKernel G.pre]`, `[IsSFiniteKernel G.landKernel]`: the kernels are s-finite
* `hd`: the data of `G` that are not kernels are measurable
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable
* `w`: the weight of each move
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hw`, `hcm`, `hκ`, `hcont`: `w`, `cm`, `κ` and `cont` are measurable
* `C`: a common bound
* `hb`: `|w|`, `|cm|` and `|κ|` are at most `C` at every move
* `hc`: `|cont|` is at most `C` at every state

The result is the measurability of `G.linValue w σ cm κ cont` (open, `sorry`). -/
theorem measurable_linValue [MeasurableSpace D] [IsSFiniteKernel G.pre]
    [IsSFiniteKernel G.landKernel] (hd : G.MeasurableData) {σ : StatePolicy S X ℝ}
    (hσm : σ.MeasurableIn) {w cm κ : Move S X → ℝ} {cont : X → ℝ} (hw : Measurable w)
    (hcm : Measurable cm) (hκ : Measurable κ) (hcont : Measurable cont) (C : ℝ)
    (hb : ∀ m, |w m| ≤ C ∧ |cm m| ≤ C ∧ |κ m| ≤ C) (hc : ∀ x, |cont x| ≤ C) :
    Measurable (G.linValue w σ cm κ cont) := by
  sorry

end KernelForm

/-! ### The embedding of the path law -/

namespace EventGameForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [Countable S.A] [Countable S.E] [WaitWF D]

/-- **E6: the path law** of the embedded form is the sum of the point masses of the finite one,
for countable states and every fuel (marked P in the note; not proved)

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`, `[DiscreteMeasurableSpace X]`: the discrete σ-algebra on the states
* `[Countable S.A]`, `[Countable S.E]`: countable actions and event types
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[Countable X]`: countable states
* `G`: the finite form over ℝ
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `n`: the fuel
* `x`: the start state

The result is `G.toKernelForm.pathLaw σ n x = (G.pathLaw σ n x).toFinsupp.toMeasure` (open,
`sorry`). -/
theorem pathLaw_toKernelForm [Countable X] {G : EventGameForm S X ℝ D} (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G) (n : ℕ) (x : X) :
    G.toKernelForm.pathLaw σ n x = (G.pathLaw σ n x).toFinsupp.toMeasure := by
  sorry

end EventGameForm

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

/-- **the Laplace weight of a law of the finite family** is its standard weight with the factor
e^(−ωd), for a well-formed law whose cut pieces carry the exact survival probability

* `l`: the law
* `hl`: `l` is well formed
* `hcut`: every cut piece `cut Λ d s` of a charged sequence has `s = e^(−Λ d)`
* `ω`: the discount rate
* `hω`: the rate is `≥ 0`

The result is `∫ e^(−ω t) d(l.toMeasure)(t) = l.discount ω (d ↦ e^(−ω d))` (open, `sorry`). -/
theorem WaitLaw.laplaceWeight_toMeasure {l : WaitLaw ℝ} (hl : l.WF)
    (hcut : ∀ ps, l.Charges ps → ∀ Λ d s, WaitPiece.cut Λ d s ∈ ps → s = Real.exp (-(Λ * d)))
    {ω : ℝ} (hω : 0 ≤ ω) :
    ∫ t, Real.exp (-(ω * t)) ∂l.toMeasure = l.discount ω fun d => Real.exp (-(ω * d)) := by
  sorry

end SafeAgents
