import Trial.Measurable.Clock

/-!
# Statements of the measurable layer that are not proved (trial of task 2.11)

Specification `notes/measurable-layer.md`, Section 6.5: the statements marked S, so that
`Form.lean`, `Embed.lean` and `Clock.lean` are free of `sorry`. Each `sorry` below is a statement
that is not proved, not a claim. Two of them were marked P in the note and are not proved in
phase 2: `measurable_cons` and E6 (`pathLaw_toKernelForm`).

The finite family as measures (Section 3.3) is defined here, since only its statements use it.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Histories -/

/-- **adding a move to a history is measurable** for the σ-algebra of lists by their lengths
(marked P in the note; not proved). Without it `KernelForm.pathLaw` is the junk value 0 from the
first step. -/
theorem measurable_cons {α : Type} [MeasurableSpace α] :
    Measurable fun p : α × List α => p.1 :: p.2 := by
  sorry

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)
  [Countable S.E] [Countable S.A]

/-! ### Laws of probability -/

/-- the law of one move from a state that is not terminal is a probability -/
theorem isProbabilityMeasure_moveLaw [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) {x : X}
    (hx : ¬G.IsTerminal x) : IsProbabilityMeasure (G.moveLaw σ x) := by
  sorry

/-- with a unit weight the weighted step law is a sub-probability -/
theorem stepAt_le_one [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ)
    {w : Move S X → ℝ} (hw : Measurable w) (hw1 : G.UnitWeight w) (x : X) :
    G.stepAt w σ x Set.univ ≤ 1 := by
  sorry

/-- the path law is a probability, for every fuel -/
theorem pathLaw_isProb [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) (n : ℕ) (x : X) :
    IsProbabilityMeasure (G.pathLaw σ n x) := by
  sorry

/-! ### Values -/

/-- a linear metric with measurable bounded data is measurable in the state -/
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
for countable states and every fuel (marked P in the note; not proved) -/
theorem pathLaw_toKernelForm [Countable X] {G : EventGameForm S X ℝ D} (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσ : σ.IsPolicyAtDraws G) (n : ℕ) (x : X) :
    G.toKernelForm.pathLaw σ n x = (G.pathLaw σ n x).toFinsupp.toMeasure := by
  sorry

end EventGameForm

/-! ### The race -/

/-- **memorylessness**: the rest of an exponential wait is the exponential wait -/
theorem restLaw_expWait {Λ : ℝ} (hΛ : 0 < Λ) (a : ℝ≥0) : restLaw (expWait Λ) a = expWait Λ := by
  sorry

/-- the kernel of (S2) is the race of the two rests, as ruling 48 (b) says -/
theorem raceKernel_eq_race {Λ : ℝ} (hΛ : 0 < Λ) {d a : ℝ≥0} (h : a ≤ d) :
    raceKernel d Λ a = race (restLaw (Measure.dirac d) a) (restLaw (expWait Λ) a) := by
  sorry

/-! ### The finite family as measures (Section 3.3) -/

/-- a piece as a measure: a fixed duration is a point mass, a clock the exponential law, a cut
clock the exponential law conditioned on `[0, d)` -/
noncomputable def WaitPiece.toMeasure : WaitPiece ℝ → Measure ℝ≥0
  | .fixed d => Measure.dirac d.toNNReal
  | .clock Λ => expWait Λ
  | .cut Λ d _ => (expWait Λ)[|Set.Iio d.toNNReal]

/-- a sequence of pieces as a measure: the convolution of its pieces -/
noncomputable def WaitPiece.seqMeasure : List (WaitPiece ℝ) → Measure ℝ≥0
  | [] => Measure.dirac 0
  | p :: ps => (p.toMeasure.prod (seqMeasure ps)).map fun q => q.1 + q.2

/-- **a law of the finite family as a measure**: the mixture of its sequences -/
noncomputable def WaitLaw.toMeasure (l : WaitLaw ℝ) : Measure ℝ≥0 :=
  (l.entries.map fun q => ENNReal.ofReal q.2 • WaitPiece.seqMeasure q.1).sum

/-- a well-formed law is a probability measure -/
theorem WaitLaw.isProbabilityMeasure_toMeasure {l : WaitLaw ℝ} (hl : l.WF) :
    IsProbabilityMeasure l.toMeasure := by
  sorry

/-- **the Laplace weight of a law of the finite family** is its standard weight with the factor
e^(−ωd), for a well-formed law whose cut pieces carry the exact survival probability -/
theorem WaitLaw.laplaceWeight_toMeasure {l : WaitLaw ℝ} (hl : l.WF)
    (hcut : ∀ ps, l.Charges ps → ∀ Λ d s, WaitPiece.cut Λ d s ∈ ps → s = Real.exp (-(Λ * d)))
    {ω : ℝ} (hω : 0 ≤ ω) :
    ∫ t, Real.exp (-(ω * t)) ∂l.toMeasure = l.discount ω fun d => Real.exp (-(ω * d)) := by
  sorry

end SafeAgents
