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
first step.

* `α`: the entries of the lists (the moves)
* `[MeasurableSpace α]`: the σ-algebra on the entries

The result is the measurability of `(a, l) ↦ a :: l` (open, `sorry`). -/
theorem measurable_cons {α : Type} [MeasurableSpace α] :
    Measurable fun p : α × List α => p.1 :: p.2 := by
  sorry

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)
  [Countable S.E] [Countable S.A]

/-! ### Laws of probability -/

/-- the law of one move from a state that is not terminal is a probability

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions (for the kernels of
  the policy and of the landing)
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable in the pre-event state
* `hσ`: `σ` is a policy at almost every draw of `G`
* `x`: the source state
* `hx`: `x` is not terminal

The result is that `G.moveLaw σ x` is a probability measure (open, `sorry`). -/
theorem isProbabilityMeasure_moveLaw [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) {x : X}
    (hx : ¬G.IsTerminal x) : IsProbabilityMeasure (G.moveLaw σ x) := by
  sorry

/-- with a unit weight the weighted step law is a sub-probability

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable
* `hσ`: `σ` is a policy at almost every draw of `G`
* `w`: the weight of each move
* `hw`: `w` is measurable
* `hw1`: `w` lies in `[0, 1]` at almost every move
* `x`: the source state

The result is `G.stepAt w σ x (univ) ≤ 1` (open, `sorry`). -/
theorem stepAt_le_one [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ)
    {w : Move S X → ℝ} (hw : Measurable w) (hw1 : G.UnitWeight w) (x : X) :
    G.stepAt w σ x Set.univ ≤ 1 := by
  sorry

/-- the path law is a probability, for every fuel

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[IsSFiniteKernel G.landKernel]`: the landing kernel is s-finite
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable
* `hσ`: `σ` is a policy at almost every draw of `G`
* `n`: the fuel, the largest number of moves
* `x`: the start state

The result is that `G.pathLaw σ n x` is a probability measure (open, `sorry`). -/
theorem pathLaw_isProb [WaitWF D] [IsSFiniteKernel G.landKernel] (hG : G.WF)
    {σ : StatePolicy S X ℝ} (hσm : σ.MeasurableIn) (hσ : G.IsPolicyAtDraws σ) (n : ℕ) (x : X) :
    IsProbabilityMeasure (G.pathLaw σ n x) := by
  sorry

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

/-! ### The race -/

/-- **memorylessness**: the rest of an exponential wait is the exponential wait

* `Λ`: the rate of the clock
* `hΛ`: the rate is positive
* `a`: the age, the time the wait has lasted

The result is `restLaw (expWait Λ) a = expWait Λ` (open, `sorry`). -/
theorem restLaw_expWait {Λ : ℝ} (hΛ : 0 < Λ) (a : ℝ≥0) : restLaw (expWait Λ) a = expWait Λ := by
  sorry

/-- the kernel of (S2) is the race of the two rests, as ruling 48 (b) says

* `Λ`: the rate of the clock
* `hΛ`: the rate is positive
* `d`: the fixed duration
* `a`: the age
* `h`: `a ≤ d`

The result is `raceKernel d Λ a = race (restLaw (dirac d) a) (restLaw (expWait Λ) a)`: the
race of the rests of the two waits at the age `a` (open, `sorry`). -/
theorem raceKernel_eq_race {Λ : ℝ} (hΛ : 0 < Λ) {d a : ℝ≥0} (h : a ≤ d) :
    raceKernel d Λ a = race (restLaw (Measure.dirac d) a) (restLaw (expWait Λ) a) := by
  sorry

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

/-- a well-formed law is a probability measure

* `l`: the law
* `hl`: `l` is well formed

The result is that `l.toMeasure` is a probability measure (open, `sorry`). -/
theorem WaitLaw.isProbabilityMeasure_toMeasure {l : WaitLaw ℝ} (hl : l.WF) :
    IsProbabilityMeasure l.toMeasure := by
  sorry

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
