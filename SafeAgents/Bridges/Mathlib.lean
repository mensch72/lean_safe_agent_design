import SafeAgents.Core.Dist.FinDist

/-!
# Bridges to Mathlib's `StdSimplex` and `PMF` (C13), above the core

A probability measure of the reference layer *is* a point of `Convexity.StdSimplex`: the laws
`Meas.NonNeg` and `Meas.mass` were chosen in the form of `StdSimplex.nonneg` and `.total`.  A
weighted list reaches both targets through its denotation.  Neither bridge needs a `Fintype` or
decidable equality on the carrier.  The bridge to `PMF` is for weights in `ℝ≥0`; it stays outside
the core, which is over a generic ordered field (F1).
-/

namespace SafeAgents

open scoped NNReal ENNReal
open Convexity

variable {K α β : Type}

/-- a probability measure of the reference layer is a point of Mathlib's standard simplex -/
def Meas.toStdSimplex [Semiring K] [LE K] (d : Meas K α) (h : Meas.IsProb d) : StdSimplex K α :=
  ⟨d, h.1, h.2⟩

theorem Meas.isProb_weights [Semiring K] [LE K] (s : StdSimplex K α) : Meas.IsProb s.weights :=
  ⟨s.nonneg, s.total⟩

@[simp] theorem Meas.toStdSimplex_weights [Semiring K] [LE K] (d : Meas K α) (h : Meas.IsProb d) :
    (d.toStdSimplex h).weights = d := rfl

/-- the image in the standard simplex is the image measure -/
theorem Meas.map_weights [Semiring K] [PartialOrder K] [IsStrictOrderedRing K] (g : α → β)
    (s : StdSimplex K α) : (s.map g).weights = Meas.map g s.weights := rfl

/-- a weighted list with the probability law gives a point of the standard simplex -/
noncomputable def FinDist.toStdSimplex [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (d : FinDist K α) (h : d.IsProb) : StdSimplex K α :=
  d.toFinsupp.toStdSimplex h.toFinsupp

/-- a measure with weights in `ℝ≥0` and mass one is a `PMF` -/
noncomputable def Meas.toPMF (d : Meas ℝ≥0 α) (h : Meas.mass d = 1) : PMF α :=
  PMF.ofFinset (fun a => (d a : ℝ≥0∞)) d.support
    (by exact_mod_cast congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) h)
    (fun a ha => by simpa using ha)

@[simp] theorem Meas.toPMF_apply (d : Meas ℝ≥0 α) (h : Meas.mass d = 1) (a : α) :
    d.toPMF h a = d a := rfl

end SafeAgents
