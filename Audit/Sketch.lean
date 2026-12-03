import Audit.Axioms
import Trial.CoreSketch.Toy
import Trial.CoreSketch.Views
import Trial.CoreSketch.Bridges

/-! Axiom audit of the compiled core sketch (`Trial/CoreSketch/`), which is outside the main
library: the same check as `Audit.Axioms`, for the modules under `Trial`. -/

#eval auditAxioms `Trial
