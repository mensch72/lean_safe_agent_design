import Audit.Axioms
import Trial.CoreSketch.Views
import Trial.Examples.Design
import Trial.Examples.EvalRemedy
import Trial.Examples.Grid
import Trial.Measurable.Clock
import Trial.Measurable.Embed
import Trial.Measurable.Form
import Trial.Models.Discount
import Trial.Models.GoalExamples
import Trial.Models.Goals
import Trial.Models.Humans
import Trial.Models.Inputs
import Trial.Power.Axioms.FirstPRound
import Trial.Power.CountTree
import Trial.Power.Data
import Trial.Power.Objects
import Trial.Power.Round
import Trial.Power.SMLevels
import Trial.Power.Shape
import Trial.Resp.Unfold

/-! Axiom audit of the trial definitions (`Trial/`), which are outside the main library: the same
check as `Audit.Axioms`, for the modules under `Trial` that are imported here.  These are the trial
files without `sorry`; a file that leaves a statement unproved (allowed in `Trial/`) is not
imported, since it would fail the check by design, and neither is a file that imports such a
file. -/

#eval auditAxioms `Trial
