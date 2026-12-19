import Audit.Axioms
import Trial.CoreSketch.Views
import Trial.Eval.Layers
import Trial.Examples.Design
import Trial.Examples.Grid
import Trial.Examples.GridLayers
import Trial.Levels.Hierarchy
import Trial.Levels.Revision
import Trial.Mind.Belief
import Trial.Mind.Assist
import Trial.Mind.Code
import Trial.Mind.Embedded
import Trial.Mind.Inference
import Trial.Models.Discount
import Trial.Models.Inputs
import Trial.Power.Data
import Trial.Power.Parallel
import Trial.Power.ParallelCounter
import Trial.Power.ParallelSplit
import Trial.Power.Shape
import Trial.Power.Waypoints
import Trial.Resp.Embed
import Trial.Resp.Examples
import Trial.Resp.Unfold

/-! Axiom audit of the trial definitions (`Trial/`), which are outside the main library: the same
check as `Audit.Axioms`, for the modules under `Trial` that are imported here.  These are the trial
files without `sorry`; a file that leaves a statement unproved (allowed in `Trial/`) is not
imported, since it would fail the check by design, and neither is a file that imports such a
file. -/

#eval auditAxioms `Trial
