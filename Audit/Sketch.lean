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
import Trial.Levels.Revision
import Trial.Parallel.Product
import Trial.Parallel.Clocks
import Trial.Parallel.StuckEvent
import Trial.Power.Axioms.Duration
import Trial.Power.Axioms.Findings
import Trial.Power.Axioms.FirstIP34E
import Trial.Power.Axioms.FirstLNecPaper
import Trial.Power.Axioms.FirstPRound
import Trial.Power.Axioms.FirstPRoundPaper
import Trial.Power.Axioms.FirstTRound
import Trial.Power.Axioms.FirstTheorems
import Trial.Power.Axioms.Paper
import Trial.Power.Axioms.PaperC
import Trial.Power.Axioms.PaperP
import Trial.Power.Axioms.PaperT8b
import Trial.Power.Axioms.SumForm
import Trial.Power.Bases
import Trial.Power.CountTree
import Trial.Power.Data
import Trial.Power.LimitI
import Trial.Power.LimitPTL
import Trial.Power.Objects
import Trial.Power.Operations
import Trial.Power.OperationsProdCounter
import Trial.Power.Round
import Trial.Power.SMCounter
import Trial.Power.SMCounterWF
import Trial.Power.SMCounterP4
import Trial.Power.SMFirstIP
import Trial.Power.SMIPC01
import Trial.Power.SMFirstPC01
import Trial.Power.SMLevels
import Trial.Power.SMFirstPSumWF
import Trial.Power.SMFirstTEv
import Trial.Power.SMInstClaims
import Trial.Power.Shape
import Trial.Resp.Unfold
import Trial.Aspiration.SetValued
import Trial.Aspiration.SetValuedSplit
import Trial.Examples.PowerCount
import Trial.Measurable.ProofsClock
import Trial.Measurable.ProofsCons
import Trial.Power.Axioms.FirstIPVerdict
import Trial.Power.Axioms.FirstIPVerdictUncond
import Trial.Power.Axioms.FirstIPVerdictZ
import Trial.Power.CountRand
import Trial.Power.CountRandCap
import Trial.Power.CountRandSplit
import Trial.Power.SMSplitGoal
import Trial.Resp.Recall
import Trial.Resp.RecallCheck
import Trial.Power.IPPointwise
import Trial.Power.Relabel

/-! Axiom audit of the trial definitions (`Trial/`), which are outside the main library: the same
check as `Audit.Axioms`, for the modules under `Trial` that are imported here.  These are the trial
files without `sorry`; a file that leaves a statement unproved (allowed in `Trial/`) is not
imported, since it would fail the check by design, and neither is a file that imports such a
file. -/

#eval auditAxioms `Trial
