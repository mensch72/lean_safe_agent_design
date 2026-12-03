import Audit.Axioms
import RevealingGoals

/-! Axiom audit of the copied goal-revelation development (`RevealingGoals/`), which is outside
the default build: the same check as `Audit.Axioms`, for the declarations under `RevealingGoals`. -/

#eval auditAxioms `RevealingGoals
