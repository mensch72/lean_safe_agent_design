import Audit.Axioms
import Responsibility

/-! Axiom audit of the responsibility library (`Responsibility/`), which is outside the default
build: the same check as `Audit.Axioms`, for the declarations under `Responsibility`. -/

#eval auditAxioms `Responsibility
