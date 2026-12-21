import SafeAgents.Power.Axioms.Parallel
import SafeAgents.Power.Axioms.Capability

/-!
# The paper's capability on the general layer

`paperGAC`, moved verbatim from `Trial/Power/Axioms/Parallel.lean` with the proved I6 claims
whose closure uses it. Its statement and definition are unchanged.
-/

namespace SafeAgents

/-- **The EMPO paper's capability on the general layer**: for a reach goal with one aim `a`, the
goal-attainment capability of the record (`HumanModel.cap`: first-hit semantics, value 0 at
terminal states outside the goal) under the policy that closes the model with the believed
behaviour for `a`, each move weighted by the human's discount of its waiting time; the goals of
other kinds are read as the record reads them, with boundary values 0.  The rule is the
family `ρ`; the paper's is `RuleFamily.paper dr dh`.
In a formula: `C_h^g(x)` is `H.cap` at `x` with the weight per move `(ρ W).weight` for the human `h`
(`E[e^{−ω_h T_m}]` for the wait `T_m` of the move `m`) and the continuation 0.

* `ρ`: the rule family, a discount rule for each world model (the object's field `rule`)

The result is an object of the capability on the general layer over ℝ, with the rule `ρ`. -/
noncomputable def paperGAC (ρ : RuleFamily ℝ) : GACObject ℝ where
  rule := ρ
  val := fun {_ _ _ _} W H π h g x =>
    H.cap W.toEventGameForm ((ρ W).weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g x

end SafeAgents
