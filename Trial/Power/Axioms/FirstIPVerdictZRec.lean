import Trial.Power.Axioms.Parallel

/-!
# Trial: General models in which the records of the humans obey their laws, and an empty claim

For review (rule 37).  `coverageDomain` asks nothing of the record's policies `H.cond` and
`H.joint`, under which the capability is evaluated (`HumanModel.aimed`), so capabilities
outside `[0, 1]` occur there (`coverageDomain_cap_any`, `FirstIPVerdictZCap.lean`), where
`IPSeparableGen` says nothing of the inner function.  The repair asks the laws of the record
(`HumanModel.WF`) in the domain.  Both the claim `FirstTheoremIPZRel` and this repair are proved,
but hold emptily (`firstTheoremIPZRel`, `firstTheoremIPZRelRec`, `FirstIPVerdictZEmpty.lean`); the
repair with content is `FirstTheoremIPZFaithful` (`FirstIPVerdictZFaithful.lean`), proved in
`FirstIPVerdictZMain.lean`.
-/

namespace SafeAgents

/-- **The coverage domain with the laws of the record**: the members of `coverageDomain` whose
record meets `HumanModel.WF` at the world model's form, so that the joint and the conditioned
policies of the record are policies of the believed players.  Why this form: the capability
`paperGAC` is the weighted probability of a first hit under `H.aimed`, which closes the model
with `H.cond`; it is a probability only if `H.cond` is a policy.  It has no parameters; the
result is a domain on the general layer over ℝ. -/
def coverageRecDomain : GenDomain ℝ := fun _ _ _ W H π =>
  coverageDomain W H π ∧ H.WF W.toEventGameForm GoalSet.toGoalFamily

/-- **`FirstTheoremIPZRel` on the coverage domain with the laws of the record** (a repair
proposed on 24 December 2026, ruling 112; it holds emptily, `firstTheoremIPZRelRec`): the
statement `FirstTheoremIPZRel` with `coverageRecDomain` in place of `coverageDomain` throughout.

The claim has no parameters; inside it, Q3 (`AdditiveOuter`), then for every `I`, every rate
`ω > 0` and robot discount `dr`, with `C = paperGAC (RuleFamily.paper dr (Discount.ofRate ω))`
on `coverageRecDomain`: (a) the separable form and (I7-Zr) give `IPPaperFormGenRel C I
coverageRecDomain 0`; (b) the separable form, (I7-Sr) and (I6-D) give the same.  Its conclusion
is the conjunction of (a) and (b). -/
def FirstTheoremIPZRelRec : Prop :=
  AdditiveOuter →
  ∀ (I : IPObject ℝ) (ω : ℝ) (dr : Discount ℝ), 0 < ω →
    let C := paperGAC (RuleFamily.paper dr (Discount.ofRate ω))
    (IPSeparableGen C I coverageRecDomain → AxiomI7ZGenRel I coverageRecDomain →
      IPPaperFormGenRel C I coverageRecDomain 0) ∧
    (IPSeparableGen C I coverageRecDomain → AxiomI7SGenRel I coverageRecDomain →
      AxiomI6D I coverageRecDomain → IPPaperFormGenRel C I coverageRecDomain 0)

end SafeAgents
